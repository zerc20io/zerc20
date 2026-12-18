//! Wallets and root provers get attestations here.
use crate::App;
use alloy::primitives::{Address, Bytes, U256};
use axum::Router;
use axum::extract::{DefaultBodyLimit, Json, State};
use axum::http::StatusCode;
use axum::routing::{get, post};
use serde::Deserialize;
use serde_json::{Value, json};
use std::sync::Arc;
use tracing::warn;
use zerc20_attester_enclave::Request;
use zerc20_attester_proto::check::RootWitness;
use zerc20_attester_proto::{Merge, RageExit, RootTransition, Transact};
use zerc20_common::contracts::IAttesterRegistry;

/// A root transition's commitments, about 300 bytes each as JSON: room for several times the part of a move a root
/// prover sends in one request.
const ROOT_BODY: usize = 32 << 20;

type Res = Result<Json<Value>, (StatusCode, String)>;

#[derive(Deserialize)]
struct Body<T, W = Bytes> {
    statement: T,
    /// The witness. A wallet's is sealed to the enclave's key (`zerc20_attester_proto::seal` with `WITNESS`).
    witness: W,
}

pub fn router(app: Arc<App>) -> Router {
    Router::new()
        .route("/attestation", get(attestation))
        .route("/transact", post(transact))
        .route("/merge", post(merge))
        .route("/rage-exit", post(rage_exit))
        .route("/root", post(root).layer(DefaultBodyLimit::max(ROOT_BODY)))
        .with_state(app)
        .layer(zerc20_common::cors())
}

/// The key to seal witnesses to, the attester's address, and the attestation document that vouches for both. The
/// request carries nothing of the client's, so the enclave failing it is the service's fault.
async fn attestation(State(app): State<Arc<App>>) -> Res {
    info(&app).await.map(Json)
}

async fn info(app: &App) -> Result<Value, (StatusCode, String)> {
    let failed = |(_, e)| (StatusCode::SERVICE_UNAVAILABLE, e);
    enclave(app, Request::Attestation).await.map_err(failed)
}

async fn transact(State(app): State<Arc<App>>, Json(b): Json<Body<Transact>>) -> Res {
    here(&app, b.statement.chainId)?;
    let request = Request::Transact {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(&app, request).await
}

async fn merge(State(app): State<Arc<App>>, Json(b): Json<Body<Merge>>) -> Res {
    here(&app, b.statement.chainId)?;
    let request = Request::Merge {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(&app, request).await
}

async fn rage_exit(State(app): State<Arc<App>>, Json(b): Json<Body<RageExit>>) -> Res {
    here(&app, b.statement.chainId)?;
    let request = Request::RageExit {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(&app, request).await
}

async fn root(
    State(app): State<Arc<App>>,
    Json(b): Json<Body<RootTransition, RootWitness>>,
) -> Res {
    let request = Request::Root {
        registry: app.registry,
        chain: app.chain,
        statement: b.statement,
        witness: Box::new(b.witness),
    };
    attested(&app, request).await
}

/// A statement for another chain would be signed in this chain's domain, and fail on both.
fn here(app: &App, chain: U256) -> Result<(), (StatusCode, String)> {
    if chain != U256::from(app.chain) {
        return Err((
            StatusCode::BAD_REQUEST,
            format!("chainId is not {}", app.chain),
        ));
    }
    Ok(())
}

async fn attested(app: &App, request: Request) -> Res {
    registered(app).await?;
    let attestation = enclave(app, request).await?;
    Ok(Json(json!({ "attestation": attestation })))
}

/// Until the chain's registry holds the enclave's key, the chain refuses what the enclave signs, and a client that
/// relays it anyway counts the refusals against its request until it gives the request up. Answered as unavailable,
/// the client waits instead. The enclave makes its key at each start, so its address is asked for each time. A chain
/// that does not answer holds back a key never seen registered, which a restart's is, and not one that was: no
/// one takes a single key out of a registry.
async fn registered(app: &App) -> Result<(), (StatusCode, String)> {
    let unavailable = |why: &str| (StatusCode::SERVICE_UNAVAILABLE, why.to_string());
    let info = info(app).await?;
    let key: Address = (info["address"].as_str())
        .and_then(|a| a.parse().ok())
        .ok_or_else(|| unavailable("the enclave names no address"))?;
    let registry = IAttesterRegistry::new(app.registry, &app.provider);
    match registry.isAttester(key).call().await {
        Ok(true) => *app.registered.lock() = Some(key),
        Ok(false) => {
            return Err(unavailable(
                "the registry does not hold the enclave's key yet",
            ));
        }
        Err(e) => {
            warn!("asking the registry: {e:#}");
            if *app.registered.lock() != Some(key) {
                return Err(unavailable(
                    "the chain does not say whether its registry holds the enclave's key",
                ));
            }
        }
    }
    Ok(())
}

/// The enclave rejecting a witness is the client's fault; not reaching it is not.
async fn enclave(app: &App, request: Request) -> Result<Value, (StatusCode, String)> {
    match app.ask(request).await {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(e)) => Err((StatusCode::BAD_REQUEST, e)),
        Err(e) => {
            warn!("{e:#}");
            Err((
                StatusCode::SERVICE_UNAVAILABLE,
                "the enclave is unavailable".into(),
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy::providers::{Provider, ProviderBuilder};
    use zerc20_common::enclave::Target;

    /// An app whose chain does not answer, beside an enclave that answers `attestation` to every request.
    fn app(attestation: Result<Value, String>) -> App {
        let silent = "http://127.0.0.1:1".parse().unwrap();
        App {
            chain: 1,
            registry: Address::ZERO,
            provider: ProviderBuilder::new().connect_http(silent).erased(),
            enclave: Target::local(Arc::new(move |_: Request, _| attestation.clone())).unwrap(),
            registered: Default::default(),
        }
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn a_failure_that_is_not_the_clients_is_answered_as_unavailable_so_that_the_client_tries_again()
     {
        let key = Address::repeat_byte(7);
        let unavailable = |r: Result<(), (StatusCode, String)>| {
            r.unwrap_err().0 == StatusCode::SERVICE_UNAVAILABLE
        };

        // the enclave fails its own attestation: nothing the client sent
        let failing = app(Err("no attestation document".into()));
        assert!(unavailable(info(&failing).await.map(drop)));
        assert!(unavailable(registered(&failing).await));

        // the chain does not answer: a key never seen registered waits, as after a restart
        let app = app(Ok(json!({ "address": key })));
        assert!(unavailable(registered(&app).await));
        // and one the registry held goes on
        *app.registered.lock() = Some(key);
        assert!(registered(&app).await.is_ok());
        *app.registered.lock() = Some(Address::repeat_byte(8));
        assert!(unavailable(registered(&app).await));
    }
}
