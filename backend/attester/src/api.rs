//! Wallets and root provers get attestations here.
use crate::slots::Client;
use crate::{Answer, App};
use alloy::primitives::{Address, Bytes, U256};
use axum::Router;
use axum::extract::{DefaultBodyLimit, Json, State};
use axum::http::{HeaderMap, StatusCode};
use axum::routing::{get, post};
use serde::Deserialize;
use serde_json::{Value, json};
use std::sync::Arc;
use std::time::Duration;
use tracing::{Instrument, warn};
use zerc20_attester_enclave::Request;
use zerc20_attester_proto::check::RootWitness;
use zerc20_attester_proto::{Merge, RageExit, RootTransition, Transact};
use zerc20_common::contracts::IAttesterRegistry;

/// A root transition's commitments, about 300 bytes each as JSON: room for several times the part of a move a root
/// prover sends in one request.
const ROOT_BODY: usize = 32 << 20;
/// The commitments of one root transition from outside: the part of a move a root prover sends by default. Short
/// numbers fit many times as many into a body, and the enclave hashes each.
const COMMITMENTS: usize = 1 << 14;
/// A sealed witness of one spend or exit: twice what a wallet pads one to.
const WITNESS: usize = 32 << 10;
/// A sealed merge witness's bytes for each input, which a wallet pads it to, beside `WITNESS` for the rest.
const MERGE_INPUT: usize = 8 << 10;
/// The inputs of one merge, as many as a wallet merges and the merge prover takes.
const MERGE_INPUTS: usize = 100;
/// A body with such a witness in hex, and its statement.
const SPEND_BODY: usize = 128 << 10;
/// How long the chain may take to answer: every request on it waits meanwhile.
const RPC_TIMEOUT: Duration = Duration::from_secs(10);

type Res = Answer<Json<Value>>;

#[derive(Deserialize)]
struct Body<T, W = Bytes> {
    statement: T,
    /// The witness. A wallet's is sealed to the enclave's key (`zerc20_attester_proto::seal` with `WITNESS`).
    witness: W,
}

pub fn router(app: Arc<App>) -> Router {
    Router::new()
        .route("/attestation", get(attestation))
        .route(
            "/transact",
            post(transact).layer(DefaultBodyLimit::max(SPEND_BODY)),
        )
        .route("/merge", post(merge))
        .route(
            "/rage-exit",
            post(rage_exit).layer(DefaultBodyLimit::max(SPEND_BODY)),
        )
        .route("/root", post(root).layer(DefaultBodyLimit::max(ROOT_BODY)))
        .with_state(app)
        .layer(zerc20_common::cors())
}

/// The key to seal witnesses to, the attester's address, and the attestation document that vouches for both. The
/// request carries nothing of the client's, so the enclave failing it is the service's fault.
async fn attestation(State(app): State<Arc<App>>) -> Res {
    info(&app).await.map(Json)
}

async fn info(app: &Arc<App>) -> Answer<Value> {
    let asked = app.clone();
    let ask = async move {
        let failed = |(_, e)| (StatusCode::SERVICE_UNAVAILABLE, e);
        enclave(&asked, Request::Attestation).await.map_err(failed)
    };
    app.info.get(ask).await.unwrap_or_else(failed)
}

async fn transact(
    State(app): State<Arc<App>>,
    headers: HeaderMap,
    Json(b): Json<Body<Transact>>,
) -> Res {
    here(&app, b.statement.chainId)?;
    fits(&b.witness, WITNESS)?;
    let request = Request::Transact {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(app, Client::of(&headers), request).await
}

async fn merge(State(app): State<Arc<App>>, headers: HeaderMap, Json(b): Json<Body<Merge>>) -> Res {
    here(&app, b.statement.chainId)?;
    let inputs = b.statement.nullifiers.len();
    if inputs > MERGE_INPUTS {
        return Err((
            StatusCode::BAD_REQUEST,
            format!("a merge spends at most {MERGE_INPUTS} inputs"),
        ));
    }
    fits(&b.witness, WITNESS + inputs * MERGE_INPUT)?;
    let request = Request::Merge {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(app, Client::of(&headers), request).await
}

async fn rage_exit(
    State(app): State<Arc<App>>,
    headers: HeaderMap,
    Json(b): Json<Body<RageExit>>,
) -> Res {
    here(&app, b.statement.chainId)?;
    fits(&b.witness, WITNESS)?;
    let request = Request::RageExit {
        registry: app.registry,
        statement: b.statement,
        witness: b.witness,
    };
    attested(app, Client::of(&headers), request).await
}

async fn root(
    State(app): State<Arc<App>>,
    headers: HeaderMap,
    Json(b): Json<Body<RootTransition, RootWitness>>,
) -> Res {
    let client = Client::of(&headers);
    if client != Client::Local && b.witness.commitments.len() > COMMITMENTS {
        return Err((
            StatusCode::BAD_REQUEST,
            format!("a request proves at most {COMMITMENTS} commitments: attest the move in parts"),
        ));
    }
    let request = Request::Root {
        registry: app.registry,
        chain: app.chain,
        statement: b.statement,
        witness: Box::new(b.witness),
    };
    attested(app, client, request).await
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

/// Refuses a sealed witness longer than any wallet's, which the enclave would open and parse whole.
fn fits(witness: &Bytes, most: usize) -> Result<(), (StatusCode, String)> {
    if witness.len() > most {
        return Err((
            StatusCode::BAD_REQUEST,
            format!("the witness is over {most} bytes"),
        ));
    }
    Ok(())
}

/// Has the enclave check and sign, on a task of its own that holds the slot to its end: a client that hangs up drops
/// its handler, but not what the enclave is doing for it. The slot is taken last, so that no slow chain holds one.
async fn attested(app: Arc<App>, client: Client, request: Request) -> Res {
    registered(&app).await?;
    let slot = app.slots.check(client).await?;
    let work = async move {
        let _slot = slot;
        let attestation = enclave(&app, request).await?;
        Ok(Json(json!({ "attestation": attestation })))
    };
    let done = tokio::spawn(work.in_current_span()).await;
    done.unwrap_or_else(|_| failed())
}

/// What a client is told when its request's task panics.
fn failed<T>() -> Answer<T> {
    let why = "the attester failed".to_string();
    Err((StatusCode::INTERNAL_SERVER_ERROR, why))
}

/// Until the chain's registry holds the enclave's key, the chain refuses what the enclave signs, and a client that
/// relays it anyway counts the refusals against its request until it gives the request up. Answered as unavailable,
/// the client waits instead. A chain that does not answer holds back a key never seen registered, which a restart's is,
/// and not one that was: no one takes a single key out of a registry.
async fn registered(app: &Arc<App>) -> Answer<()> {
    let asked = app.clone();
    let ask = async move { ask_registry(&asked).await };
    app.held.get(ask).await.unwrap_or_else(failed)
}

async fn ask_registry(app: &Arc<App>) -> Answer<()> {
    let unavailable = |why: &str| (StatusCode::SERVICE_UNAVAILABLE, why.to_string());
    let info = info(app).await?;
    let key: Address = (info["address"].as_str())
        .and_then(|a| a.parse().ok())
        .ok_or_else(|| unavailable("the enclave names no address"))?;
    let registry = IAttesterRegistry::new(app.registry, &app.provider);
    let held = tokio::time::timeout(RPC_TIMEOUT, async { registry.isAttester(key).call().await });
    let held = held.await.map_err(anyhow::Error::from);
    match held.and_then(|r| r.map_err(Into::into)) {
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
    use parking_lot::Mutex;
    use zerc20_common::enclave::Target;

    /// An app whose chain does not answer, beside an enclave that answers `attestation` to every request.
    fn app(attestation: Result<Value, String>) -> App {
        let silent = "http://127.0.0.1:1".parse().unwrap();
        App {
            chain: 1,
            registry: Address::ZERO,
            provider: ProviderBuilder::new().connect_http(silent).erased(),
            enclave: Target::local(Arc::new(move |_: Request, _| attestation.clone())).unwrap(),
            slots: Default::default(),
            info: Default::default(),
            held: Default::default(),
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
        let failing = Arc::new(app(Err("no attestation document".into())));
        assert!(unavailable(info(&failing).await.map(drop)));
        assert!(unavailable(ask_registry(&failing).await));

        // the chain does not answer: a key never seen registered waits, as after a restart
        let app = Arc::new(app(Ok(json!({ "address": key }))));
        assert!(unavailable(ask_registry(&app).await));
        // and one the registry held goes on
        *app.registered.lock() = Some(key);
        assert!(ask_registry(&app).await.is_ok());
        *app.registered.lock() = Some(Address::repeat_byte(8));
        assert!(unavailable(ask_registry(&app).await));
    }

    /// Headers as the proxy sends them for a client at `address`.
    fn from(address: &str) -> HeaderMap {
        HeaderMap::from_iter([("x-forwarded-for".parse().unwrap(), address.parse().unwrap())])
    }

    fn merge_of(inputs: usize, witness: usize) -> Json<Body<Merge>> {
        let statement = Merge {
            chainId: U256::from(1),
            nullifiers: vec![U256::ZERO; inputs],
            ..Default::default()
        };
        let witness = vec![0; witness].into();
        Json(Body { statement, witness })
    }

    fn transact_of(witness: usize) -> Json<Body<Transact>> {
        let statement = Transact {
            chainId: U256::from(1),
            ..Default::default()
        };
        let witness = vec![0; witness].into();
        Json(Body { statement, witness })
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn a_witness_no_wallet_makes_is_refused_and_the_largest_one_does_make_is_not() {
        /// What sealing adds: the encapsulated key and the tag.
        const SEAL: usize = 48;
        let key = Address::repeat_byte(7);
        let app = Arc::new(app(Ok(json!({ "address": key }))));
        *app.registered.lock() = Some(key);
        let state = || State(app.clone());
        let status = |r: Res| r.err().map(|(status, _)| status);

        let full = merge_of(MERGE_INPUTS, MERGE_INPUTS * (8 << 10) + SEAL);
        assert_eq!(status(merge(state(), from("a"), full).await), None);
        let spend = transact_of((16 << 10) + SEAL);
        assert_eq!(status(transact(state(), from("a"), spend).await), None);

        let refused = Some(StatusCode::BAD_REQUEST);
        let inputs = merge_of(MERGE_INPUTS + 1, 0);
        assert_eq!(status(merge(state(), from("a"), inputs).await), refused);
        // the length goes with the inputs the statement names
        let long = merge_of(1, MERGE_INPUTS * MERGE_INPUT);
        assert_eq!(status(merge(state(), from("a"), long).await), refused);
        let long = transact_of(WITNESS + 1);
        assert_eq!(status(transact(state(), from("a"), long).await), refused);

        let root_of = |commitments| {
            let witness = RootWitness {
                frontier: Default::default(),
                commitments: vec![Default::default(); commitments],
                proved: None,
            };
            let statement = RootTransition::default();
            Json(Body { statement, witness })
        };
        let long = root(state(), from("a"), root_of(COMMITMENTS + 1)).await;
        assert_eq!(status(long), refused);
        let part = root(state(), from("a"), root_of(COMMITMENTS)).await;
        assert_eq!(status(part), None);
        // the root prover beside the attester sets the size of its own parts
        let local = root(state(), HeaderMap::new(), root_of(COMMITMENTS + 1)).await;
        assert_eq!(status(local), None);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn a_client_that_hangs_up_keeps_its_slot_until_the_enclave_is_done() {
        let key = Address::repeat_byte(7);
        let (release, gate) = std::sync::mpsc::channel::<()>();
        let gate = Mutex::new(gate);
        let mut app = app(Err(String::new()));
        app.enclave = Target::local(Arc::new(move |request: Request, _| {
            if !matches!(request, Request::Attestation) {
                gate.lock().recv().map_err(|e| e.to_string())?;
            }
            Ok(json!({ "address": key }))
        }))
        .unwrap();
        *app.registered.lock() = Some(key);
        let app = Arc::new(app);
        let ask = || transact(State(app.clone()), from("a"), transact_of(0));

        // both of the client's requests hang up while the enclave works on them
        for _ in 0..2 {
            let hung_up = tokio::time::timeout(Duration::from_millis(200), ask()).await;
            assert!(hung_up.is_err());
        }
        assert_eq!(ask().await.unwrap_err().0, StatusCode::SERVICE_UNAVAILABLE);
        for _ in 0..3 {
            release.send(()).unwrap();
        }
        // the enclave is done with them a moment later
        let mut answer = ask().await;
        for _ in 0..100 {
            if answer.is_ok() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
            answer = ask().await;
        }
        assert!(answer.is_ok());
    }
}
