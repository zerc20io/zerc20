//! The attester's host: passes a statement and its witness to the enclave, which checks them and signs. The host
//! decides nothing of what a signature vouches for, since anyone may run one beside an enclave of the same image:
//! that is all checked inside. It only holds a request back while the chain would refuse the enclave's signature.
mod api;
mod fresh;
mod slots;

use alloy::primitives::Address;
use alloy::providers::{DynProvider, Provider, ProviderBuilder};
use alloy::signers::local::PrivateKeySigner;
use anyhow::{Result, anyhow};
use axum::http::StatusCode;
use fresh::Fresh;
use parking_lot::Mutex;
use serde_json::Value;
use slots::Slots;
use std::sync::Arc;
use std::time::Duration;
use tracing::{info, warn};
use zerc20_attester_enclave::{Enclave, PORT, Request};
use zerc20_common::enclave::Target;
use zerc20_common::{Chain, each_chain, env_u64, serve};
use zerc20_enclave::Reply;

const ENCLAVE_POLL: Duration = Duration::from_secs(10);
/// How long the enclave may take over a request.
const TIMEOUT: Duration = Duration::from_secs(30);

/// An answer, or the error a client gets.
pub type Answer<T> = Result<T, (StatusCode, String)>;

pub struct App {
    chain: u64,
    /// The chain's `AttesterRegistry`, in whose domain the enclave signs.
    registry: Address,
    provider: DynProvider,
    enclave: Target,
    /// Every chain's, as the enclave is.
    slots: Arc<Slots>,
    /// The enclave's keys and attestation document: every chain's too.
    info: Fresh<Answer<Value>>,
    /// Whether the registry holds the enclave's key.
    held: Fresh<Answer<()>>,
    /// The enclave's key the registry was last seen to hold.
    registered: Mutex<Option<Address>>,
}

impl App {
    /// One request over a fresh connection.
    async fn ask(&self, request: Request) -> Result<Reply> {
        self.enclave.ask(request, TIMEOUT).await
    }
}

#[tokio::main]
async fn main() -> Result<()> {
    zerc20_common::init_logging()?;
    let enclave = match std::env::var("DEV_SIGNING_KEY").ok() {
        Some(key) => {
            let signer: PrivateKeySigner = key.parse()?;
            warn!(
                "DEV_SIGNING_KEY: the enclave's logic runs in this process and signs as {}, a key no attestation \
                 document vouches for.",
                signer.address()
            );
            let e = Arc::new(Enclave::new(signer));
            Target::local(Arc::new(move |r, _| e.handle(r)))?
        }
        None => Target::Vsock(env_u64("ENCLAVE_CID", 16).try_into()?, PORT),
    };
    // serve only once the enclave answers
    let address = loop {
        let info = enclave.ask(Request::Attestation, TIMEOUT).await;
        match info.and_then(|reply| reply.map_err(|e| anyhow!(e))) {
            Ok(info) => break info["address"].as_str().unwrap_or_default().to_string(),
            Err(e) => warn!("asking the enclave: {e:#}"),
        }
        tokio::time::sleep(ENCLAVE_POLL).await;
    };
    info!(
        "the enclave signs as {address}, once each chain's registry holds its attestation document"
    );
    // one enclave signs for every chain, so they share its slots and its document
    let (slots, info) = (Arc::new(Slots::default()), Fresh::default());
    each_chain(move |c| run(c, enclave, slots.clone(), info.clone())).await
}

async fn run(
    c: Chain,
    enclave: Target,
    slots: Arc<Slots>,
    info: Fresh<Answer<Value>>,
) -> Result<()> {
    let provider = ProviderBuilder::new()
        .connect_http(c.env("RPC_URL")?.parse()?)
        .erased();
    // Named here and not read from the Verifier: an enclave registers before a Verifier turns to the registry.
    let registry = c.contract(&provider, "REGISTRY").await?;
    let chain = provider.get_chain_id().await?;
    let app = Arc::new(App {
        chain,
        registry,
        provider,
        enclave,
        slots,
        info,
        held: Fresh::default(),
        registered: Mutex::default(),
    });
    info!("attesting on chain {chain} for the registry {registry}");
    let listen = c.var("LISTEN").unwrap_or("0.0.0.0:3002".into());
    serve(&listen, api::router(app)).await
}
