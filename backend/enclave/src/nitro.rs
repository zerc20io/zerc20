//! The enclave's half: its vsock listener, and attestation documents and randomness from the Nitro Security Module.
//! Runs in a Nitro Enclave only; a development host runs its node's logic in its own process instead.
use crate::Handler;
use aws_nitro_enclaves_nsm_api::api::{Request, Response};
use aws_nitro_enclaves_nsm_api::driver::{nsm_init, nsm_process_request};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use serde::de::DeserializeOwned;
use serde_bytes::ByteBuf;

/// Answers the host with `handler` on vsock `port`, for as long as the enclave runs.
pub fn listen<R: DeserializeOwned + 'static>(
    port: u32,
    handler: Handler<R>,
) -> std::io::Result<()> {
    let listener = vsock::VsockListener::bind_with_cid_port(vsock::VMADDR_CID_ANY, port)?;
    eprintln!("listening on vsock port {port}");
    crate::serve(listener.incoming(), handler);
    Ok(())
}

/// The Nitro Security Module.
#[derive(Clone, Copy)]
pub struct Nsm(i32);

impl Nsm {
    pub fn open() -> anyhow::Result<Self> {
        let fd = nsm_init();
        anyhow::ensure!(fd >= 0, "no NSM device: this runs in a Nitro Enclave only");
        Ok(Self(fd))
    }

    /// A fresh attestation document over `public_key` and, unless empty, `user_data`, base64: its certificate is
    /// short-lived, so none is kept.
    pub fn attest(self, public_key: &[u8], user_data: &[u8]) -> Result<String, String> {
        let request = Request::Attestation {
            user_data: (!user_data.is_empty()).then(|| ByteBuf::from(user_data)),
            nonce: None,
            public_key: Some(ByteBuf::from(public_key)),
        };
        match nsm_process_request(self.0, request) {
            Response::Attestation { document } => Ok(STANDARD.encode(document)),
            other => Err(format!("NSM: {other:?}")),
        }
    }

    /// 32 bytes of the hypervisor's entropy, which the enclave's own kernel has little of at start.
    pub fn random(self) -> anyhow::Result<[u8; 32]> {
        let (mut out, mut filled) = ([0; 32], 0);
        // one answer may hold fewer bytes than are needed
        while filled < out.len() {
            match nsm_process_request(self.0, Request::GetRandom) {
                Response::GetRandom { random } if !random.is_empty() => {
                    let n = random.len().min(out.len() - filled);
                    out[filled..filled + n].copy_from_slice(&random[..n]);
                    filled += n;
                }
                other => anyhow::bail!("NSM: {other:?}"),
            }
        }
        Ok(out)
    }
}
