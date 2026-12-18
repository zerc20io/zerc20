//! The attester's Nitro Enclave: answers its host over vsock. It has no development path: a development host runs the
//! same logic in its own process, so nothing the host sends can switch a real enclave into it.
use alloy::signers::local::PrivateKeySigner;
use serde_json::json;
use std::sync::Arc;
use zerc20_attester_enclave::{Enclave, PORT, Request};
use zerc20_enclave::nitro::{Nsm, listen};

fn main() -> anyhow::Result<()> {
    let nsm = Nsm::open()?;
    let enclave = Arc::new(Enclave::new(signer(nsm)?));
    listen(
        PORT,
        Arc::new(move |request, _| match request {
            Request::Attestation => {
                let mut info = enclave.info();
                // The document names both keys: the one witnesses are sealed to, where wallets read it, and the
                // signing key's address as user data, where the registry reads it.
                let document = nsm.attest(enclave.public_key(), enclave.address().as_slice())?;
                info["attestation"] = json!(document);
                Ok(info)
            }
            other => enclave.handle(other),
        }),
    )?;
    Ok(())
}

/// A signing key that exists in this enclave alone, made at each start. Its bytes are the kernel's mixed with the
/// hypervisor's, so it is as unpredictable as the better of the two: an enclave starts with little entropy of its own.
fn signer(nsm: Nsm) -> anyhow::Result<PrivateKeySigner> {
    let mut key = PrivateKeySigner::random().to_bytes();
    for (byte, entropy) in key.iter_mut().zip(nsm.random()?) {
        *byte ^= entropy;
    }
    // all but about 2^-128 of 32-byte strings are keys
    Ok(PrivateKeySigner::from_bytes(&key)?)
}
