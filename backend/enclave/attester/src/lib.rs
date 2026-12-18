//! What the attester's host and its Nitro Enclave share: the enclave's logic and the protocol between them. The
//! statements, sealing and checks are in `zerc20_attester_proto`, which wallets share too.
use zerc20_attester_proto::{Merge, RageExit, RootTransition, Transact, WITNESS, check};

use alloy::primitives::{Address, Bytes, Signature, U256};
use alloy::signers::SignerSync;
use alloy::signers::local::PrivateKeySigner;
use alloy::sol_types::{Eip712Domain, SolStruct};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use zerc20_attester_proto::WitnessKey;
use zerc20_attester_proto::check::RootWitness;
use zerc20_enclave::Reply;

/// The enclave's vsock port.
pub const PORT: u32 = 5005;
/// One request from the host to the enclave. `registry` is the `AttesterRegistry` whose domain the signature is in:
/// the host names it, and a signature in another registry's domain is none on this one.
#[derive(Serialize, Deserialize)]
pub enum Request {
    /// The key witnesses are sealed to, the attester's address, and (Nitro only) an attestation document over both.
    Attestation,
    Transact {
        registry: Address,
        statement: Transact,
        witness: Bytes,
    },
    Merge {
        registry: Address,
        statement: Merge,
        witness: Bytes,
    },
    RageExit {
        registry: Address,
        statement: RageExit,
        witness: Bytes,
    },
    /// A root transition holds no chain id, since the same commitments move the same tree alike on any chain: the
    /// ledger's own root state and hash chain bind it to one.
    Root {
        registry: Address,
        chain: u64,
        statement: RootTransition,
        /// Boxed: its frontier alone is several times the size of any other request.
        witness: Box<RootWitness>,
    },
}

/// The enclave's state. Both keys are made at its start and live only in its memory, so each belongs to one enclave
/// instance, and no host ever holds what signs.
pub struct Enclave {
    key: WitnessKey,
    signer: PrivateKeySigner,
}

impl Default for Enclave {
    fn default() -> Self {
        Self::new(PrivateKeySigner::random())
    }
}

impl Enclave {
    pub fn new(signer: PrivateKeySigner) -> Self {
        Self {
            key: WitnessKey::default(),
            signer,
        }
    }

    pub fn public_key(&self) -> &[u8] {
        self.key.public_key()
    }

    /// The address the enclave signs as: what the registry records for its attestation document.
    pub fn address(&self) -> Address {
        self.signer.address()
    }

    pub fn info(&self) -> Value {
        json!({
            "publicKey": self.key.public_key(),
            "address": self.address(),
            "attestation": null,
        })
    }

    /// Signs a statement once its witness checks out. Nothing the host says is trusted: whoever runs an enclave of
    /// this image gets a signature for exactly the statements a witness proves.
    pub fn handle(&self, request: Request) -> Reply {
        match request {
            Request::Attestation => Ok(self.info()),
            Request::Transact {
                registry,
                statement,
                witness,
            } => {
                check::transact(&statement, &self.open(&witness)?)?;
                self.sign(registry, statement.chainId, &statement)
            }
            Request::Merge {
                registry,
                statement,
                witness,
            } => {
                check::merge(&statement, &self.open(&witness)?)?;
                self.sign(registry, statement.chainId, &statement)
            }
            Request::RageExit {
                registry,
                statement,
                witness,
            } => {
                check::rage_exit(&statement, &self.open(&witness)?)?;
                self.sign(registry, statement.chainId, &statement)
            }
            Request::Root {
                registry,
                chain,
                statement,
                witness,
            } => {
                let chain = U256::from(chain);
                // Moves compose: where this enclave has signed the move from the old state to a state between, the
                // witness has only the rest to prove. The signature is this enclave's own, on a statement it
                // checked, so it stands for the commitments of that first part.
                let rest = match &witness.proved {
                    None => statement.clone(),
                    Some(p) => {
                        let first = RootTransition {
                            newIndex: p.index,
                            newHashChain: p.hash_chain,
                            newRoot: p.root,
                            ..statement.clone()
                        };
                        let hash = first.eip712_signing_hash(&domain(registry, chain));
                        let signer = Signature::from_raw(&p.attestation)
                            .ok()
                            .and_then(|s| s.recover_address_from_prehash(&hash).ok());
                        if signer != Some(self.address()) {
                            return Err(
                                "this enclave has not signed the first part: attest it again"
                                    .into(),
                            );
                        }
                        RootTransition {
                            oldIndex: p.index,
                            oldHashChain: p.hash_chain,
                            oldRoot: p.root,
                            ..statement.clone()
                        }
                    }
                };
                check::root_transition(&rest, &witness)?;
                self.sign(registry, chain, &statement)
            }
        }
    }

    fn open(&self, sealed: &[u8]) -> Result<Vec<u8>, String> {
        self.key
            .open(WITNESS, sealed)
            .ok_or_else(|| "the witness does not open: fetch /attestation again".into())
    }

    /// The attestation `AttesterRegistry.check` recovers: r, s, v (27 or 28) over the EIP-712 hash in its domain.
    fn sign<T: SolStruct>(&self, registry: Address, chain_id: U256, statement: &T) -> Reply {
        let signature = self
            .signer
            .sign_hash_sync(&statement.eip712_signing_hash(&domain(registry, chain_id)))
            .map_err(|e| e.to_string())?;
        Ok(json!(Bytes::from(signature.as_bytes())))
    }
}

/// The `AttesterRegistry`'s EIP-712 domain on a chain.
pub fn domain(registry: Address, chain_id: U256) -> Eip712Domain {
    Eip712Domain::new(
        Some("zERC20 Attester".into()),
        Some("1".into()),
        Some(chain_id),
        Some(registry),
        None,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloy::primitives::keccak256;
    use std::sync::Arc;
    use zerc20_attester_proto::check::Proved;
    use zerc20_attester_proto::seal;
    use zerc20_enclave::{call, serve};

    #[test]
    fn type_hashes_match_the_contracts() {
        // contracts/src/Verifier.sol
        assert_eq!(
            Transact::default().eip712_type_hash(),
            keccak256(
                "Transact(uint256 tokenId,uint256 chainId,uint256 commitmentRoot,uint256 aspRoot,uint256 nullifier0,\
                 uint256 nullifier1,uint256 withdrawRecipient,uint256 withdrawAmount,uint256 withdrawIntent,\
                 uint256 noteHash1,uint256 noteHash2)"
            )
        );
        assert_eq!(
            Merge::default().eip712_type_hash(),
            keccak256(
                "Merge(uint256 tokenId,uint256 chainId,uint256 commitmentRoot,uint256 aspRoot,uint256[] nullifiers,\
                 uint256 noteHash,uint256 fee,uint256 feeRecipient)"
            )
        );
        assert_eq!(
            RageExit::default().eip712_type_hash(),
            keccak256(
                "RageExit(uint256 nullifier,uint256 chainId,uint256 commitmentIndex,uint256 burnAddress)"
            )
        );
        // contracts/src/CommitmentLedger.sol
        assert_eq!(
            RootTransition::default().eip712_type_hash(),
            keccak256(
                "RootTransition(uint64 oldIndex,uint256 oldHashChain,uint256 oldRoot,uint64 newIndex,\
                 uint256 newHashChain,uint256 newRoot)"
            )
        );
    }

    #[test]
    fn signs_what_a_witness_proves_over_a_socket() {
        let enclave = Arc::new(Enclave::default());
        let me = enclave.address();
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let e = enclave.clone();
        std::thread::spawn(move || serve(listener.incoming(), Arc::new(move |r, _| e.handle(r))));
        let ask = |r: &Request| call(std::net::TcpStream::connect(addr).unwrap(), r, None).unwrap();
        let registry = Address::repeat_byte(0x11);
        let sealed = |w: &dyn Fn() -> Vec<u8>| seal(WITNESS, enclave.public_key(), &w()).unwrap();
        let signer_of = |reply: Value, hash| {
            let sig: Bytes = serde_json::from_value(reply).unwrap();
            let sig = Signature::from_raw(&sig).unwrap();
            sig.recover_address_from_prehash(&hash).unwrap()
        };

        let (statement, witness) = check::tests::burn_and_note();
        let witness = sealed(&|| serde_json::to_vec(&witness).unwrap());
        let request = |statement: &Transact| Request::Transact {
            registry,
            statement: statement.clone(),
            witness: witness.clone(),
        };
        let hash = statement.eip712_signing_hash(&domain(registry, statement.chainId));
        assert_eq!(signer_of(ask(&request(&statement)).unwrap(), hash), me);
        let mut other = statement.clone();
        other.withdrawAmount += U256::from(1);
        assert!(ask(&request(&other)).is_err());

        let (statement, witness) = check::tests::exit();
        let witness = sealed(&|| serde_json::to_vec(&witness).unwrap());
        let request = |statement: &RageExit| Request::RageExit {
            registry,
            statement: statement.clone(),
            witness: witness.clone(),
        };
        let hash = statement.eip712_signing_hash(&domain(registry, statement.chainId));
        assert_eq!(signer_of(ask(&request(&statement)).unwrap(), hash), me);
        let mut other = statement.clone();
        other.nullifier += U256::from(1);
        assert!(ask(&request(&other)).is_err());

        let (statement, witness) = check::tests::transition(5, 3);
        let request = |statement: &RootTransition| Request::Root {
            registry,
            chain: 7,
            statement: statement.clone(),
            witness: Box::new(witness.clone()),
        };
        let hash = statement.eip712_signing_hash(&domain(registry, U256::from(7)));
        assert_eq!(signer_of(ask(&request(&statement)).unwrap(), hash), me);
        let mut other = statement.clone();
        other.newRoot += U256::from(1);
        assert!(ask(&request(&other)).is_err());

        // A move in two parts: the second request holds the commitments of the second part alone, and the enclave's
        // signature on the first. It gives the signature on the whole move that one request for it gives.
        let (first, first_witness) = check::tests::transition(5, 2);
        let (second, mut rest) = check::tests::transition(7, 1);
        assert_eq!(
            (second.oldRoot, second.newRoot),
            (first.newRoot, statement.newRoot)
        );
        let root = |chain, statement: &RootTransition, witness: &RootWitness| Request::Root {
            registry,
            chain,
            statement: statement.clone(),
            witness: Box::new(witness.clone()),
        };
        let proved = |attestation: Value| {
            Some(Proved {
                index: first.newIndex,
                hash_chain: first.newHashChain,
                root: first.newRoot,
                attestation: serde_json::from_value(attestation).unwrap(),
            })
        };
        rest.proved = proved(ask(&root(7, &first, &first_witness)).unwrap());
        assert_eq!(
            signer_of(ask(&root(7, &statement, &rest)).unwrap(), hash),
            me
        );
        // not for another new state than the second part's commitments give, nor from another old state than the
        // first part's
        assert!(ask(&root(7, &other, &rest)).is_err());
        let mut elsewhere = statement.clone();
        elsewhere.oldRoot += U256::from(1);
        assert!(ask(&root(7, &elsewhere, &rest)).is_err());
        // nor on a first part signed in another chain's domain, or by another enclave, as one before a restart is
        rest.proved = proved(ask(&root(8, &first, &first_witness)).unwrap());
        assert!(ask(&root(7, &statement, &rest)).is_err());
        let stranger = Enclave::default().handle(root(7, &first, &first_witness));
        rest.proved = proved(stranger.unwrap());
        assert!(ask(&root(7, &statement, &rest)).is_err());

        let info = ask(&Request::Attestation).unwrap();
        assert_eq!(info["address"], json!(me));
    }
}
