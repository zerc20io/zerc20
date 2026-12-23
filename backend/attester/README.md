# attester

Signs the statements of `Verifier.transact`, `Verifier.merge` and `Verifier.rageExit`, and of the ledger's
`proveRootTransition` (EIP-712 `Transact`, `Merge`, `RageExit` and `RootTransition`), once it has checked them. It is a
second, independent check beside every proof: a forged proof moves nothing without its signature. It is a host process
and an AWS Nitro Enclave on the same instance. One host serves every chain in `CHAINS` (`backend/README.md`), and one
enclave signs for them all.

## Why it looks like this

**Anyone may run one.** A signature that only one operator's enclave gives would let that operator refuse an exit.
So the contracts take the signature of any enclave that runs an allowed image, whoever hosts it:

- An enclave makes its signing key as it starts and never lets it out. Its attestation document, signed by AWS, names
  the image it runs (PCR0) and that key's address.
- Each chain's `AttesterRegistry` checks such a document on chain and records the key (`scripts/register.sh`, which
  anyone may run for any enclave). It allows images, never operators or keys.
- So the image is the whole of what is trusted: its source is public, and a commit builds the same PCR0 on any
  machine (`backend/eif.sh`).
- A new image takes every registry and every wallet to name it, so little moves one. The enclaves are a workspace of
  their own (`backend/enclave`) with a lockfile of their own, built from that directory, the protocol crate and
  `zkp` alone: a node's code or dependencies never reach an image. `backend/enclave/pcr0s` holds what the commit
  builds, and CI fails a change that moves a PCR0 without saying so there.

**The enclave checks everything a signature vouches for; the host decides nothing.** A host passes requests on, and
whoever runs one can send its enclave anything. So nothing the host says is trusted, and no check lives outside the
enclave: none there could be enforced on a host someone else runs. That is why the attester screens no recipient.
Screening is the relayer's, for what it sends (`backend/transact-relayer`), and the protocol's `Blocklist` holds for
everyone.

**The witness is checked against the protocol's definitions, not against the circuits.**
`proto/src/check.rs` recomputes the statement from the witness with the native primitives in
`zkp/src/primitives.rs` and `zkp/src/commitments.rs`. Running the circuits' constraints
(`MergeCircuit` and `is_satisfied`, or the circom witness) would trust an under-constrained circuit
a second time.

A spend (JoinSplit's `in0`, a real `in1`, and every merge input) is checked like this:

- The note is owned by the public key of the witness's signing key `ak` and nullifying key `nk`. `ak` is a point of
  prime order and not the identity. The witness's own public keys are ignored.
- The owner signed the statement under `ak` (`zkp/src/auth.rs`): a transact's EIP-712 struct hash, or a merge's
  nullifier chain, output owner and salt, and fee.
- For a burn deposit, the burn address has its proof of work, the value is not 0, and the ASP
  approved the deposit at the deposit's own position.
- The leaf sits under `commitmentRoot` at an index below 2^32.
- The nullifier is keyed by that position.

**A witness holds no private key**, only what each input's private key derives and its owner's signature. A
compromised enclave learns the inputs, and with their nullifying keys it can link those keys' spends, but it can spend
nothing: JoinSplit needs the private key, and a merge its owners' signature on that very merge (`zkp/README.md`, Keys).
It can still sign any statement, which matters only together with a circuit soundness bug.

The check also covers range checks on every amount, address, token and chain id, canonical field
elements (never reduced mod p), conservation, distinct nullifiers, and a zero recipient and
`withdrawIntent` when nothing is withdrawn. The intent is otherwise not interpreted here. The
contract enforces the rest: fresh nullifiers, an accepted `aspRoot`, a proved root, a nonzero
recipient on a withdrawal, and an intent it knows.

A rage exit is checked the same way, with no ASP: the nullifier and the burn address are those of the witness's keys
and salt, the address has its proof of work, and its owner signed the exit. The contract finds the deposit at that
address in the ledger itself.

**A root is appended, not trusted.** A root transition's witness is the tree's frontier before it and the
commitments it adds, in the clear: they are public. The enclave checks the frontier against the root the transition
starts from, appends each commitment's leaf, and signs only the root and the hash chain that gives. The ledger holds
the hash chain of every commitment, so a signature over other commitments than the chain's fails there. A soundness
bug in the root circuit therefore forges no root: the forger would also need an enclave to append wrongly.

A move over many commitments is attested in parts, so that no request has to carry them all. Moves compose: with
the enclave's own signature on the move from the old state to a state between, the witness is the frontier there and
the commitments after it. The enclave takes only a signature of its own key, which it makes at each start, so a part
it signed stands for commitments it appended.

**The host never sees a witness.** Wallets seal it to the enclave's X25519 key with HPKE. The host
can still replay a sealed witness under statements of its own, so a witness that does not prove
its statement gets one error, whatever the reason, and a merge's fee above its value takes the
work of one below it: which check failed, or how long it took, would tell which fees are above the
value, and so the value. A burn input still takes more work than a note, so the time an answer
takes can tell the host which inputs are burns, and whether a transact's second input is padding;
and a merge's owners do not sign its ASP root, so a merge of notes alone proves any, and one with a
burn does not. The enclave logs nothing about a request.

**The signing key exists in one enclave's memory.** It is made at each start, from the kernel's randomness mixed
with the hypervisor's. Nothing stores it and nothing can load one, so there is no key for a host, an operator or a
cloud account to take or to hand to other code. The price is that a restarted enclave signs with a key no registry
holds: its signatures count from when its document is registered on each chain. Until then its host serves the
document and answers every request for a signature as unavailable, so that a wallet waits and relays nothing the
chain would refuse. A registry takes a document for an hour after it is made, so one that leaked later registers
nothing.

**The host bounds what the enclave takes on.** One small enclave serves every chain, and running it out of memory
costs its key: every chain is then without this attester until someone registers the next one. So the host lets in a
few requests at once, fewer from any one client, and no witness larger than a wallet makes. The rest wait a moment and
are then told to come back, which a wallet does by itself for all but a rage exit: that one its user starts again. A
slot of its own keeps roots moving whatever the load. The attestation document, and whether the registry holds the key,
are the same for everyone, so each is asked for once and served for a few seconds. The host tells clients
apart by the `X-Forwarded-For` a proxy adds, so an attester open to others needs a proxy in front that sets it:
without one, everyone shares the root prover's slot.

**The enclave binary has no development path.** In development the host runs the same logic in
its own process, over a loopback socket, with `DEV_SIGNING_KEY`. Nothing the host sends can switch
a real enclave into it.

## API

|                    |                                                                                                                                                                                                     |
| ------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `GET /attestation` | `{publicKey, attestation, address}`: the key to seal witnesses to (32 bytes), an NSM attestation document seconds old at most (base64, `null` in development), and the address the enclave signs as |
| `POST /transact`   | `{statement, witness}` → `{attestation}`                                                                                                                                                            |
| `POST /merge`      | `{statement, witness}` → `{attestation}`                                                                                                                                                            |
| `POST /rage-exit`  | `{statement, witness}` → `{attestation}`                                                                                                                                                            |
| `POST /root`       | `{statement, witness}` → `{attestation}`; the witness is not sealed                                                                                                                                 |

- `statement` is `TransactSignals` (`{tokenId, chainId, commitmentRoot, aspRoot, nullifier0, …}`),
  `{tokenId, chainId, commitmentRoot, aspRoot, nullifiers, noteHash, fee, feeRecipient}`,
  `{nullifier, chainId, commitmentIndex, burnAddress}` or
  `{oldIndex, oldHashChain, oldRoot, newIndex, newHashChain, newRoot}`. Numbers are decimal or `0x` strings.
- `attestation` is the 65-byte signature (`r‖s‖v`) that goes beside the proof, in the domain of this chain's
  `AttesterRegistry` (`zERC20 Attester`, version 1).
- The document's `public_key` is the key witnesses are sealed to, and its `user_data` the signing key's address.

| status | meaning                                                                                |
| ------ | -------------------------------------------------------------------------------------- |
| 400    | wrong chain, a request over the limits, or a witness that does not prove the statement |
| 503    | the enclave is unavailable or busy: try again later                                    |

**Witnesses.** Plaintext is JSON:

- transact: the JoinSplit circuit's input JSON as snarkjs takes it (`zkp/circom/main/joinsplit.circom`), with each
  `private_key{0,1}` replaced by `auth_key{0,1}` (`[x, y]`), `nullifying_key{0,1}` and `signature{0,1}`
  (`{r: [x, y], s}`). Redundant fields such as `in_note0_public_key` and `auth_key_hash0` are ignored, and so are a
  dummy `in1`'s keys.
- merge: `{inputs: [{is_burn, auth_key, nullifying_key, signature, commitment_index, commitment_siblings,
note_value, note_salt, burn_salt, burn_from, burn_value, asp_siblings}, …], out_public_key, out_salt}`. These are
  `zkp::merge::MergeStep`'s fields; the output's opening is given once. The merge prover takes the same.
- rage exit: `{auth_key, nullifying_key, burn_salt, signature}`.
- root: `{frontier, commitments}`, the 32 nodes `zkp::tree::IncrementalTree::frontier` gives at `oldIndex` and each
  commitment's four fields, as plain JSON. With `proved: {index, hash_chain, root, attestation}`, the attestation
  this enclave gave for the move from `oldIndex` to that state, both start from that state instead.
- The wallet core's `signTransact`, `signMerge` and `signRageExit` make the first three from the witness the wallet
  proves with.

**Sealing.** The wire format is the encapsulated key (32 bytes) followed by the ciphertext, as `0x`
hex. `zerc20_attester_proto::seal` is the reference.

- HPKE (RFC 9180) base mode, with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and ChaCha20-Poly1305.
- `info` = `zerc20/attester/witness/v1`, `aad` empty.
- Pad the plaintext with trailing spaces to a fixed size, such as 16 KiB for a transact and 8 KiB
  per merge input. Its length otherwise leaks the amounts' digits.

**Wallets must verify `attestation` before sealing anything**, or the host could hand out its own
key and read every witness:

1. Check the COSE_Sign1 signature and its certificate chain up to the AWS Nitro Enclaves root
   (G1).
2. Check that PCR0 equals the value published for the release.
3. Take the key from the document's `public_key`, not from `publicKey`.

The key belongs to one enclave instance and changes when it restarts; a failure to open says to
fetch `/attestation` again. Behind a load balancer, keep each wallet on one instance.

## Run

| env                   |                                                                                            |
| --------------------- | ------------------------------------------------------------------------------------------ |
| `RPC_URL`, `REGISTRY` | the chain, and its `AttesterRegistry`, in whose domain the enclave signs                   |
| `ENCLAVE_CID`         | production: the enclave's CID (default 16)                                                 |
| `DEV_SIGNING_KEY`     | development, instead of an enclave: runs the enclave's logic in this process with this key |
| `LISTEN`, `RUST_LOG`  | default `0.0.0.0:3002`, `info`                                                             |

**Development** needs no Nitro:

```sh
DEV_SIGNING_KEY=0x… RPC_URL=… REGISTRY=… cargo run -p zerc20-attester
KEEP=1 backend/attester/scripts/e2e.sh   # or: a whole local stack, left running after the e2e
```

A local chain's registry takes a document nothing signed, so `Deploy.s.sol` registers the development key there
(`ATTESTERS`). On any other chain only an enclave's key registers.

```sh
cargo test -p zerc20-attester
backend/attester/scripts/e2e.sh
```

The e2e runs on anvil, Postgres and the indexer with `IndexerFixture`. `examples/e2e.rs` plays the wallet and the
root prover:

- It makes notes and burn deposits with known openings, and gets the ASP to approve one.
- It has the attester sign the root over them, a withdrawal from the deposit plus a note, a private transfer, a
  merge, and a rage exit of the other deposit. It submits each one, so the contracts check the signatures.
- It covers refusals: a root the commitments do not give, a tampered statement, another chain, and an exit its owner
  did not sign.

It needs what the indexer's e2e needs, and has to run outside the Claude Code sandbox for the same reason.

## Deploy on Nitro

1. **Build the image:**

   ```sh
   backend/eif.sh attester attester.eif
   ```

   Trust the PCR0 it prints, never one a host recorded: registries and every wallet trust it, and a host is what they
   guard against. The same commit prints the same PCR0 on any machine, so anyone can check it by building.

2. **Run it**, on an instance with Nitro Enclaves enabled:

   ```sh
   nitro-cli run-enclave --eif-path attester.eif --cpu-count 2 --memory 1024 --enclave-cid 16
   RPC_URL=… REGISTRY=… zerc20-attester
   ```

   Never use `--debug-mode`: it zeroes the PCRs, which no registry allows, and lets the host read the enclave.

3. **Register its key** on each chain, from any machine and any account with gas:

   ```sh
   ATTESTER_URL=https://… RPC_URL=… REGISTRY=0x… backend/attester/scripts/register.sh --account <keystore>
   ```

   The registry takes it if the image is one it allows (`allowImage`, the operator's call through the `AccessManager`:
   `contracts/README.md`). Checking one document costs most of a transaction's gas limit, after one transaction for
   each certificate above it that the chain has not seen. Again after every start of the enclave.

4. **Check:** the `/attestation` document verifies, `AttesterRegistry.isAttester` holds for its address, and one
   testnet transact goes through.
