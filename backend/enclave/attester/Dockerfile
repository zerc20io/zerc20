# The attester's Nitro Enclave image. From the repository root:
#   backend/eif.sh attester attester.eif   # prints PCR0
# A commit builds the same PCR0 on any machine: base images are pinned by digest, the build is --locked, and the
# binary's time is set, as PCR0 measures each file's time with its bytes. Publish the PCR0 of every release: wallets
# check it, and each chain's AttesterRegistry allows it.
FROM rust:1.97.1-bookworm@sha256:0e2bcaef56d041a486784e54104a81aebe0da44bd03019bd70bc0401e42e4a97 AS build
WORKDIR /src
# not rust-toolchain.toml: the image's toolchain is the same, and the file's wasm target is for storage/
# The build sees only what Dockerfile.dockerignore lets in. The root manifest is there for the lints zkp and the
# protocol crate take from it, and the lockfile is the enclaves' own.
COPY Cargo.toml ./
COPY zkp zkp
COPY backend backend
WORKDIR /src/backend/enclave
RUN cargo build --release --locked -p zerc20-attester-enclave --features nitro \
  && touch -d @0 target/release/attester-enclave

FROM debian:bookworm-slim@sha256:7c7b2c966bc9ee8cedfeef67e0e279108992c77681fa595db4a9d65c06ccc587
COPY --from=build /src/backend/enclave/target/release/attester-enclave /enclave
CMD ["/enclave"]
