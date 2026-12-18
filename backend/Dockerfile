# Every node that runs on a host, from the repository root:
#   docker build -f backend/Dockerfile -t zerc20-host .
# The merge prover's host runs from it too, on the prover's own instance. The enclaves' images are
# backend/enclave/attester/Dockerfile and backend/enclave/merge-prover/Dockerfile.
FROM rust:1.97.1-bookworm@sha256:0e2bcaef56d041a486784e54104a81aebe0da44bd03019bd70bc0401e42e4a97 AS build
WORKDIR /src
# not rust-toolchain.toml: the image's toolchain is the same, and the file's wasm target is for storage/
COPY Cargo.toml Cargo.lock ./
COPY zkp zkp
COPY backend backend
RUN cargo build --release --locked -p zerc20-indexer -p zerc20-root-prover -p zerc20-asp -p zerc20-attester \
  -p zerc20-transact-relayer -p zerc20-deposit-relayer -p zerc20-merge-prover -p zerc20-watcher -p zerc20-treasurer

FROM debian:bookworm-slim@sha256:7c7b2c966bc9ee8cedfeef67e0e279108992c77681fa595db4a9d65c06ccc587
# what the nodes' HTTPS clients trust
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates && rm -rf /var/lib/apt/lists/*
COPY --from=build /src/target/release/zerc20-indexer /src/target/release/zerc20-root-prover \
  /src/target/release/zerc20-asp /src/target/release/zerc20-attester /src/target/release/zerc20-transact-relayer \
  /src/target/release/zerc20-deposit-relayer /src/target/release/zerc20-merge-prover /src/target/release/zerc20-watcher \
  /src/target/release/zerc20-treasurer /usr/local/bin/
