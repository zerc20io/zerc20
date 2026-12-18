#!/usr/bin/env bash
# E2E: anvil + Postgres + indexer + an attester host in development mode, on contracts/script/IndexerFixture.s.sol.
# examples/e2e.rs plays the wallet and the root prover and submits what the attester signs, so the contracts check it.
# KEEP=1 leaves everything running afterwards, for local development.
source "$(dirname "$0")/../../indexer/scripts/common.sh"

IDX=127.0.0.1:3300
A=127.0.0.1:3301
DEV_KEY=0x7c852118294e51e653712a81e05800f419141751be58f605c371e15141b007a6 # anvil account 3

cargo build -q --release -p zerc20-indexer -p zerc20-attester --bin zerc20-indexer --bin zerc20-attester --example e2e
start_postgres
start_anvil
fixture "deploy()"
load_fixture
start e2e_attester "${IDX##*:}" "$ANVIL"
# not wait_synced, which cannot agree on an empty ledger; the example waits for each commitment itself
for _ in $(seq 100); do
  curl -sf "$IDX/status" >/dev/null 2>&1 && break
  sleep 0.2
done
REGISTRY=$(jq -r .registry contracts/deployments/indexer-fixture.json)
env RPC_URL="$ANVIL" REGISTRY="$REGISTRY" DEV_SIGNING_KEY=$DEV_KEY LISTEN="$A" \
  target/release/zerc20-attester >>"$LOGS/attester.log" 2>&1 &
pids+=($!)
for _ in $(seq 100); do
  curl -sf "$A/attestation" >/dev/null 2>&1 && break
  sleep 0.2
done
curl -sf "$A/attestation" >/dev/null 2>&1 || fail "the attester did not start: $(tail -5 "$LOGS/attester.log")"
RPC_URL=$ANVIL VERIFIER=$VERIFIER INDEXER_URL=http://$IDX ATTESTER_URL=http://$A target/release/examples/e2e ||
  fail "logs in $LOGS"
# A host whose key the registry does not hold answers as unavailable, so a client waits and relays nothing the chain
# would refuse.
B=127.0.0.1:3302
env RPC_URL="$ANVIL" REGISTRY="$REGISTRY" LISTEN="$B" \
  DEV_SIGNING_KEY=0x47e179ec197488593b187f80a00eb0da91f1b9d0b13f8733639f19c30a34926a \
  target/release/zerc20-attester >>"$LOGS/attester-unregistered.log" 2>&1 &
pids+=($!)
for _ in $(seq 100); do
  curl -sf "$B/attestation" >/dev/null 2>&1 && break
  sleep 0.2
done
exit_statement='{"nullifier":"0x1","chainId":"0x7a69","commitmentIndex":"0x0","burnAddress":"0x1"}'
answer=$(curl -s -w ' %{http_code}' -H 'content-type: application/json' \
  -d "{\"statement\":$exit_statement,\"witness\":\"0x\"}" "$B/rage-exit")
[ "$answer" = "the registry does not hold the enclave's key yet 503" ] ||
  fail "an unregistered attester answered: $answer"
echo PASS

if [ "${KEEP:-0}" = 1 ]; then
  echo "Running until Ctrl-C: anvil $ANVIL, Verifier $VERIFIER, indexer http://$IDX,"
  echo "attester http://$A (signs as anvil account 3). Logs in $LOGS."
  wait
fi
