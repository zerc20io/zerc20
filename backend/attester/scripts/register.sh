#!/usr/bin/env bash
# Registers a running attester's enclave on one chain. Anyone may, from anywhere: the registry takes the key from the
# enclave's own attestation document, so whoever sends it is trusted with nothing and only pays the gas.
#   ATTESTER_URL=https://… RPC_URL=… REGISTRY=0x… backend/attester/scripts/register.sh [cast send's flags for the sender]
# REGISTRY is the chain's AttesterRegistry: `attesterRegistry` in contracts/deployments/<chainId>.json.
# It fetches a fresh document from the attester's host, has the chain's validator check each certificate above it that
# the validator does not hold yet, one transaction each, then sends the document to the registry: five transactions for
# an instance the chain has not seen, the last of them most of a transaction's gas limit. An enclave makes its key as
# it starts, so each start needs this again, on every chain it signs for.
# Needs curl, jq, node and cast, and contracts' dependencies (forge soldeer install), whose tool prepares the calls.
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
: "${ATTESTER_URL:?}" "${RPC_URL:?}" "${REGISTRY:?}"
fail() {
  echo "$*" >&2
  exit 1
}
tools=$ROOT/contracts/dependencies/nitro-validator-0ea0d12/tools
[ -d "$tools" ] || fail "no $tools: run forge soldeer install in contracts/"
view() { cast call --rpc-url "$RPC_URL" "$@"; }

info=$(curl -fsS --max-time 30 "$ATTESTER_URL/attestation")
key=$(jq -r .address <<<"$info")
if [ "$(view "$REGISTRY" 'isAttester(address)(bool)' "$key")" = true ]; then
  echo "$key is registered at $REGISTRY"
  exit 0
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# null from a development host, whose key no document vouches for
jq -er .attestation <<<"$info" >"$work/document" || fail "$ATTESTER_URL has no attestation document"
validator=$(view "$REGISTRY" 'validator()(address)')
certificates=$(view "$validator" 'certManager()(address)')
# a copy outside this repository, whose package.json has node read every .js in it as an ES module
cp "$tools"/*.js "$work/"
node "$work/hinted_attestation_calls.js" prepare --attestation "@$work/document" >"$work/plan.json"

while read -r tx; do
  [ "$(view "$certificates" 'verified(bytes32)(bytes)' "$(jq -r .certHash <<<"$tx")")" = 0x ] || continue
  echo "sending the $(jq -r .label <<<"$tx")"
  cast send --rpc-url "$RPC_URL" "$@" "$certificates" "$(jq -r .calldata <<<"$tx")" >/dev/null
done < <(jq -c '.cold[] | select(.kind != "validate_attestation")' "$work/plan.json")

document=$(jq -c '.cold[-1].args' "$work/plan.json")
echo "sending the document of $key"
cast send --rpc-url "$RPC_URL" "$@" "$REGISTRY" 'register(bytes,bytes,bytes)' "$(jq -r .attestationTbs <<<"$document")" \
  "$(jq -r .signature <<<"$document")" "$(jq -r .attestationHints <<<"$document")" >/dev/null
[ "$(view "$REGISTRY" 'isAttester(address)(bool)' "$key")" = true ] ||
  fail "the registry took a document, but not for $key: $ATTESTER_URL names a key its enclave does not hold"
echo "registered $key at $REGISTRY"
