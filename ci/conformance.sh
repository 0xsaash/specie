#!/usr/bin/env bash
# Conformance gate for the exported consensus vectors in conformance/.
#
# Step 1 regenerates the export with gen_conformance and fails if it differs from the committed one.
# Step 2 runs the consumer tests that check the export against the engine (header KATs, constants,
# root-trip). Step 3 checks sentinel strings in the spec and the export, and that no KAT file
# contains a placeholder marker.
# The checks cover selected rules only, not full specification conformance.
#
# Local:  ci/conformance.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
red(){ printf '\033[31m%s\033[0m\n' "$*"; }
grn(){ printf '\033[32m%s\033[0m\n' "$*"; }
fail(){ red "CONFORMANCE FAILED: $*"; exit 1; }

echo "== [1/3] regenerate the export, check for drift (implementation -> export) =="
[ -z "$(git status --porcelain -- conformance/)" ] || fail "conformance/ has local changes; check a clean export"
GEN_TMP="$(mktemp -d "${TMPDIR:-/tmp}/specie-conformance.XXXXXX")"
trap 'rm -rf "$GEN_TMP"' EXIT
cp -a conformance/. "$GEN_TMP/"
( cd prover/validity && cargo run --release --bin gen_conformance -- "$GEN_TMP" ) >/dev/null
if ! diff -qr conformance "$GEN_TMP" >/dev/null; then
  diff -qr conformance "$GEN_TMP" || true
  fail "conformance export is stale — run '(cd prover/validity && cargo run --release --bin gen_conformance)' and commit"
fi
grn "  export matches the reference implementation"

echo "== [2/3] consume the export (export -> implementation) =="
( cd prover/validity && cargo test --release --test conformance ) \
  || fail "conformance tests failed (header KATs / constants / root-trip)"
grn "  header KATs + constants + root-trip verified against the engine"

echo "== [3/3] spec table <-> export sentinels (no silent drift) =="
spec="docs/spec/specie-data-structures-spec.tex"
cc="conformance/consensus_constants.json"
need_spec(){ grep -q -- "$1" "$spec" || fail "spec missing sentinel: $2"; }
need_cc(){   grep -q -- "$1" "$cc"   || fail "export missing: $2"; }
need_spec 'Merkle Tree Hash (MTH)' 'payloadRoot MTH'
grep -q 'e3b0c44298fc1c14' conformance/payload_kats.json || fail "payload_kats.json missing the empty-MTH root"
need_spec 'Difficulty adjustment' 'ASERT rule'
grep -q '0x1e010000' conformance/difficulty_kats.json || fail "difficulty_kats.json missing the MAX_TARGET boundary vector"
need_spec 'BadSignature' 'signatures verified on the hot path (BadSignature reason)'
grep -q '"scheme": "WOTS-onetime-over-Poseidon2-w24"' conformance/xmss_signature_kats.json \
  || fail "xmss_signature_kats.json WOTS leaf scheme must be WOTS-onetime-over-Poseidon2-w24"
grep -q '"sig_bytes": 6404' conformance/xmss_signature_kats.json \
  || fail "xmss_signature_kats.json WOTS leaf sig_bytes must be 6404 (width-24 one-time WOTS wire)"
# tx_kats is left out: its signature bytes are length-prefixed serialization samples.
for f in payload_kats difficulty_kats coinbase_kats state_kats xmss_signature_kats; do
  grep -qiE 'poc|placeholder|dummy|TODO|FIXME' "conformance/$f.json" && fail "$f.json contains a placeholder marker"
done
grn "  spec table and export agree on the sentinel values"

echo
grn "CONFORMANCE GREEN — export regeneration, consumer tests and selected spec sentinels passed."
echo "Scope: not full specification conformance; pending rule migrations remain release prerequisites."
