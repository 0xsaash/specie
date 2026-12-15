#!/usr/bin/env bash
# Checks that the committed block-to-op-stream differential corpus is fresh.
# It deletes formal/kat/op_stream_kats.json, regenerates it with the prover's production parse and
# select path (the export_op_stream_differential_corpus test in specie-fold), and compares hashes.
# A stale copy fails, so the node-side op_stream_differential test never reads outdated bytes.
# Generation uses fixed RNG seeds, so a clean regeneration is byte-reproducible. The file is
# restored from git afterwards, so uncommitted changes to it must be committed or reverted first.
# A run that executes zero tests, or writes no file, is rejected rather than reported fresh.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"; cd "$ROOT"
KAT=formal/kat/op_stream_kats.json

if ! git diff --quiet -- "$KAT" 2>/dev/null; then
  echo "check_op_stream_corpus_fresh: $KAT already has uncommitted changes — commit or revert first"; exit 2
fi

before="$(git hash-object "$KAT" 2>/dev/null)"
rm -f "$KAT"
echo "check_op_stream_corpus_fresh: regenerating the corpus from the production parse path (release build; slow)..."
out="$(cd "$ROOT/prover/fold" && cargo test --release -p specie-fold export_op_stream_differential_corpus 2>&1)"; rc_gen=$?
if [ "$rc_gen" -ne 0 ]; then
  echo "check_op_stream_corpus_fresh: the generator test FAILED to run"; tail -5 <<<"$out"; git checkout -- "$KAT" 2>/dev/null; exit 2
fi
if ! grep -qE "test result: ok\. 1 passed" <<<"$out"; then
  echo "check_op_stream_corpus_fresh: the generator test did NOT run (matched 0 tests?) — refusing a vacuous pass"
  grep -E "test result|0 passed|filtered out" <<<"$out" | tail -3
  git checkout -- "$KAT" 2>/dev/null; exit 2
fi
if [ ! -f "$KAT" ]; then
  echo "check_op_stream_corpus_fresh: the generator did not write $KAT — it cannot have run"; git checkout -- "$KAT" 2>/dev/null; exit 2
fi
after="$(git hash-object "$KAT" 2>/dev/null)"

if [ "$before" = "$after" ]; then
  echo "==== op-stream corpus is FRESH — committed formal/kat/op_stream_kats.json == the production regeneration ===="
  rc=0
else
  echo "==== STALE op-stream corpus — the generator produces different bytes than the committed copy ===="
  echo "  Re-run the generator and commit formal/kat/op_stream_kats.json:"
  echo "    (cd prover/fold && cargo test --release -p specie-fold export_op_stream_differential_corpus)"
  git --no-pager diff --stat -- "$KAT"
  rc=1
fi
git checkout -- "$KAT" 2>/dev/null
exit $rc
