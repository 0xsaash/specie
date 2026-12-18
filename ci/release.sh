#!/usr/bin/env bash
# Run the release checks and assemble their verdict for the source commit.
#
#   ci/release.sh <tag> <checkout>... [--node-evidence <file>]
#
# Runs every required mutation matrix sharded over the checkouts (ci/mutants_shards.sh), then
# `release_record.py assemble` (full-tier gate, prover suite, release acceptance, matrices).
# Without --node-evidence it reuses the receipt captured by the full node CTest, attaches it and
# validates the record. The verdict is release-evidence/<tag>/RELEASE-RECORD.md, COMPLETE only
# with executed node evidence. The tree must be clean and the tag new.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
[ $# -ge 2 ] || { echo "usage: $0 <tag> <checkout>... [--node-evidence <file>]"; exit 2; }
TAG=$1; shift; CHECKOUTS=(); HAS_NODE=0; NODE_PATH=""
[[ "$TAG" =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || { echo "invalid release tag: $TAG" >&2; exit 2; }
while [ $# -gt 0 ]; do case "$1" in
  --node-evidence) [ $# -ge 2 ] || { echo "--node-evidence needs a file" >&2; exit 2; }
                   HAS_NODE=1; NODE_PATH=$2; shift 2 ;;
  *) CHECKOUTS+=("$1"); shift ;;
esac; done
[ ${#CHECKOUTS[@]} -ge 2 ] || { echo "need >= 2 shard checkouts"; exit 2; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "record tree is DIRTY — the record binds HEAD; commit or stash first"; exit 1; }
OUT_DIR="$ROOT/release-evidence/$TAG"
[ ! -e "$OUT_DIR" ] || { echo "release record already exists at $OUT_DIR — use a new tag" >&2; exit 1; }
RC=$(git rev-parse HEAD); T0=$(date +%s)
bash ci/gate_selftests.sh --before-record
echo "==== RELEASE $TAG @ ${RC:0:10} — [1/3] mutation matrices over ${#CHECKOUTS[@]} checkouts $(date) ===="
bash ci/mutants_shards.sh "$RC" "${CHECKOUTS[@]}"
echo "==== [2/3] release record assemble $(date) ($(( ($(date +%s) - T0) / 60 )) min so far) ===="
set +e
if [ "$HAS_NODE" -eq 1 ]; then
  python3 ci/release_record.py assemble --tag "$TAG" --node-evidence "$NODE_PATH"; rc=$?
else
  python3 ci/release_record.py assemble --tag "$TAG"; rc=$?
fi
set -e
if [ "$HAS_NODE" -eq 0 ]; then
  if ! python3 - "$OUT_DIR/RELEASE-RECORD.json" <<'PY_RECORD'
import json, sys
r = json.load(open(sys.argv[1]))
if r.get("failed") or r.get("missing") != ["node_evidence"]:
    print("release: cannot attach node evidence; other release obligations failed or remain missing")
    sys.exit(1)
PY_RECORD
  then
    exit 1
  fi
  echo "==== [3/3] node evidence (reuse the full-gate receipt) $(date) ===="
  NODE_FILE="$OUT_DIR/node-evidence.json"
  if [ -n "${GATE_SHARD_BASE:-}" ]; then
    cp "$OUT_DIR/gate-shards/node-evidence.json" "$NODE_FILE" || exit 1
  else
    NODE_EVIDENCE_OUT="$NODE_FILE" python3 ci/node_evidence.py --check \
      --receipt-from "$OUT_DIR/receipt-capture/receipt-run.json" || exit 1
  fi
  python3 ci/release_record.py attach --tag "$TAG" --node-evidence "$NODE_FILE" || exit 1
  rc=0
fi
if [ "$rc" -eq 0 ]; then
  python3 ci/release_record.py validate --record "$OUT_DIR/RELEASE-RECORD.json" || rc=$?
fi
echo "==== RELEASE $TAG finished in $(( ($(date +%s) - T0) / 60 )) min — $OUT_DIR/RELEASE-RECORD.md (exit $rc) ===="
exit $rc
