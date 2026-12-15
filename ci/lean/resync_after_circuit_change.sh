#!/usr/bin/env bash
# Resynchronize the Lean gate identities after an AIR (circuit) change, and compare the
# result with a snapshot taken before the change: regeneration alone cannot detect lost lift subjects.
#
#   ci/lean/resync_after_circuit_change.sh --snapshot [dir]    BEFORE touching the AIR
#   <make the circuit change>
#   ci/lean/resync_after_circuit_change.sh --resync   [dir]    AFTER, from a build checkout
#
# The baseline directory defaults to `.resync-baseline`. Changed gate expressions need a separate
# review and re-pin. This script does not build the Lean corpus or run the audit lanes.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
ROOT=$(pwd)
MODE="${1:-}"
BASE="${2:-$ROOT/.resync-baseline}"
EXTRACT_TEST=pq_w24_constraint_extract

note() { printf '  %s\n' "$*"; }
ok()   { printf '  ok    %s\n' "$*"; }
bad()  { printf '  FAIL  %s\n' "$*"; fails=$((fails+1)); }
fails=0

regions() {
  python3 - "$ROOT" <<'PY'
import json, os, sys
m = json.load(open(os.path.join(sys.argv[1], 'ci', 'lean', 'gate_identity_regions.json')))
print(' '.join(sorted({v['ns'].split('.')[-1] for v in m.values()})))
PY
}

case "$MODE" in
  --snapshot)
    mkdir -p "$BASE" || exit 9
    R=$(regions) || exit 9
    [ -n "$R" ] || { echo "  FAIL  the region table yielded no regions — nothing would be snapshotted"; exit 1; }
    # shellcheck disable=SC2086
    python3 ci/lean/check_identity_migration.py --snapshot "$BASE/subjects.json" $R || exit 1
    cp ci/lean/lift_subjects.tsv "$BASE/lift_subjects.tsv" || exit 1
    git -C "$ROOT" rev-parse HEAD > "$BASE/rev" 2>/dev/null || echo "(no git)" > "$BASE/rev"
    echo "  snapshot at $(cat "$BASE/rev") in $BASE — keep it until the re-sync has passed"
    exit 0
    ;;
  --resync)
    [ -f "$BASE/subjects.json" ] || {
      echo "  FAIL  no baseline at $BASE — run --snapshot BEFORE the circuit change. There is nothing to"
      echo "        compare against, and a re-sync that cannot compare is a regeneration with a verdict"
      echo "        attached to it."
      exit 2; }
    ;;
  *) sed -n '2,30p' "$0"; exit 2 ;;
esac

echo "=== 1. re-extract: the aliases re-bind to wherever their gates landed ==="
( cd prover/validity && PATH="$HOME/.cargo/bin:$PATH" EXTRACT_WRITE=1 nice -n 10 cargo test --release --test "$EXTRACT_TEST" ) \
  && ok "extractor rebound every alias (a gate whose EXPRESSION changed would have failed here)" \
  || bad "the extractor failed — most likely a pinned gate's expression changed, so its alias no longer resolves. That gate is a DIFFERENT constraint now; decide deliberately before re-pinning it."

echo "=== 2. regenerate what is generated FROM the circuit ==="
ALL=$(python3 - "$ROOT" <<'PY'
import os, sys
sys.path.insert(0, os.path.join(sys.argv[1], 'ci', 'lean'))
import lift_regions
print(' '.join(sorted(lift_regions.REGIONS)))
PY
)
[ -n "$ALL" ] || bad "the lift registry yielded no regions — nothing would be regenerated"
# shellcheck disable=SC2086
( cd formal && nice -n 10 python3 ../ci/lean/lift_regions.py $ALL ) \
  && ok "field lifts regenerated ($(echo $ALL | wc -w) regions)" || bad "lift regeneration failed"
if python3 ci/lean/gen_bool_cols.py --check >/dev/null 2>&1; then
  ok "the boolean column table already matches the AIR's booleanity gates"
else
  python3 ci/lean/gen_bool_cols.py && ok "boolean column table regenerated — NOTE: it is upstream of the generated chain, so the build that follows is a full permutation rebuild (~2 h), not an incremental one" \
    || bad "the boolean column table is stale and could not be regenerated"
fi

# Regeneration and compilation can both succeed while a lift proves strictly fewer subjects,
# so the verdict comes from comparing against the baseline, not from the steps above.
echo "=== 3. COMPARE. Everything above can succeed while proving less than before. ==="
python3 ci/lean/check_lift_subjects.py --ledger "$BASE/lift_subjects.tsv" \
  && ok "every lift proves the subject set it proved BEFORE the change" \
  || bad "a lift NARROWED across the circuit change — it regenerates and compiles while proving strictly less"
python3 ci/lean/check_identity_migration.py --verify "$BASE/subjects.json" \
  || bad "a consumer no longer names the same gate expressions it named before"
python3 ci/lean/check_identity_defs.py >/dev/null \
  && ok "every alias is defined with the expression its golden pins" \
  || bad "an alias is missing or carries a different expression than its golden"
python3 ci/lean/check_no_positional_refs.py >/dev/null \
  && ok "no consumer names a positional gate of a pinned region" \
  || bad "a consumer names a positional gate — a renumber will re-aim it silently"
python3 ci/lean/check_region_consumers.py >/dev/null \
  && ok "the handwritten positional surface is unchanged" \
  || bad "the handwritten positional surface changed"
python3 ci/lean/check_lifts_fresh.py >/dev/null \
  && ok "every generated lift is current" \
  || bad "a generated lift is stale"

echo
if [ $fails -eq 0 ]; then
  echo "==== RE-SYNC GREEN: the corpus follows the new circuit and proves the same subjects. Build it"
  echo "     (cd formal && lake build) and run the audit lanes; this script deliberately does neither. ===="
  exit 0
fi
echo "==== RE-SYNC FAILED: $fails check(s). The regenerations above may all have 'succeeded'; that is"
echo "     exactly the case this script exists to report on. ===="
exit 1
