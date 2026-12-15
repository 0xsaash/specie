#!/usr/bin/env bash
# Recheck `SatAllModP t allGates`, `CanonW`, public-input identifications,
# and the field lift for a production-generated work24 trace row. The generated
# instance lies outside the Lean library build, so this lane checks it directly.
# Run from a Linux checkout with formal/ already built.
# Usage: validate_work24_trace.sh [--print-manifest] [DATA.lean]; the flag prints the sha256
# stamp of the covered sources and exits, and DATA defaults to the admitted trace data.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

if [ "${1:-}" = "--print-manifest" ]; then PRINT_MANIFEST=1; shift; else PRINT_MANIFEST=0; fi
DATA="${1:-formal/instances/Work24TraceDataAdmitted.lean}"
COVERED=("$DATA" ci/lean/gen_work24_chunks.py \
         ci/lean/validate_work24_trace.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "$PRINT_MANIFEST" = 1 ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_work24_trace.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_work24_trace.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_work24_trace.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_W24_OUT:-/tmp}"
OUT="$OUT_PARENT/w24lane-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED=(W24Assemble.allGates_sat W24Assemble.range_sat W24Canon.canonW W24Model.workSatZ
          W24Model.components W24Model.workFieldTraceOf W24Model.work_matches_target
          W24Model.four_premises_over_one_cfg W24Model.workFieldTraceOf_joint
          W24Model.joint_instance W24Model.aggregate_model_joint_instance)

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_work24_trace.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_work24_trace.sh: lake not on PATH" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || { echo "validate_work24_trace.sh: cannot create $OUT_PARENT" >&2; exit 2; }
mkdir "$OUT" || {
  echo "validate_work24_trace.sh: $OUT already exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "DATA=$DATA  digest=$(sha256sum "$DATA" | cut -c1-16)"
note "OUT=$OUT"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_work24_trace.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/Specie corpus stamp: ${SRC:0:16}"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_work24_trace.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_work24_trace.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_work24_trace.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_work24_trace.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_work24_trace.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi


python3 ci/lean/gen_work24_chunks.py --data "$DATA" --out "$OUT" --size 200 \
    --fincases 79:279 >> "$LOG" 2>&1 || { bad "generation failed"; note "VERDICT: RED"; exit 1; }

have_digest=$(sha256sum "$DATA" | cut -d' ' -f1)
want_digest="${SPECIE_W24_DATA_SHA:-}"
if [ -z "$want_digest" ] && git -C "$ROOT" rev-parse --git-dir >/dev/null 2>&1; then
  want_digest=$(git -C "$ROOT" show "HEAD:$DATA" 2>/dev/null | sha256sum | cut -d' ' -f1)
fi
if [ -z "$want_digest" ]; then
  bad "cannot establish the expected digest for $DATA: not a git checkout and SPECIE_W24_DATA_SHA unset"
elif [ "$have_digest" != "$want_digest" ]; then
  bad "$DATA is not the committed exporter output (have ${have_digest:0:16}, want ${want_digest:0:16})"
else
  note "  ok    fixture digest matches the committed exporter output"
fi

( cd "$ROOT/formal" && lake env bash -s "$OUT" "$LOG" ) <<'INNER' >> "$LOG" 2>&1
set -uo pipefail
OUT="$1"; LOG="$2"
export LEAN_PATH="$LEAN_PATH:$OUT"
run() {
  local m="$1" rc
  /usr/bin/time -f "$m wall=%e s maxrss=%M KB" -o "$OUT/$m.time" \
    lean --tstack=262144 --root="$OUT" -o "$OUT/$m.olean" "$OUT/$m.lean" > "$OUT/$m.out" 2>&1
  rc=$?
  echo "$(cat "$OUT/$m.time") exit=$rc" >> "$OUT/stages.tsv"
  return $rc
}
run W24Row || exit 3
for f in "$OUT"/W24Chunk*.lean; do run "$(basename "$f" .lean)"; done
run W24Assemble
run W24Canon
run W24Model
run W24Control
run W24FinCases
# the mutation control is EXPECTED to fail; its exit and log are judged outside this shell
run W24Mutant
echo "MUTANT_EXIT=$?" >> "$OUT/stages.tsv"
lean --tstack=262144 --root="$OUT" "$OUT/W24Axioms.lean" > "$OUT/axioms.out" 2>&1
echo "AXIOMS_EXIT=$?" >> "$OUT/stages.tsv"
INNER
inner_rc=$?

[ "$inner_rc" = 0 ] || bad "the compile shell exited $inner_rc"

[ -f "$OUT/stages.tsv" ] || { bad "no stage record — the compile shell did not run"; note "VERDICT: RED"; exit 1; }
cat "$OUT/stages.tsv" >> "$LOG"

for marker in MUTANT_EXIT AXIOMS_EXIT; do
  n=$(grep -c "^$marker=" "$OUT/stages.tsv")
  if [ "$n" != 1 ]; then
    bad "$marker appears $n times in the stage record (expected exactly 1)"
    continue
  fi
  v=$(sed -n "s/^$marker=//p" "$OUT/stages.tsv")
  case "$marker" in
    AXIOMS_EXIT) [ "$v" = 0 ] || bad "the axiom report process exited $v" ;;
    MUTANT_EXIT) [ "$v" != 0 ] || bad "the mutation control's shell reported success ($v)" ;;
  esac
done

CHUNKS=()
for f in "$OUT"/W24Chunk*.lean; do CHUNKS+=("$(basename "$f" .lean)"); done
[ "${#CHUNKS[@]}" -gt 0 ] || bad "no chunk modules were generated"
for m in W24Row W24Assemble W24Canon W24Model W24Control W24FinCases "${CHUNKS[@]}"; do
  rows=$(grep -c "^$m wall=" "$OUT/stages.tsv")
  line=$(grep -m1 "^$m wall=" "$OUT/stages.tsv")
  if [ "$rows" = 0 ]; then
    bad "$m never ran"
  elif [ "$rows" != 1 ]; then
    bad "$m has $rows stage rows — no row can be attributed to this run"
  elif [ "${line##*exit=}" != 0 ]; then
    bad "$m exited ${line##*exit=}"; sed -n '1,20p' "$OUT/$m.out" >> "$LOG"
  fi
done

mutrows=$(grep -c '^W24Mutant wall=' "$OUT/stages.tsv")
mutline=$(grep -m1 '^W24Mutant wall=' "$OUT/stages.tsv")
if [ "$mutrows" -gt 1 ]; then
  bad "the mutation control has $mutrows stage rows — no row can be attributed to this run"
elif [ -z "$mutline" ]; then
  bad "the mutation control never ran"
elif [ "${mutline##*exit=}" = 0 ]; then
  bad "the mutation control COMPILED — the chunk shape cannot detect a perturbed cell"
elif ! grep -qi 'decide' "$OUT/W24Mutant.out" || ! grep -qi 'false' "$OUT/W24Mutant.out"; then
  bad "the mutation control failed for the WRONG reason (no decide/false in its log)"
  sed -n '1,20p' "$OUT/W24Mutant.out" >> "$LOG"
else
  note "  ok    mutation control rejected the perturbed row through the chunk shape"
fi

if [ ! -s "$OUT/axioms.out" ]; then
  bad "the axiom report is empty"
else
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        got="${line#*depends on axioms: }"
        got="${got#[}"; got="${got%]}"
        IFS=',' read -r -a axs <<< "$got"
        for ax in "${axs[@]}"; do
          ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
          [ -z "$ax" ] && continue
          case " $ALLOWED_SET " in
            *" $ax "*) ;;
            *) bad "axiom outside the allowed three ($ax): $line" ;;
          esac
        done
        ;;
      *sorryAx*) bad "sorryAx in the axiom report: $line" ;;
    esac
  done < "$OUT/axioms.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n' depends on axioms:" "$OUT/axioms.out" \
      || bad "the axiom report never mentions $n — the theorem may no longer exist"
  done
  note "  ok    axiom report: $(grep -c 'depends on axioms:' "$OUT/axioms.out") constants, no axiom outside the allowed three"
fi

grep -q 'indexed_route_rejects_invalid' "$OUT/W24Control.lean" \
  || bad "the per-gate negative control is missing from the generated control module"

note "----"
if [ $fail -eq 0 ]; then
  ngates=$(sed -n 's/.*allGates.length = \([0-9]*\).*/\1/p' "$LOG" | head -1)
  note "VERDICT: GREEN — all ${ngates:-?} gates, CanonW, non-emptiness, both PI identifications,"
  note "                the field lift, and WorkFieldTraceOf over the pinned model with its witness"
  note "evidence retained at $OUT (log: $LOG)"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT (log: $LOG)"
exit 1
