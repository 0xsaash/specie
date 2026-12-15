#!/usr/bin/env bash
# Validation lane for the reference-chain proof-of-work stage.
# Checks the fixture's PoW preimages and Blake3 identifiers in the Lean kernel, and audits
# the theorems' axioms against the allowed set (propext, Classical.choice, Quot.sound).
# The three `powDigestBytes` comparisons stay explicit hypotheses, discharged by executed
# evaluator checks. The large Blake3 recursion needs `--tstack=262144`.
# Usage: validate_refchain_pow.sh [--print-manifest]  (prints the covered-source sha256).
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainNativePre.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
POW="formal/instances/RefChainPowStage.lean"
TWINPRE="formal/instances/RefChainTwinPre.lean"
TWIN="formal/instances/RefChainPowTwin.lean"
COVERED=("$PRE" "$DATA" "$NAT" "$POW" "$TWINPRE" "$TWIN" \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean \
         ci/lean/kat_theorems.py ci/lean/validate_refchain_pow.sh ci/lean/source_manifest.sh \
         ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_pow.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_pow.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_pow.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_RefChainP_OUT:-/tmp}"
OUT="$OUT_PARENT/refchainpow-$RUN_ID"
LOG="$OUT/lane.log"
TSTACK=262144
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainPowStage.lean)
TWIN_EXPECTED_FILES=(formal/instances/RefChainPowTwin.lean)
TWIN_EXPECTED=()
for _f in "${TWIN_EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the twin's axiom audit would be vacuous" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && TWIN_EXPECTED+=("$_n"); done <<< "$_t"
done
EXPECTED=()
for _f in "${EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && EXPECTED+=("$_n"); done <<< "$_t"
done

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_pow.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_pow.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_pow.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_pow.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_pow.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_pow.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_pow.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_pow.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_pow.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi


if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_pow.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

have=$($_H "$DATA" | cut -d' ' -f1)
want="${SPECIE_REFCHAIN_DATA_SHA:-}"
if [ -z "$want" ] && git -C "$ROOT" rev-parse --git-dir >/dev/null 2>&1; then
  want=$(git -C "$ROOT" show "HEAD:$DATA" 2>/dev/null | $_H | cut -d' ' -f1)
fi
if [ -z "$want" ]; then
  bad "cannot establish the expected digest for $DATA: not a git checkout and SPECIE_REFCHAIN_DATA_SHA unset"
elif [ "$have" != "$want" ]; then
  bad "$DATA is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
else
  note "  ok    fixture digest matches the committed exporter output (${have:0:16})"
fi

mk() { cat "$PRE" "$1" "$NAT" "$POW" > "$2"; }
runlean() { ( cd "$ROOT/formal" && lake env lean "--tstack=$TSTACK" "$1" ) > "$2" 2>&1; return $?; }

mk "$DATA" "$OUT/pow.lean"
runlean "$OUT/pow.lean" "$OUT/pow.out"
rc=$?
note "  check exit=$rc"
[ "$rc" = 0 ] || { bad "the kernel check did not compile"; sed -n '1,20p' "$OUT/pow.out" | tee -a "$LOG"; }

{ cat "$PRE" "$DATA" "$NAT" "$POW"
  for n in "${EXPECTED[@]}"; do echo "#print axioms $n"; done
} > "$OUT/axioms.lean"
runlean "$OUT/axioms.lean" "$OUT/axioms.out"
arc=$?
[ "$arc" = 0 ] || bad "the axiom report process exited $arc"
if [ ! -s "$OUT/axioms.out" ]; then
  bad "the axiom report is empty"
else
  cat "$OUT/axioms.out" >> "$LOG"
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
        IFS=',' read -r -a axs <<< "$got"
        for ax in "${axs[@]}"; do
          ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
          [ -z "$ax" ] && continue
          case " $ALLOWED_SET " in *" $ax "*) ;; *) bad "axiom outside the allowed three ($ax): $line" ;; esac
        done ;;
      *sorryAx*) bad "sorryAx in the axiom report: $line" ;;
    esac
  done < "$OUT/axioms.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/axioms.out" || bad "the axiom report never mentions $n"
  done
fi

mutate() {
  python3 - "$DATA" "$1" "$2" "$3" "$4" "$5" <<'PYX'
import re, sys
data, name, idx, val, want, out = open(sys.argv[1]).read(), sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), sys.argv[6]
m = re.search(r'(def ' + name + r' : List Nat := \[)([^\]]*)\]', data)
assert m, f"{name} not found in the fixture"
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == want, f"{name} must be {want} entries, got {len(vals)}"
assert vals[idx] != val, f"{name}[{idx}] is already {val} — this control would mutate nothing"
vals[idx] = val
open(out, 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
}

control() {
  local name="$1" file="$2" claim="$3"
  runlean "$file" "$OUT/$name.out"
  local mrc=$?
  if [ "$mrc" = 0 ]; then
    bad "control $name COMPILED — $claim"
  elif ! grep -qiE 'decide|rewrite|unsolved|type mismatch|rfl' "$OUT/$name.out"; then
    bad "control $name failed for the WRONG reason (no proof failure in its log)"
    sed -n '1,15p' "$OUT/$name.out" >> "$LOG"
  else
    note "  ok    control $name: $claim"
  fi
}

if mutate b1Pre 8 255 348 "$OUT/mut_pre_data.lean"; then
  mk "$OUT/mut_pre_data.lean" "$OUT/mut_pre.lean"
  control mut_pre "$OUT/mut_pre.lean" "a byte in the preimage's header prefix breaks construction and Blake3"
else
  bad "control mut_pre could not be applied to b1Pre"
fi

if mutate b1Dig 0 255 48 "$OUT/mut_dig_data.lean"; then
  mk "$OUT/mut_dig_data.lean" "$OUT/mut_dig.lean"
  control mut_dig "$OUT/mut_dig.lean" "a byte of the precommit breaks the preimage construction"
else
  bad "control mut_dig could not be applied to b1Dig"
fi

if mutate b1Id 0 255 32 "$OUT/mut_id_data.lean"; then
  mk "$OUT/mut_id_data.lean" "$OUT/mut_id.lean"
  control mut_id "$OUT/mut_id.lean" "a byte of the identifier breaks the Blake3 equality"
else
  bad "control mut_id could not be applied to b1Id"
fi

mktwin() {
  { cat "$TWINPRE"
    sed '/^import /d' formal/kat/PermEval.lean
    sed '/^import /d' formal/kat/DigEval.lean
    sed '/^import /d' formal/kat/PowEval.lean
    cat "$1" "$NAT" "$POW" "$TWIN"
    for n in "${TWIN_EXPECTED[@]}"; do echo "#print axioms $n"; done
  } > "$2"
}
runtwin() { ( cd "$ROOT/formal" && lake env lean --tstack=1048576 --run "$1" ) > "$2" 2>&1; return $?; }

mktwin "$DATA" "$OUT/twin.lean"
runtwin "$OUT/twin.lean" "$OUT/twin.out"
trc=$?
cat "$OUT/twin.out" >> "$LOG"
if [ "$trc" != 0 ]; then
  bad "the fold-value comparison did not run (exit $trc)"
  sed -n '1,20p' "$OUT/twin.out" | tee -a "$LOG"
else
  grep -q '^TWIN: GREEN' "$OUT/twin.out" || bad "the fold-value comparison did not report TWIN: GREEN"
  grep -q 'FAIL' "$OUT/twin.out" && bad "the fold-value comparison reported a FAIL"
  twax=0
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
        IFS=',' read -r -a axs <<< "$got"
        for ax in "${axs[@]}"; do
          ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
          [ -z "$ax" ] && continue
          case " $ALLOWED_SET " in *" $ax "*) ;; *) bad "twin axiom outside the allowed three ($ax): $line" ;; esac
        done
        twax=$((twax + 1)) ;;
      *sorryAx*) bad "sorryAx in the twin's axiom report: $line" ;;
    esac
  done < "$OUT/twin.out"
  for n in licensed b1_powValid_of_executed_fold b2_powValid_of_executed_fold; do
    grep -q "'Specie.RefChainPowTwin.$n'" "$OUT/twin.out" \
      || bad "the twin's axiom report never mentions $n"
  done
  nf=$(grep -c '^  ok    fold ' "$OUT/twin.out")
  nd=$(grep -c '^  ok    discrimination ' "$OUT/twin.out")
  [ "$nf" = 3 ] || bad "expected 3 fold comparisons, saw $nf"
  [ "$nd" = 9 ] || bad "expected 9 discrimination controls, saw $nd"
  [ "$nf" = 3 ] && [ "$nd" = 9 ] &&     note "  EXEC  fold values vs the exported precommits: 3 headers, 9 discrimination controls — EXECUTED"
  note "        (Lean's evaluator, licensed by the PROVED powDigestBytesA_eq_model; NOT kernel-checked)"
fi

sed 's|(digA r) want|(digBadSeed r) want|' "$TWIN" > "$OUT/twin_mut_src.lean"
if ! grep -q '(digBadSeed r) want' "$OUT/twin_mut_src.lean"; then
  bad "control twin_cmp was not applied — the comparison line in $TWIN did not match"
else
  { cat "$TWINPRE"
    sed '/^import /d' formal/kat/PermEval.lean
    sed '/^import /d' formal/kat/DigEval.lean
    sed '/^import /d' formal/kat/PowEval.lean
    cat "$DATA" "$NAT" "$POW" "$OUT/twin_mut_src.lean"
  } > "$OUT/twin_cmp.lean"
  runtwin "$OUT/twin_cmp.lean" "$OUT/twin_cmp.out"
  if grep -q '^  FAIL  fold ' "$OUT/twin_cmp.out"; then
    note "  ok    control twin_cmp: comparing the wrong-seed fold makes the comparison FAIL"
  else
    bad "control twin_cmp: comparing the wrong-seed fold did NOT make the comparison fail"
    sed -n '1,15p' "$OUT/twin_cmp.out" >> "$LOG"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — for all three fixture headers the precommit is available, the exported preimage"
  note "                IS powPreimage's construction over the exported precommit, and Blake3 of it IS"
  note "                that block's exported identifier — all kernel-checked. The ONLY residual for"
  note "                Specie.Protocol.ValidBlock.pow is powDigestBytes d = the exported 48 bytes, per block, carried as"
  note "                an explicit hypothesis. That check is SETTLED for all three headers by the"
  note "                array twin above — but as EXECUTED evidence licensed by a proved equivalence,"
  note "                NOT as a kernel-checked equality. PoW here is REDUCED to the fold-value check,"
  note "                not discharged."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
