#!/usr/bin/env bash
# Fail-closed validation lane for the completeness theorem instantiated at block 2.
# It splices formal/instances/RefChainComplete.lean with the block lane's sources, has the Lean kernel
# check every expected theorem, and rejects sorry, unexpected axioms and drifted premise lists.
# It also runs mutation controls that must fail at the named theorem, and pins the source manifest.
# It shows the premises are jointly satisfiable at one block, not that they hold for every block.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainBlockPre.lean"
BLOCK="formal/instances/RefChainBlock.lean"
COMPLETE="formal/instances/RefChainComplete.lean"
PARENT="formal/instances/RefChainParent.lean"
POW="formal/instances/RefChainPowStage.lean"
RING="formal/instances/RefChainRingTwin.lean"
STATE="formal/instances/RefChainStateTwin.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
PRIM="formal/instances/RefChainPrim.lean"
FIELDS="formal/instances/RefChainFields.lean"
DEC="formal/instances/RefChainDecode.lean"
COVERED=("$PRE" "$BLOCK" "$COMPLETE" "$PARENT" "$POW" "$RING" "$STATE" "$DATA" "$NAT" "$PRIM" "$FIELDS" "$DEC" \
         ci/lean/check_qprod.py ci/lean/kat_theorems.py \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean formal/kat/BridgeEval.lean \
         ci/lean/validate_refchain_complete.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_complete.sh: the spliced-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_complete.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_complete.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
OUT="${SPECIE_RefChainC_OUT:-/tmp}/refchaincomplete-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED=(Specie.RefChainComplete.completeness_b2
  Specie.RefChainComplete.b_txs Specie.RefChainComplete.b_matured Specie.RefChainComplete.b_releases Specie.RefChainComplete.b_F
  Specie.RefChainComplete.b_hnz Specie.RefChainComplete.b_hu32 Specie.RefChainComplete.b_owner Specie.RefChainComplete.b_hBC
  Specie.RefChainComplete.b_hTC Specie.RefChainComplete.b_sigs Specie.RefChainComplete.b_hSig Specie.RefChainComplete.b_hleaf
  Specie.RefChainComplete.b_hst Specie.RefChainComplete.b_R0 Specie.RefChainComplete.b_hmat2 Specie.RefChainComplete.b_hring
  Specie.RefChainComplete.b_opSpecs Specie.RefChainComplete.b_hfree Specie.RefChainComplete.b_hpay Specie.RefChainComplete.b_hpr
  Specie.RefChainComplete.b_hB Specie.RefChainComplete.b_specs Specie.RefChainComplete.b_hmat0 Specie.RefChainComplete.b_hmatR0)
TIMEOUT="${SPECIE_CONTROL_TIMEOUT:-1500}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_complete.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_complete.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_complete.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }
[ -f "$ROOT/formal/.lake/build/lib/lean/Specie/Block/ClassComplete.olean" ] || {
  echo "validate_refchain_complete.sh: Specie.Block.ClassComplete is not built in this clone" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_complete.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_complete.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_complete.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_complete.sh: the spliced-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      spliced source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_complete.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_complete.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_complete.sh: the spliced sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the spliced sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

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

if ! python3 -I "$(dirname "$0")/judge_control.py" --selftest > "$OUT/judge_selftest.out" 2>&1; then
  bad "the control judge FAILED its own selftest — no control verdict below can be trusted"
  sed -n '1,14p' "$OUT/judge_selftest.out" | tee -a "$LOG"
else
  note "  ok    control judge: $(grep -c '^  ok ' "$OUT/judge_selftest.out") selftest cases as expected"
fi

judge() {
  local name="$1" mut="$2" log="$3" want="$4" claim="$5" st="$6"
  if [ -z "$st" ]; then
    bad "control $name: no exit status was passed to judge — the control cannot be judged"
    return
  fi
  local verdict
  verdict=$(python3 -I "$(dirname "$0")/judge_control.py" "$mut" "$log" "$want" "$st" \
              --cwd "$ROOT/formal")
  case "$verdict" in
    DETECTED:*) note "  ok    control $name: $claim" ;;
    *)          bad "control $name — $verdict" ;;
  esac
}

_qp=$(python3 -I "$(dirname "$0")/check_qprod.py" 2>&1)
if [ $? != 0 ]; then
  bad "Qprod does not match production: $(printf '%s\n' "$_qp" | grep MISMATCH | head -2 | tr '\n' ' ')"
else
  note "  ok    $(printf '%s\n' "$_qp" | tail -1)"
fi

grep -q 'Specie.Block.ClassComplete.modPremises_of_valid' "$COMPLETE" \
  || bad "completeness_b2 no longer applies Specie.Block.ClassComplete.modPremises_of_valid"
grep -q 'Specie.RefChainBlock.validBlock_at_Qprod' "$COMPLETE" \
  || bad "completeness_b2 no longer consumes the block-2 ValidBlock at Qprod"
_sig=$(sed -n '/^noncomputable def completeness_b2/,/:=$/p' "$COMPLETE")
for h in hsv hpreG hhashG hpre1 hhash1 hd hdig hstate hring1 hring2 hcbexec hbexec; do
  case "$_sig" in *"($h :"*) ;; *) bad "completeness_b2 lost its premise $h (the inventory is checked by name)" ;; esac
done
_nh=$(printf '%s\n' "$_sig" | grep -oE '\(h[A-Za-z0-9_]* :' | wc -l | tr -d ' ')
[ "$_nh" = 12 ] || bad "completeness_b2 names $_nh hypotheses, not the 12 this lane claims (11 of validBlock_at_Qprod plus hsv)"
[ "$_nh" = 12 ] && note "  ok    completeness_b2 names exactly 12 hypotheses, all by name (no residual binder of the completeness theorem)"
grep -v '^ *--' "$COMPLETE" | grep -qE '\bsorry\b|\badmit\b' && bad "RefChainComplete.lean contains sorry/admit"

_cthms=$(python3 -I "$(dirname "$0")/kat_theorems.py" "$COMPLETE" 2>/dev/null)
for t in $_cthms; do
  case " ${EXPECTED[*]} " in *" $t "*) continue ;; esac
  bad "theorem $t is neither in EXPECTED nor audit-exempt — its axioms are never checked"
done

strip() { sed '/^import /d' "$1"; }
MAINDOC='/-- `--run` looks for `main` at the ROOT namespace -/'
nomain() { sed -e "\\|^$MAINDOC\$|d" -e '/^def main : IO Unit :=/d' "$1"; }
mkblock() {
  local comp="$1" out="$2"; shift 2
  local before beforedoc after afterdoc
  before=$(grep -c '^def main : IO Unit :=' "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$before" = 2 ] || { echo "mkblock: expected 2 root entry points to strip, found $before" >&2; return 2; }
  beforedoc=$(grep -cFx "$MAINDOC" "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$beforedoc" = 2 ] || { echo "mkblock: expected 2 entry-point docstrings to strip, found $beforedoc" >&2; return 2; }
  { echo 'import Specie.Block.ClassComplete'
    cat "$PRE"
    strip formal/kat/PermEval.lean
    strip formal/kat/DigEval.lean
    strip formal/kat/PowEval.lean
    strip formal/kat/BridgeEval.lean
    cat "$DATA" "$NAT" "$POW" "$PRIM" "$FIELDS" "$DEC"
    nomain "$STATE"
    nomain "$RING"
    cat "$PARENT" "$BLOCK"
    strip "$comp"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
  after=$(grep -c '^def main : IO Unit :=' "$out")
  [ "$after" = 0 ] || { echo "mkblock: $after root entry points survived the splice" >&2; return 2; }
  afterdoc=$(grep -cFx "$MAINDOC" "$out")
  [ "$afterdoc" = 0 ] || { echo "mkblock: $afterdoc dangling entry-point docstrings survived the splice" >&2; return 2; }
}
runblock() { ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 "$1" ) > "$2" 2>&1; return $?; }

mkblock "$COMPLETE" "$OUT/complete.lean" "${EXPECTED[@]}" || bad "the splice refused to build"
runblock "$OUT/complete.lean" "$OUT/complete.out"
rc=$?
cat "$OUT/complete.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the complete run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/complete.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/complete.out" && bad "the complete run reported an error"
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
  done < "$OUT/complete.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/complete.out" || bad "the axiom report never mentions $n"
  done
  [ $fail -eq 0 ] && note "  ok    completeness_b2 and ${#EXPECTED[@]} supporting statements, kernel-checked, allowed axioms only"
fi

ctl() {
  local name="$1" needle="$2" repl="$3" thm="$4" claim="$5"
  python3 -I - "$COMPLETE" "$OUT/${name}_src.lean" "$needle" "$repl" <<'PYC'
import sys
src = open(sys.argv[1]).read()
needle, repl = sys.argv[3], sys.argv[4]
assert src.count(needle) == 1, f"control needle is not unique ({src.count(needle)} matches): {needle!r}"
open(sys.argv[2], 'w').write(src.replace(needle, repl))
PYC
  if [ $? != 0 ]; then bad "control $name was not applied — its needle did not match"; return; fi
  mkblock "$OUT/${name}_src.lean" "$OUT/$name.lean" "$thm" || { bad "control $name: splice refused"; return; }
  runblock "$OUT/$name.lean" "$OUT/$name.out"
  local crc=$?
  if [ "$crc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/$name.out"; then
    bad "control $name COMPILED — $claim would not be checked"
  else
    judge "$name" "$OUT/$name.lean" "$OUT/$name.out" "$thm" "$claim" "$crc"
  fi
}
ctl amount_mut 'have hamt : c0.amount = 50000000' 'have hamt : c0.amount = 50000001' \
    Specie.RefChainComplete.b_hBC "the coinbase amount in BC is the emission rule's value, not a free literal"
ctl free_mut 'refine ⟨0, by norm_num, ?_⟩
  simp [Specie.Machines.WitnessFold.liveBefore, b_opSpecs, emptyState]' 'refine ⟨2 ^ 30, by norm_num, ?_⟩
  simp [Specie.Machines.WitnessFold.liveBefore, b_opSpecs, emptyState]' \
    Specie.RefChainComplete.b_hfree "the free slot lies inside the 2^30 tree"

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the completeness theorem's premise set is jointly satisfiable at block 2: every"
  note "                binder of Specie.Block.ClassComplete.modPremises_of_valid is closed by a named lemma, rfl or decide,"
  note "                leaving exactly the 12 hypotheses of completeness_b2 (the block lane's executed"
  note "                comparisons and preimage facts, plus the SigVerify refutation). Standard axioms only."
  note "                NOT CLAIMED: the transaction-side hypotheses hold VACUOUSLY (coinbase-only block), and"
  note "                BC TC hSig hst R0 are not discharged for an arbitrary valid block."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the spliced sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
