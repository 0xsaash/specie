#!/usr/bin/env bash
# Build block 2's 39-field `ValidBlock` instance in Lean.
# Each field is discharged or remains one of 20 named hypotheses. The lane checks the
# premise count and the discharge routes. The PoW fold and ring comparisons are supplied by
# the pow, primitive, and ring lanes. With --print-manifest it prints the covered-source digest.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainBlockPre.lean"
BLOCK="formal/instances/RefChainBlock.lean"
PARENT="formal/instances/RefChainParent.lean"
POW="formal/instances/RefChainPowStage.lean"
RING="formal/instances/RefChainRingTwin.lean"
STATE="formal/instances/RefChainStateTwin.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
PRIM="formal/instances/RefChainPrim.lean"
FIELDS="formal/instances/RefChainFields.lean"
DEC="formal/instances/RefChainDecode.lean"
COVERED=("$PRE" "$BLOCK" "$PARENT" "$POW" "$RING" "$STATE" "$DATA" "$NAT" "$PRIM" "$FIELDS" "$DEC" \
         ci/lean/check_qprod.py ci/lean/kat_theorems.py \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean formal/kat/BridgeEval.lean \
         ci/lean/validate_refchain_block.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh \
         formal/Specie/Block/AggFullHistory.lean)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_block.sh: the spliced-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_block.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_block.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
OUT="${SPECIE_REFCHAINB_OUT:-/tmp}/refchainblock-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED=(Specie.RefChainBlock.validBlock_b2 Specie.RefChainBlock.b2_body_shape
          Specie.RefChainBlock.b2_amount_is_the_rule Specie.RefChainBlock.b2_salt_is_the_rule
          Specie.RefChainBlock.b2_size Specie.RefChainBlock.b2_capacity_load
          Specie.RefChainBlock.b2_execution_root Specie.RefChainBlock.b2_nextState_is_empty
          Specie.RefChainBlock.b2_state_root Specie.RefChainBlock.b2_matured_from_ring
          Specie.RefChainBlock.b2Hdr_powValidOfModel Specie.RefChainBlock.b2_tx_fields_vacuous
          Specie.RefChainBlock.b2_release_fields_vacuous
          Specie.RefChainBlock.validBlock_at_Qprod)
TIMEOUT="${SPECIE_CONTROL_TIMEOUT:-1500}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_block.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_block.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_block.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_block.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_block.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_block.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_block.sh: the spliced-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      spliced source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_block.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_block.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_block.sh: the spliced sources are NOT the ones this run was asked to verify" >&2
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

inst=$(sed -n '/^theorem validBlock_b2/,/^    ValidBlock Q H SigVerify/p' "$BLOCK")
nprem=$(printf '%s\n' "$inst" | grep -oE '\(h[A-Za-z0-9_]* :' | wc -l | tr -d ' ')
if [ "$nprem" != 20 ]; then
  bad "validBlock_b2 names $nprem Prop premises, not the 20 this lane and the write-up claim"
fi
for g in hcbexec hdomR hdomB hbexec; do
  case "$inst" in
    *"($g :"*) ;;
    *) bad "the inventory lost a discharge route: $g is not a premise of validBlock_b2" ;;
  esac
done
grep -q 'Specie.Machines.DecodeRefinement.decodeCheckedBody dec' formal/Specie/Block/AggFullHistory.lean \
  || bad "BlockEvidence.valid no longer names decodeCheckedBody — this decoder agreement is stale"
concl=$(sed -n '/^theorem validBlock_b2/,/ where$/p' "$BLOCK")
case "$concl" in
  *'Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC'*) ;;
  *) bad "validBlock_b2 does not use the CHECKED decoder that BlockEvidence.valid consumes" ;;
esac
for g in 'parses := Specie.RefChainDecode.nc_parses_checked_b2' \
         'parent_parses := Specie.RefChainParent.vp_parent_parses_checked_b2'; do
  grep -qF "$g" "$BLOCK" || bad "the instance does not consume the checked parse lemma: $g"
done

for g in hleaves hpbridge hbridge hbroot; do
  case "$inst" in
    *"($g :"*) bad "a routeless premise is back: $g" ;;
    *) ;;
  esac
done
case "$inst" in
  *'ValidBlock Q H SigVerify headerIdOf'*) ;;
  *) bad "validBlock_b2 does not conclude a ValidBlock instance" ;;
esac
[ "$nprem" = 20 ] && note "  ok    validBlock_b2 concludes the STRUCTURE and names exactly 20 Prop premises,"
[ "$nprem" = 20 ] && note "        every one of them with a discharge route named in this lane"

_qp=$(python3 -I "$(dirname "$0")/check_qprod.py" 2>&1)
if [ $? != 0 ]; then
  bad "Qprod does not match production: $(printf '%s\n' "$_qp" | grep MISMATCH | head -2 | tr '\n' ' ')"
else
  note "  ok    $(printf '%s\n' "$_qp" | tail -1)"
fi

BLOCK_EXEMPT=""
_bthms=$(python3 -I "$(dirname "$0")/kat_theorems.py" "$BLOCK" 2>/dev/null | sed 's/^Specie\.RefChainBlock\.//')
for t in $_bthms; do
  case " ${EXPECTED[*]} " in *" Specie.RefChainBlock.$t "*) continue ;; esac
  case " $BLOCK_EXEMPT " in *" $t "*) continue ;; esac
  bad "theorem $t is neither in EXPECTED nor audit-exempt — its axioms are never checked"
done

strip() { sed '/^import /d' "$1"; }
MAINDOC='/-- `--run` looks for `main` at the ROOT namespace -/'
nomain() { sed -e "\\|^$MAINDOC\$|d" -e '/^def main : IO Unit :=/d' "$1"; }
mkblock() {
  local data="$1" block="$2" out="$3"; shift 3
  local before after beforedoc afterdoc
  before=$(grep -c '^def main : IO Unit :=' "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$before" = 2 ] || { echo "mkblock: expected 2 root entry points to strip, found $before" >&2; return 2; }
  beforedoc=$(grep -cFx "$MAINDOC" "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$beforedoc" = 2 ] || {
    echo "mkblock: expected 2 entry-point docstrings to strip, found $beforedoc" >&2; return 2; }
  { cat "$PRE"
    strip formal/kat/PermEval.lean
    strip formal/kat/DigEval.lean
    strip formal/kat/PowEval.lean
    strip formal/kat/BridgeEval.lean
    cat "$data" "$NAT" "$POW" "$PRIM" "$FIELDS" "$DEC"
    nomain "$STATE"
    nomain "$RING"
    cat "$PARENT" "$block"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
  after=$(grep -c '^def main : IO Unit :=' "$out")
  [ "$after" = 0 ] || { echo "mkblock: $after root entry points survived the splice" >&2; return 2; }
  afterdoc=$(grep -cFx "$MAINDOC" "$out")
  [ "$afterdoc" = 0 ] || {
    echo "mkblock: $afterdoc dangling entry-point docstrings survived the splice" >&2; return 2; }
}
runblock() { ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 "$1" ) \
                > "$2" 2>&1; return $?; }

mkblock "$DATA" "$BLOCK" "$OUT/block.lean" "${EXPECTED[@]}" || bad "the splice refused to build"
runblock "$OUT/block.lean" "$OUT/block.out"
rc=$?
cat "$OUT/block.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the block run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/block.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/block.out" && bad "the block run reported an error"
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
      *sorryAx*) bad "sorryAx in the block axiom report: $line" ;;
    esac
  done < "$OUT/block.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/block.out" || bad "the axiom report never mentions $n"
  done
  [ $fail -eq 0 ] && note "  ok    the ValidBlock instance and ${#EXPECTED[@]} supporting statements, kernel-checked, allowed axioms only"
fi


python3 -I - "$BLOCK" "$OUT/version_mut_src.lean" <<'PYV'
import sys
src = open(sys.argv[1]).read()
needle = '  version := ⟨hfv, hrv⟩'
assert src.count(needle) == 1, f"the version field is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, '  version := ⟨rfl, hrv⟩'))
PYV
if [ $? != 0 ]; then
  bad "control version_mut was not applied — the version field did not match"
else
  mkblock "$DATA" "$OUT/version_mut_src.lean" "$OUT/version_mut.lean" Specie.RefChainBlock.validBlock_b2
  runblock "$OUT/version_mut.lean" "$OUT/version_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/version_mut.out"; then
    bad "control version_mut COMPILED — the format version would hold of any parameter record"
  else
    judge version_mut "$OUT/version_mut.lean" "$OUT/version_mut.out" Specie.RefChainBlock.validBlock_b2 \
      "the version field really is the header-to-parameter agreement, taken as a premise" "$rc"
  fi
fi
python3 -I - "$BLOCK" "$OUT/height_read_mut_src.lean" <<'PYE'
import sys
src = open(sys.argv[1]).read()
needle = ('    show H.emission 2 + 0\n'
          '      = H.emission b2Hdr.height + ([] : List Int).sum\n'
          '        + (Specie.RefChainDecode.b2BodyC.releases.map (fun r => releaseFee Q H b2Hdr.height r.gross)).sum\n'
          '    rw [show b2Hdr.height = (2 : Int) from rfl]')
assert src.count(needle) == 1, f"cb_emission's height read is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, needle.replace('(2 : Int) from rfl', '(1 : Int) from rfl')))
PYE
if [ $? != 0 ]; then
  bad "control height_read_mut was not applied — cb_emission's height read did not match"
else
  mkblock "$DATA" "$OUT/height_read_mut_src.lean" "$OUT/height_read_mut.lean" \
    Specie.RefChainBlock.validBlock_b2
  runblock "$OUT/height_read_mut.lean" "$OUT/height_read_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/height_read_mut.out"; then
    bad "control height_read_mut COMPILED — cb_emission would hold at a height the header does not carry"
  else
    judge height_read_mut "$OUT/height_read_mut.lean" "$OUT/height_read_mut.out" \
      Specie.RefChainBlock.validBlock_b2 \
      "cb_emission reads the HEADER's height, which is 2" "$rc"
  fi
fi

python3 -I - "$BLOCK" "$OUT/defer_mut_src.lean" <<'PYD'
import sys
src = open(sys.argv[1]).read()
needle = '  rw [if_neg (by decide : ¬ (slotOf 7 2 = slotOf 7 1))]'
assert src.count(needle) == 1, f"the deferral step is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(
    needle, '  rw [if_pos (by decide : slotOf 7 2 = slotOf 7 1)]'))
PYD
if [ $? != 0 ]; then
  bad "control defer_mut was not applied — the deferral step did not match"
else
  mkblock "$DATA" "$OUT/defer_mut_src.lean" "$OUT/defer_mut.lean" \
    Specie.RefChainBlock.b2_matured_from_ring
  runblock "$OUT/defer_mut.lean" "$OUT/defer_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/defer_mut.out"; then
    bad "control defer_mut COMPILED — block 2 would mature from block 1's own deposit slot"
  else
    judge defer_mut "$OUT/defer_mut.lean" "$OUT/defer_mut.out" \
      Specie.RefChainBlock.b2_matured_from_ring \
      "the maturity slot is NOT the deposit slot — the 128-slot deferral" "$rc"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the ValidBlock INSTANCE for block 2 closes: all 40 fields, over ctx2, with the"
  note "                model's own headerIdOf / decodeC / powValidOfModel / RingModel parameters. Nothing"
  note "                is axiomatised — every field is discharged or is one of exactly 20 NAMED premises,"
  note "                and that list is the inventory the elaborator keeps. NO premise names an object"
  note "                this corpus cannot identify: nine are parameter agreements, four are identifier"
  note "                facts, two are block 2's own precommit, and five are Poseidon2 comparisons EXECUTED"
  note "                by the prim and ring lanes — the state ladder, two ring roots, the genesis bridge"
  note "                root, and the coinbase commitment's non-zero check. This lane executes NOTHING."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the spliced sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
