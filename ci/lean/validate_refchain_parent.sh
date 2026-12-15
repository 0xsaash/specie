#!/usr/bin/env bash
# Check block 2's parent-context fields against block 1's state and header.
# Seven named premises cover the Q pin, preimage identifications, Blake3 identifiers, and
# Poseidon2 root comparisons; other lanes execute those checks. This lane checks their
# composition and the axiom report in the kernel.
# With --print-manifest it prints the covered-source digest.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainParentPre.lean"
PARENT="formal/instances/RefChainParent.lean"
RING="formal/instances/RefChainRingTwin.lean"
STATE="formal/instances/RefChainStateTwin.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
PRIM="formal/instances/RefChainPrim.lean"
FIELDS="formal/instances/RefChainFields.lean"
DEC="formal/instances/RefChainDecode.lean"
COVERED=("$PRE" "$PARENT" "$RING" "$STATE" "$DATA" "$NAT" "$PRIM" "$FIELDS" "$DEC" \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean formal/kat/BridgeEval.lean \
         ci/lean/validate_refchain_parent.sh ci/lean/source_manifest.sh \
         ci/lean/kat_theorems.py ci/lean/corpus_stamp.sh)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_parent.sh: the spliced-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_parent.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_parent.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
OUT="${SPECIE_RefChainP_OUT:-/tmp}/refchainparent-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainParent.lean)
EXPECTED=()
for _f in "${EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && EXPECTED+=("$_n"); done <<< "$_t"
done
TIMEOUT="${SPECIE_CONTROL_TIMEOUT:-1800}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_parent.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_parent.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_parent.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_parent.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_parent.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_parent.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_parent.sh: the spliced-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      spliced source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_parent.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_parent.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_parent.sh: the spliced sources are NOT the ones this run was asked to verify" >&2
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

bundle=$(sed -n '/^theorem parent_context_fields_b2/,/^  ⟨vp_chain_b2/p' "$PARENT")
case "$bundle" in
  *decodeCheckedBody*) ;;
  *) bad "the bundle does not carry the CHECKED decoder" ;;
esac
case "$bundle" in
  *'b2Hdr.height < 2 → b2Hdr.nBits = Q.MAX_TARGET_NBITS'*) ;;
  *) bad "the bundle does not carry BOTH difficulty conjuncts" ;;
esac
case "$bundle" in
  *'Specie.Protocol.ExecLink.nextState'*) ;;
  *) bad "the bundle does not carry the state TRANSITION" ;;
esac
nprem=$(printf '%s\n' "$bundle" | grep -oE '\((hQ|hpreG|hhashG|hpre1|hhash1|hstate|hring) :' | wc -l | tr -d ' ')
if [ "$nprem" = 7 ]; then
  note "  ok    the bundle carries the checked decoder, both difficulty conjuncts, the state transition"
  note "        and exactly SEVEN named premises"
else
  bad "the bundle names $nprem of the 7 expected premises — the count in its docstring is unearned"
fi

strip() { sed '/^import /d' "$1"; }
MAINDOC='/-- `--run` looks for `main` at the ROOT namespace -/'
nomain() { sed -e "\\|^$MAINDOC\$|d" -e '/^def main : IO Unit :=/d' "$1"; }
mkparent() {
  local data="$1" parent="$2" out="$3"; shift 3
  local before after beforedoc afterdoc
  before=$(grep -c '^def main : IO Unit :=' "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$before" = 2 ] || { echo "mkparent: expected 2 root entry points to strip, found $before" >&2; return 2; }
  beforedoc=$(grep -cFx "$MAINDOC" "$STATE" "$RING" | awk -F: '{s+=$2} END {print s}')
  [ "$beforedoc" = 2 ] || {
    echo "mkparent: expected 2 entry-point docstrings to strip, found $beforedoc" >&2; return 2; }
  { cat "$PRE"
    strip formal/kat/PermEval.lean
    strip formal/kat/DigEval.lean
    strip formal/kat/PowEval.lean
    strip formal/kat/BridgeEval.lean
    cat "$data" "$NAT" "$PRIM" "$FIELDS" "$DEC"
    nomain "$STATE"
    nomain "$RING"
    cat "$parent"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
  after=$(grep -c '^def main : IO Unit :=' "$out")
  [ "$after" = 0 ] || { echo "mkparent: $after root entry points survived the splice" >&2; return 2; }
  afterdoc=$(grep -cFx "$MAINDOC" "$out")
  [ "$afterdoc" = 0 ] || {
    echo "mkparent: $afterdoc dangling entry-point docstrings survived the splice" >&2; return 2; }
}
runparent() { ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 "$1" ) \
                > "$2" 2>&1; return $?; }

mkparent "$DATA" "$PARENT" "$OUT/parent.lean" "${EXPECTED[@]}" || bad "the splice refused to build"
runparent "$OUT/parent.lean" "$OUT/parent.out"
rc=$?
cat "$OUT/parent.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the parent run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/parent.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/parent.out" && bad "the parent run reported an error"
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
      *sorryAx*) bad "sorryAx in the parent axiom report: $line" ;;
    esac
  done < "$OUT/parent.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/parent.out" || bad "the axiom report never mentions $n"
  done
  [ $fail -eq 0 ] && note "  ok    ${#EXPECTED[@]} parent-context statements, kernel-checked, allowed axioms only"
fi


python3 -I - "$PARENT" "$OUT/chain_prem_mut_src.lean" <<'PYC'
import sys
src = open(sys.argv[1]).read()
needle = 'prev_of_hash_fact pre hpre hhash'
assert src.count(needle) == 1, f"the chain field's premise use is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'prev_of_hash_fact pre hpre rfl'))
PYC
if [ $? != 0 ]; then
  bad "control chain_prem_mut was not applied — the premise use did not match"
else
  mkparent "$DATA" "$OUT/chain_prem_mut_src.lean" "$OUT/chain_prem_mut.lean" Specie.RefChainParent.vp_chain_b2
  runparent "$OUT/chain_prem_mut.lean" "$OUT/chain_prem_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/chain_prem_mut.out"; then
    bad "control chain_prem_mut COMPILED — the chain field's identifier link came from nowhere"
  else
    judge chain_prem_mut "$OUT/chain_prem_mut.lean" "$OUT/chain_prem_mut.out" \
      Specie.RefChainParent.vp_chain_b2 \
      "the chain field's identifier link really is the supplied Blake3 premise" "$rc"
  fi
fi

python3 -I - "$PARENT" "$OUT/chain_height_mut_src.lean" <<'PYH'
import sys
src = open(sys.argv[1]).read()
needle = 'model_height_step.1'
assert src.count(needle) == 1, f"the chain field's height step is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'model_height_step.2'))
PYH
if [ $? != 0 ]; then
  bad "control chain_height_mut was not applied — the height step did not match"
else
  mkparent "$DATA" "$OUT/chain_height_mut_src.lean" "$OUT/chain_height_mut.lean" \
    Specie.RefChainParent.vp_chain_b2
  runparent "$OUT/chain_height_mut.lean" "$OUT/chain_height_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/chain_height_mut.out"; then
    bad "control chain_height_mut COMPILED — block 2's height step would serve as block 1's"
  else
    judge chain_height_mut "$OUT/chain_height_mut.lean" "$OUT/chain_height_mut.out" \
      Specie.RefChainParent.vp_chain_b2 "the chain's height link is block 1 over GENESIS" "$rc"
  fi
fi

python3 -I - "$PARENT" "$OUT/occ_mut_src.lean" <<'PYO'
import sys
src = open(sys.argv[1]).read()
needle = 'theorem b1_payload_len : H.payloadLen Specie.RefChainDecode.b1BodyC.words = 69'
assert src.count(needle) == 1, f"b1's occupancy is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(
    needle, 'theorem b1_payload_len : H.payloadLen Specie.RefChainDecode.b1BodyC.words = 13'))
PYO
if [ $? != 0 ]; then
  bad "control occ_mut was not applied — b1's occupancy did not match"
else
  mkparent "$DATA" "$OUT/occ_mut_src.lean" "$OUT/occ_mut.lean" Specie.RefChainParent.b1_payload_len
  runparent "$OUT/occ_mut.lean" "$OUT/occ_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/occ_mut.out"; then
    bad "control occ_mut COMPILED — block 1's body would have genesis's occupancy"
  else
    judge occ_mut "$OUT/occ_mut.lean" "$OUT/occ_mut.out" Specie.RefChainParent.b1_payload_len \
      "the base fee's occupancy is BLOCK 1's 69, not genesis's 13" "$rc"
  fi
fi

python3 -I - "$PARENT" "$OUT/ring_field_mut_src.lean" <<'PYR'
import sys
src = open(sys.argv[1]).read()
needle = ('    ringRootM 7 Specie.Poseidon2.PZ (ctx2 bridge).ring '
          '= (ctx2 bridge).parent.ringRoot :=\n')
assert src.count(needle) == 1, f"the ring field's conclusion is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle,
    '    ringRootM 7 Specie.Poseidon2.PZ (ctx2 bridge).ring '
    '= (ctx2 bridge).parent.stateRoot :=\n'))
PYR
if [ $? != 0 ]; then
  bad "control ring_field_mut was not applied — the ring field's conclusion did not match"
else
  mkparent "$DATA" "$OUT/ring_field_mut_src.lean" "$OUT/ring_field_mut.lean" \
    Specie.RefChainParent.vp_parent_ring_b2
  runparent "$OUT/ring_field_mut.lean" "$OUT/ring_field_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/ring_field_mut.out"; then
    bad "control ring_field_mut COMPILED — the ring result would satisfy the STATE root field"
  else
    judge ring_field_mut "$OUT/ring_field_mut.lean" "$OUT/ring_field_mut.out" \
      Specie.RefChainParent.vp_parent_ring_b2 \
      "the ring field names the header's RING root, not another 48-byte window" "$rc"
  fi
fi

python3 -I - "$PARENT" "$OUT/median_mut_src.lean" <<'PYM'
import sys
src = open(sys.argv[1]).read()
needle = '    rw [hlen]; omega'
assert src.count(needle) == 1, f"median_mem's index bound is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(
    needle, '    rw [hlen]; omega\n  have hbogus : l.length < l.length / 2 := by omega'))
PYM
if [ $? != 0 ]; then
  bad "control median_mut was not applied — median_mem's bound did not match"
else
  mkparent "$DATA" "$OUT/median_mut_src.lean" "$OUT/median_mut.lean" Specie.RefChainParent.median_mem
  runparent "$OUT/median_mut.lean" "$OUT/median_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/median_mut.out"; then
    bad "control median_mut COMPILED — omega accepted a false index bound inside median_mem"
  else
    judge median_mut "$OUT/median_mut.lean" "$OUT/median_mut.out" Specie.RefChainParent.median_mem \
      "median_mem's index reasoning is real: a false bound is refused in its own span" "$rc"
  fi
fi


note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — block 2's PARENT-CONTEXT fields are discharged against a context whose parent is"
  note "                BLOCK 1: the chain field carries the identifier link, the MTP window is handled by"
  note "                median_mem (so the field holds at any window length), the base fee reads block 1's"
  note "                own occupancy and load, the ASERT anchor is PRESENT by Chain.difficulty_anchor, and"
  note "                parent_ring consumes the ring result, and Specie.Protocol.ExecLink.nextState closes the state"
  note "                TRANSITION. parent_context_fields_b2 names SEVEN premises - the Q pin, two preimage"
  note "                identifications, two Blake3 identifier values, two Poseidon2 root comparisons - and"
  note "                this lane executes NOTHING; it carries the checked decoder and BOTH difficulty"
  note "                conjuncts."
  note "                parent_bridge is not in THIS bundle; it is discharged in the ValidBlock"
  note "                instance, from the model's own bridge root — see this script's header."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the spliced sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
