#!/usr/bin/env bash
# Validation lane connecting the model's ring roots to the fixture headers.
# Lean proves the ring steps, the root encoding and the header-field mapping. Executed
# evaluator comparisons provide the exported root values; the lane requires both the
# kernel checks and those comparisons, plus discrimination and perturbation controls.
# Usage: validate_refchain_ring.sh [--print-manifest]  (prints the covered-source sha256).
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainRingPre.lean"
RING="formal/instances/RefChainRingTwin.lean"
DATA="formal/instances/RefChainChainFixture.lean"
NAT="formal/instances/RefChainNative.lean"
PRIM="formal/instances/RefChainPrim.lean"
FIELDS="formal/instances/RefChainFields.lean"
DEC="formal/instances/RefChainDecode.lean"
COVERED=("$PRE" "$RING" "$DATA" "$NAT" "$PRIM" "$FIELDS" "$DEC" \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean formal/kat/BridgeEval.lean \
         ci/lean/validate_refchain_ring.sh ci/lean/source_manifest.sh \
         ci/lean/kat_theorems.py ci/lean/corpus_stamp.sh)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_ring.sh: the spliced-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_ring.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_ring.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
OUT="${SPECIE_RefChainR_OUT:-/tmp}/refchainring-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainRingTwin.lean)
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
  [ -f "$f" ] || { echo "validate_refchain_ring.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_ring.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_ring.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_ring.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_ring.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_ring.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_ring.sh: the spliced-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      spliced source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_ring.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_ring.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_ring.sh: the spliced sources are NOT the ones this run was asked to verify" >&2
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

strip() { sed '/^import /d' "$1"; }
mkring() {
  local data="$1" ring="$2" out="$3"; shift 3
  { cat "$PRE"
    strip formal/kat/PermEval.lean
    strip formal/kat/DigEval.lean
    strip formal/kat/PowEval.lean
    strip formal/kat/BridgeEval.lean
    cat "$data" "$NAT" "$PRIM" "$FIELDS" "$DEC" "$ring"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
}
runring() { ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 --run "$1" ) \
              > "$2" 2>&1; return $?; }

mkring "$DATA" "$RING" "$OUT/ring.lean" "${EXPECTED[@]}"
runring "$OUT/ring.lean" "$OUT/ring.out"
rc=$?
cat "$OUT/ring.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the ring run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/ring.out" | tee -a "$LOG"
else
  grep -q '^RING: GREEN' "$OUT/ring.out" || bad "the ring comparison did not report RING: GREEN"
  grep -q 'FAIL' "$OUT/ring.out" && bad "the ring comparison reported a FAIL"
  nr=$(grep -c '^  ok    ring ' "$OUT/ring.out")
  nd=$(grep -c '^  ok    discrimination' "$OUT/ring.out")
  ng=$(grep -c '^  ok    discharge ' "$OUT/ring.out")
  nb=$(grep -c '^  ok    bridge: ' "$OUT/ring.out")
  nl=$(grep -c '^  ok    cb_leaves: ' "$OUT/ring.out")
  [ "$nr" = 3 ] || bad "expected 3 ring-root comparisons, saw $nr"
  [ "$nd" = 3 ] || bad "expected 3 discrimination controls, saw $nd"
  [ "$ng" = 5 ] || bad "expected 5 composed-theorem discharges, saw $ng"
  [ "$nb" = 1 ] || bad "expected the genesis bridge-root comparison, saw $nb"
  [ "$nl" = 1 ] || bad "expected the cb_leaves comparison, saw $nl"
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
      *sorryAx*) bad "sorryAx in the ring axiom report: $line" ;;
    esac
  done < "$OUT/ring.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/ring.out" || bad "the axiom report never mentions $n"
  done
  [ "$nr" = 3 ] && [ "$nd" = 3 ] && [ "$ng" = 5 ] && [ "$nb" = 1 ] && [ "$nl" = 1 ] && \
    note "  EXEC  3 ring roots vs the exported ringRoot*, 3 discrimination controls, and the 3 composed"
  note "        root theorems APPLIED to those comparisons as their hypotheses. The application is"
  note "        TYPECHECKED, so a comparison cannot drift from the theorem it discharges — but the"
  note "        dependent if-binding typechecks UNDER THE BRANCH ASSUMPTION, the branch is chosen by COMPILED"
  note "        EXECUTION and proof terms are ERASED, so no closed kernel-checked root theorem is"
  note "        produced. The roots' TRUTH is Lean's evaluator, licensed by the PROVED subS_holds and"
  note "        sub_zero."
fi

python3 -I - "$DATA" "$OUT/ring_mut_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def ringRootB1 : List Nat := \[)([^\]]*)\]', data)
assert m, "ringRootB1 not found in the fixture"
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 48, f"ringRootB1 must be 48 bytes, got {len(vals)}"
assert vals[0] != '249', "ringRootB1[0] is already 249 - this control would mutate nothing"
vals[0] = '249'
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
if [ $? != 0 ]; then
  bad "control ring_mut was not applied — the fixture's ringRootB1 could not be perturbed"
else
  mkring "$OUT/ring_mut_data.lean" "$RING" "$OUT/ring_mut.lean" \
    Specie.RefChainRingTwin.exported_roots_are_the_header_fields
  runring "$OUT/ring_mut.lean" "$OUT/ring_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/ring_mut.out"; then
    bad "control ring_mut COMPILED — a perturbed export is no longer the header's own ringRoot field"
  else
    judge ring_mut "$OUT/ring_mut.lean" "$OUT/ring_mut.out" \
      Specie.RefChainRingTwin.exported_roots_are_the_header_fields \
      "a perturbed exported ringRootB1 is no longer the header's own ringRoot field" "$rc"
  fi
fi

sed 's|if k = slotOf 7 1 then pzA (commitA cb1 1)|if k = slotOf 7 5 then pzA (commitA cb1 1)|' "$RING" > "$OUT/slot_mut_src.lean"
if [ "$(grep -c 'if k = slotOf 7 5 then pzA (commitA cb1 1)' "$OUT/slot_mut_src.lean")" != 1 ]; then
  bad "control slot_mut was not applied — the leafA1 slot line did not match exactly once"
else
  mkring "$DATA" "$OUT/slot_mut_src.lean" "$OUT/slot_mut.lean" Specie.RefChainRingTwin.leafA1_holds
  runring "$OUT/slot_mut.lean" "$OUT/slot_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/slot_mut.out"; then
    bad "control slot_mut COMPILED — depositing into the wrong slot breaks leafA1_holds"
  else
    judge slot_mut "$OUT/slot_mut.lean" "$OUT/slot_mut.out" Specie.RefChainRingTwin.leafA1_holds \
      "depositing into the wrong slot makes leafA1_holds unprovable" "$rc"
  fi
fi

python3 -I - "$RING" "$OUT/exec_mut_src.lean" <<'PYE'
import sys
src = open(sys.argv[1]).read()
needle = '(ringBytes (subR leafA1 [slotOf 7 1] 7 0)) ringRootB1)'
assert src.count(needle) == 1, f"the b1 comparison line is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, '(ringBytes (subR leafA1 [slotOf 7 3] 7 0)) ringRootB1)'))
PYE
if [ $? != 0 ]; then
  bad "control exec_mut was not applied — the b1 comparison line did not match"
else
  mkring "$DATA" "$OUT/exec_mut_src.lean" "$OUT/exec_mut.lean" "${EXPECTED[@]}"
  runring "$OUT/exec_mut.lean" "$OUT/exec_mut.out"
  rc=$?
  nf=$(grep -c '^  FAIL  ring b1' "$OUT/exec_mut.out")
  if [ "$rc" = 0 ] && [ "$nf" = 1 ] && ! grep -qiE 'error|sorryAx' "$OUT/exec_mut.out"; then
    note "  ok    control exec_mut: a wrong pruned slot in the RUNTIME comparison fails it, proofs intact"
  elif [ "$rc" != 0 ]; then
    bad "control exec_mut: the mutant exited $rc — the proofs were disturbed, so this is not a comparison detection"
    sed -n '1,15p' "$OUT/exec_mut.out" >> "$LOG"
  else
    bad "control exec_mut: the wrong pruned slot did NOT fail the b1 comparison (saw $nf FAIL lines)"
    sed -n '1,15p' "$OUT/exec_mut.out" >> "$LOG"
  fi
fi

python3 -I - "$RING" "$OUT/hdr_mut_src.lean" <<'PYH'
import sys
src = open(sys.argv[1]).read()
needle = '    Specie.RefChainNative.b1Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ ring1 := by'
assert src.count(needle) == 1, f"b1's root identification is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(
    needle, '    Specie.RefChainNative.b2Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ ring1 := by'))
PYH
if [ $? != 0 ]; then
  bad "control hdr_mut was not applied — b1's root identification did not match"
else
  mkring "$DATA" "$OUT/hdr_mut_src.lean" "$OUT/hdr_mut.lean" \
    Specie.RefChainRingTwin.b1_ringRoot_is_the_model_root
  runring "$OUT/hdr_mut.lean" "$OUT/hdr_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/hdr_mut.out"; then
    bad "control hdr_mut COMPILED — block 1's root identification would hold of block 2's header"
  else
    judge hdr_mut "$OUT/hdr_mut.lean" "$OUT/hdr_mut.out" \
      Specie.RefChainRingTwin.b1_ringRoot_is_the_model_root \
      "block 1's root identification does NOT hold of block 2's header" "$rc"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — NativeChecks.ring_root is DISCHARGED over the fixture at the Word level:"
  note "                the existential and ringStepM are PROVED over BOTH constructed bodies' own"
  note "                coinbase commitments; genesis's empty ring has the all-ZERO ladder root by"
  note "                sub_zero; the pruned roots carry the model roots by subS_holds REUSED from"
  note "                BridgeEval; the exported ringRoot* ARE the raw headers' own fields; and"
  note "                canonicality plus rootLimbs_rootBytes48 invert the encoding, giving"
  note "                hdr.ringRoot = ringRootM PZ r for all three blocks."
  note "                THE ONE EXECUTED INPUT is each composed theorem's hypothesis — the evaluator"
  note "                comparison — DISCHARGED BY RUNNING IT here, not by the kernel. The theorems are"
  note "                applied to those comparisons, which binds the two; it does not make them closed."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the spliced sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
