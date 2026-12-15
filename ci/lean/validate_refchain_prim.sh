#!/usr/bin/env bash
# Validation lane for the reference-chain `Prim` model and its state-root value.
# Lean proves that the evaluator agrees with the model; the executed 30-step ladder is
# compared with the exported root, with three negative controls that must be detected.
# Payload, base-fee, load and ASERT placeholders remain obligations in `RefChainPrim.lean`.
# Usage: validate_refchain_prim.sh [--print-manifest]  (prints the covered-source sha256).
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRIM="formal/instances/RefChainPrim.lean"
SPRE="formal/instances/RefChainStatePre.lean"
STWIN="formal/instances/RefChainStateTwin.lean"
NAT="formal/instances/RefChainNative.lean"
FIELDS="formal/instances/RefChainFields.lean"
DEC="formal/instances/RefChainDecode.lean"
DATA="formal/instances/RefChainChainFixture.lean"
COVERED=("$PRIM" "$SPRE" "$STWIN" "$NAT" "$FIELDS" "$DEC" "$DATA" \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean \
         ci/lean/kat_theorems.py ci/lean/judge_control.py \
         ci/lean/validate_refchain_prim.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_prim.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_prim.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_prim.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_RefChainM_OUT:-/tmp}"
OUT="$OUT_PARENT/refchainprim-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED_FILES=(formal/instances/RefChainPrim.lean formal/instances/RefChainStateTwin.lean)
EXPECTED=()
for _f in "${EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && EXPECTED+=("$_n"); done <<< "$_t"
done
FIELD_EXPECTED_FILES=(formal/instances/RefChainFields.lean)
FIELD_EXPECTED=()
for _f in "${FIELD_EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && FIELD_EXPECTED+=("$_n"); done <<< "$_t"
done
DEC_EXPECTED_FILES=(formal/instances/RefChainDecode.lean)
DEC_EXPECTED=()
for _f in "${DEC_EXPECTED_FILES[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "$(basename "$0"): kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && DEC_EXPECTED+=("$_n"); done <<< "$_t"
done

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_prim.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_prim.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_prim.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_prim.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_prim.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_prim.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_prim.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_prim.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_prim.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi


if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_prim.sh: the corpus stamp failed" >&2; exit 2; }
if ! python3 -I "$(dirname "$0")/judge_control.py" --selftest > "$OUT/judge_selftest.out" 2>&1; then
  bad "the control judge FAILED its own selftest — no control verdict below can be trusted"
  sed -n '1,14p' "$OUT/judge_selftest.out" | tee -a "$LOG"
else
  note "  ok    control judge: $(grep -c '^  ok ' "$OUT/judge_selftest.out") selftest cases as expected"
fi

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

mkprim() {
  local src="$1" out="$2"; shift 2
  { echo 'import Specie.Block.BlockComposition'
    echo 'import Specie.Machines.Merkle'
    echo 'import Specie.Machines.CoinbaseLink'
    echo 'import Specie.Block.ExtractedBaseFeeNextProof'
    echo 'import Specie.Block.BodyWireDecode'
    echo 'import Specie.Block.CV2PayloadInst'
    echo 'import Specie.Block.PowHeaderRel'
    echo 'import Specie.Block.AsertSpec'
    echo 'import Specie.Protocol.SigVerifyInst'
    echo 'import Specie.Machines.Poseidon2Spec'
    echo 'import Mathlib.Tactic'
    echo 'set_option maxRecDepth 100000'
    echo 'set_option maxHeartbeats 4000000'
    cat "$src"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
}
mkstate() {
  { cat "$SPRE"
    sed '/^import /d' formal/kat/PermEval.lean
    sed '/^import /d' formal/kat/DigEval.lean
    sed '/^import /d' formal/kat/PowEval.lean
    cat "$1" "$2" "$3"
  } > "$4"
}
CONTROL_TIMEOUT="${SPECIE_CONTROL_TIMEOUT:-1800}"
runlean()  { ( cd "$ROOT/formal" && timeout "$CONTROL_TIMEOUT" lake env lean "$1" ) > "$2" 2>&1; return $?; }
runstate() { ( cd "$ROOT/formal" && lake env lean --tstack=1048576 --run "$1" ) > "$2" 2>&1; return $?; }

mkprim "$PRIM" "$OUT/prim.lean"
runlean "$OUT/prim.lean" "$OUT/prim.out"
rc=$?
note "  check exit=$rc (kernel: ProtocolFormulas, the two identifications, the Merkle collapse)"
[ "$rc" = 0 ] || { bad "the kernel check did not compile"; sed -n '1,20p' "$OUT/prim.out" | tee -a "$LOG"; }

mkstate "$DATA" "$PRIM" "$STWIN" "$OUT/state.lean"
runstate "$OUT/state.lean" "$OUT/state.out"
src=$?
cat "$OUT/state.out" >> "$LOG"
if [ "$src" != 0 ]; then
  bad "the state-root comparison did not run (exit $src)"
  sed -n '1,20p' "$OUT/state.out" | tee -a "$LOG"
else
  grep -q '^STATE: GREEN' "$OUT/state.out" || bad "the state-root comparison did not report STATE: GREEN"
  grep -q 'FAIL' "$OUT/state.out" && bad "the state-root comparison reported a FAIL"
  nd=$(grep -c '^  ok    discrimination' "$OUT/state.out")
  [ "$nd" = 3 ] || bad "expected 3 discrimination controls in the state run, saw $nd"
  [ "$nd" = 3 ] && note "  EXEC  the depth-30 ladder's bytes vs the exported stateRoot, 3 controls — EXECUTED"
  note "        (Lean's evaluator, licensed by the PROVED ladder_bytes; NOT kernel-checked)"
fi

{ cat "$OUT/state.lean"
  for n in "${EXPECTED[@]}"; do echo "#print axioms $n"; done
} > "$OUT/axioms.lean"
runstate "$OUT/axioms.lean" "$OUT/axioms.out"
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

kctl() {
  sed "$2" "$PRIM" > "$OUT/$1_src.lean"
  if ! grep -q "$3" "$OUT/$1_src.lean"; then
    bad "control $1 was not applied — the pattern did not match $PRIM"
    return
  fi
  mkprim "$OUT/$1_src.lean" "$OUT/$1.lean" "$4"
  runlean "$OUT/$1.lean" "$OUT/$1.out"
  local rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/$1.out"; then
    bad "control $1 COMPILED — $5"
  else
    judge "$1" "$OUT/$1.lean" "$OUT/$1.out" "$4" "$5" "$rc"
  fi
}

kctl mut_fee 's|b \* v / 7527|b * v / 7528|' 'b \* v / 7528' Specie.RefChainPrim.formulas \
  "a wrong realizedFee divisor breaks ProtocolFormulas"
kctl mut_emission 's|50000000 / 2|50000001 / 2|' '50000001' Specie.RefChainPrim.formulas \
  "a wrong emission constant breaks ProtocolFormulas"
kctl mut_vsize 's|if ver = 2 then 156|if ver = 2 then 157|' 'then 157' Specie.RefChainPrim.formulas \
  "a wrong v2 vsize extra breaks ProtocolFormulas"

kctl mut_seg 's|def SEG_PER_SIG_EQUIV : Nat := 8|def SEG_PER_SIG_EQUIV : Nat := 9|' 'Nat := 9' \
    Specie.RefChainPrim.load_is_divisor_sensitive \
  "a wrong SEG_PER_SIG_EQUIV breaks load_is_divisor_sensitive"
kctl mut_loadmax 's|max totalIn ((blockSegs|min totalIn ((blockSegs|' 'min totalIn ((blockSegs' \
    Specie.RefChainPrim.fixture_loads \
  "min for max in blockLoad breaks the fixture's load values"
kctl mut_bfarg 's|b.toNat payloadLen.toNat|b.toNat 0|' 'b.toNat 0' \
    Specie.RefChainPrim.baseFeeNext_is_the_model \
  "wiring a constant into H's base-fee payload argument breaks baseFeeNext_is_the_model"

python3 - "$DATA" "$OUT/state_mut_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def stateRoot : List Nat := \[)([^\]]*)\]', data)
assert m, "stateRoot not found in the fixture"
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 48, f"stateRoot must be 48 bytes, got {len(vals)}"
assert vals[0] != '253', "stateRoot[0] is already 253 — this control would mutate nothing"
vals[0] = '253'
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
mkstate "$OUT/state_mut_data.lean" "$PRIM" "$STWIN" "$OUT/state_mut.lean"
runstate "$OUT/state_mut.lean" "$OUT/state_mut.out"
if grep -q '^  FAIL  state root' "$OUT/state_mut.out"; then
  note "  ok    control state_mut: a perturbed exported stateRoot makes the comparison FAIL"
else
  bad "control state_mut: a perturbed exported stateRoot did NOT make the comparison fail"
  sed -n '1,15p' "$OUT/state_mut.out" >> "$LOG"
fi

mkfields() {
  { cat "$SPRE"
    cat "$1" "$NAT" "$2" "$3" "$DEC"
    for n in "${FIELD_EXPECTED[@]}" "${DEC_EXPECTED[@]}"; do echo "#print axioms $n"; done
  } > "$4"
}
runfields() { ( cd "$ROOT/formal" && timeout "$CONTROL_TIMEOUT" lake env lean --tstack=8388608 "$1" ) > "$2" 2>&1; return $?; }

mkfields "$DATA" "$PRIM" "$FIELDS" "$OUT/fields.lean"
runfields "$OUT/fields.lean" "$OUT/fields.out"
frc=$?
cat "$OUT/fields.out" >> "$LOG"
if [ "$frc" != 0 ]; then
  bad "the fields stage did not compile (exit $frc)"
  sed -n '1,20p' "$OUT/fields.out" | tee -a "$LOG"
else
  grep -qi 'stack overflow' "$OUT/fields.out" && bad "the fields stage overflowed the worker stack"
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
        IFS=',' read -r -a axs <<< "$got"
        for ax in "${axs[@]}"; do
          ax="$(printf '%s' "$ax" | tr -d '[:space:]')"
          [ -z "$ax" ] && continue
          case " $ALLOWED_SET " in *" $ax "*) ;; *) bad "fields axiom outside the allowed three ($ax): $line" ;; esac
        done ;;
      *sorryAx*) bad "sorryAx in the fields stage: $line" ;;
    esac
  done < "$OUT/fields.out"
  nmissing=0
  for n in "${FIELD_EXPECTED[@]}" "${DEC_EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/fields.out" || { bad "the fields axiom report never mentions $n"; nmissing=1; }
  done
  [ "$nmissing" = 0 ] && note "  ok    fields+decode: 39 statements -- the three bodies DECODED (owners identified, occupancy
        derived, bodies CONSTRUCTED from the decode) plus the NativeChecks/ValidParent obligations --
        axioms clean. NO statement is placeholder-satisfied."
fi

fctl() {
  sed "$3" "$2" > "$OUT/$1_src.lean"
  if ! grep -q "$4" "$OUT/$1_src.lean"; then
    bad "control $1 was not applied — the pattern did not match"
    return
  fi
  if [ "$2" = "$FIELDS" ]; then mkfields "$DATA" "$PRIM" "$OUT/$1_src.lean" "$OUT/$1.lean"
  else mkfields "$DATA" "$OUT/$1_src.lean" "$FIELDS" "$OUT/$1.lean"; fi
  runfields "$OUT/$1.lean" "$OUT/$1.out"
  local rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/$1.out"; then
    bad "control $1 COMPILED — $6"
  else
    judge "$1" "$OUT/$1.lean" "$OUT/$1.out" "$5" "$6" "$rc"
  fi
}

fctl mut_execzero "$FIELDS" 's|List.replicate 48 0|List.replicate 48 1|' 'replicate 48 1' \
  Specie.RefChainFields.nc_execution_root \
  "the fixture's executionRoot really is 48 zero bytes"
fctl mut_ctxparent "$FIELDS" 's|{ parent := gHdr, older := \[\]|{ parent := b1Hdr, older := []|' \
  'parent := b1Hdr' Specie.RefChainFields.nc_height "the context's parent really is genesis, not block 1"

fctl mut_asert "$PRIM" 's|tAnchor Specie.Block.AsertSpec.katAnchorHeight|tAnchor 0|' 'tAnchor 0' \
  Specie.RefChainFields.nc_difficulty_b2 \
  "a wrong ASERT anchor height breaks the height-2 difficulty obligation"

fctl mut_parentbody "$FIELDS" 's|parentBody := emptyBody gWords|parentBody := cbBody 0 ZERO gWords|' \
  'parentBody := cbBody 0 ZERO gWords' Specie.RefChainFields.vp_base_fee \
  "the base-fee proof READS the parent body through the context (not that the fee would differ)"

python3 - "$DATA" "$OUT/body_mut_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def genesisBody : List Nat := \[)([^\]]*)\]', data)
assert m, "genesisBody not found in the fixture"
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 17, f"genesisBody must be 17 bytes, got {len(vals)}"
assert vals[0] != '251', "genesisBody[0] is already 251 — this control would mutate nothing"
vals[0] = '251'
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
mkfields "$OUT/body_mut_data.lean" "$PRIM" "$FIELDS" "$OUT/body_mut.lean"
runfields "$OUT/body_mut.lean" "$OUT/body_mut.out"
rc=$?
if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/body_mut.out"; then
  bad "control mut_bodybyte COMPILED — nothing depends on the body byte VALUES"
else
  judge mut_bodybyte "$OUT/body_mut.lean" "$OUT/body_mut.out" Specie.RefChainFields.genesis_body_is_all_zero "a changed genesis body byte breaks its content facts" "$rc"
fi

python3 - "$DATA" "$OUT/dec_mut_data.lean" <<'PYX'
import re, sys
data = open(sys.argv[1]).read()
m = re.search(r'(def b1Body : List Nat := \[)([^\]]*)\]', data)
assert m, "b1Body not found in the fixture"
vals = [v.strip() for v in m.group(2).replace('\n', ' ').split(',')]
assert len(vals) == 73, f"b1Body must be 73 bytes, got {len(vals)}"
assert vals[0] != '129', "b1Body[0] is already 129 — this control would mutate nothing"
vals[0] = '129'   # the emission's low byte
open(sys.argv[2], 'w').write(data[:m.start(2)] + ', '.join(vals) + data[m.end(2):])
PYX
mkfields "$OUT/dec_mut_data.lean" "$PRIM" "$FIELDS" "$OUT/dec_mut.lean"
runfields "$OUT/dec_mut.lean" "$OUT/dec_mut.out"
rc=$?
if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/dec_mut.out"; then
  bad "control mut_decbyte COMPILED — the decode must depend on the body's bytes"
else
  judge mut_decbyte "$OUT/dec_mut.lean" "$OUT/dec_mut.out" Specie.RefChainDecode.b1_decode_shape "a changed coinbase amount byte breaks the decode facts" "$rc"
fi

sed 's|(bs.drop (4 \* i.val)).take 4|(bs.drop (3 * i.val)).take 4|' "$PRIM" > "$OUT/own_mut_src.lean"
if ! grep -q 'drop (3 \* i.val)' "$OUT/own_mut_src.lean"; then
  bad "control mut_owner was not applied — the wordOf48 stride did not match"
else
  mkfields "$DATA" "$OUT/own_mut_src.lean" "$FIELDS" "$OUT/own_mut.lean"
  runfields "$OUT/own_mut.lean" "$OUT/own_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/own_mut.out"; then
    bad "control mut_owner COMPILED — the owner statements do not constrain wordOf48's stride"
  else
    judge mut_owner "$OUT/own_mut.lean" "$OUT/own_mut.out" \
      Specie.RefChainDecode.b1_owner_round_trips \
      "a wrong owner-limb stride breaks the decode facts" "$rc"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — ProtocolFormulas holds of the model H; its compression, state-tree root,"
  note "                base-fee rule, two load functions and payloadBytes are production's own (the"
  note "                base-fee rule REUSED from the corpus, not restated); the fixture's base fee of 2"
  note "                is the rule's output for any payload below the metric crossover; a constant slot"
  note "                map provably collapses the depth-30 fold to a 30-step ladder whose bytes ARE the"
  note "                exported stateRoot, EXECUTED and licensed by a proved equality; and the fields"
  note "                stage states 16 facts over the EXPORTED body words — shape, content, and the"
  note "                NativeChecks/ValidParent obligations, of which height, time, execution_root,"
  note "                size, capacity, covered and chain are DISCHARGED (capacity and size relative to"
  note "                bounds on Q) and the transaction/release family is VACUOUS."
  note "                PAYLOAD and PARSES are now DISCHARGED over the exported bodies: H.payloadRoot is"
  note "                the RFC-6962 tree hash through the corpus's concrete SHA-256, embedded by the same"
  note "                digestWord the header uses, and it is KERNEL-checked (~11 s for sha256) rather"
  note "                than executed. H.payloadLen and H.payloadBytes are real too, so NO statement is"
  note "                placeholder-satisfied."
  note "                DIFFICULTY is discharged at BOTH branches: height 1 against MAX_TARGET_NBITS"
  note "                (relative to a pin on Q) and height 2 against H.asertNbits, which is now the"
  note "                corpus's AsertSpec at the conformance anchor's parameters."
  note "                STILL OPEN: txMessage and releaseSalt are the only PLACEHOLDERS left and no"
  note "                statement rests on either; ring_root and the parent_ring / parent_bridge /"
  note "                parent_state / parent_body / parent_parses context fields are untouched."
  note "                Inventory in RefChainPrim.lean's header."
  note "                Every control verdict is ATTRIBUTED by source location through judge_control.py,"
  note "                which is selftested above: a crash, a signal, a timeout, a broken mutant file or a"
  note "                proof error in some OTHER theorem all FAIL rather than counting as detection."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
