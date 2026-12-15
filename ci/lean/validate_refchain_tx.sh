#!/usr/bin/env bash
# Validate the reference spend transaction and its block-level transaction fields.
# The parent state and body are constructed; this lane does not build a `ValidBlock`.
# Nine premises remain, including signature/message agreement and two commitment
# nonzero checks. Four kind-specific fields are vacuous for a `.spend` transaction.
# Usage: validate_refchain_tx.sh [--print-manifest]; the flag prints the sha256 stamp of the
# covered sources and exits.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

PRE="formal/instances/RefChainTxPre.lean"
TX="formal/instances/RefChainTx.lean"
TXSIG="formal/instances/RefChainTxSigData.lean"
PRIM="formal/instances/RefChainPrim.lean"

COVERED=("$PRE" "$TX" "$TXSIG" "$PRIM" ci/lean/check_qprod.py \
         formal/kat/gen_txsigkat.py formal/kat/txsig_vectors.json \
         formal/kat/PermEval.lean formal/kat/DigEval.lean formal/kat/PowEval.lean \
         formal/kat/BridgeEval.lean formal/kat/SigEval.lean \
         ci/lean/validate_refchain_tx.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh \
         prover/validity/tests/lean_txsig_export.rs \
         ci/lean/kat_theorems.py formal/Specie/Protocol/ValidBlock.lean)
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_tx.sh: the spliced-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tx.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] \
    || { echo "validate_refchain_tx.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

OUT="${SPECIE_RefChainT_OUT:-/tmp}/refchaintx-$RUN_ID"
LOG="$OUT/lane.log"
ALLOWED_SET='propext Classical.choice Quot.sound'
EXPECTED=(Specie.RefChainTx.validTx_ref Specie.RefChainTx.b_txs
          Specie.RefChainTx.b_no_reuse Specie.RefChainTx.b_no_double_write Specie.RefChainTx.b_inserts_empty
          Specie.RefChainTx.commitAg_holds Specie.RefChainTx.commit_ne_zero_of_bytes
          Specie.RefChainTx.vsize_is_the_reference Specie.RefChainTx.realized_fee_is_the_base_fee
          Specie.RefChainTx.sec_fee_at Specie.RefChainTx.sec_fee_of_ref
          Specie.RefChainTx.f_conservation Specie.RefChainTx.f_fee_ceiling Specie.RefChainTx.f_floor
          Specie.RefChainTx.f_inputs_exist Specie.RefChainTx.f_outputs_empty
          Specie.RefChainTx.f_inputs_distinct Specie.RefChainTx.f_outputs_distinct
          Specie.RefChainTx.f_lock_amount Specie.RefChainTx.f_lock_chain Specie.RefChainTx.f_lock_commitment
          Specie.RefChainTx.f_register_chain
          Specie.RefChainTx.authorized_of_witness Specie.RefChainTx.authorized_at_witness_owner
          Specie.RefChainTx.authorized_of_witness_at_H
          Specie.RefChainTx.changeWordA_holds Specie.RefChainTx.signedWords_txRef
          Specie.RefChainTx.digA_holds
          Specie.RefChainTx.validTx_at_Qprod Specie.RefChainTx.Qprod_floor_is_tight
          Specie.RefChainTx.dig_ignores_sig Specie.RefChainTx.sRef_idx
          Specie.RefChainTx.sRef_canon_sigma Specie.RefChainTx.sRef_canon_sibs
          Specie.RefChainTx.sRef_canon_kp Specie.RefChainTx.sRef_canon_kpx
          Specie.RefChainTx.owner_is_the_witness_root Specie.RefChainTx.validTx_signed
          Specie.RefChainTx.wordsAA_eq_wordsA Specie.RefChainTx.sRef_words_of_exec
          Specie.RefChainTx.owner_of_exec
          Specie.RefChainTx.forkIdAt_Qprod Specie.RefChainTx.seed_height_agnostic
          Specie.RefChainTx.dig_height_agnostic Specie.RefChainTx.message_height_agnostic
          Specie.RefChainTx.mintCommitA_holds Specie.RefChainTx.mint_ne_zero_of_bytes
          Specie.RefChainTx.chainIdFoldA_holds
          Specie.RefChainTx.validTx_lock Specie.RefChainTx.validTx_register
          Specie.RefChainTx.sRef_digits
          Specie.RefChainTx.digALock_holds Specie.RefChainTx.digAReg_holds
          Specie.RefChainTx.sLock_digits Specie.RefChainTx.sReg_digits
          Specie.RefChainTx.sLock_idx Specie.RefChainTx.sReg_idx
          Specie.RefChainTx.validTx_lock_signed Specie.RefChainTx.validTx_register_signed)
TIMEOUT="${SPECIE_CONTROL_TIMEOUT:-1800}"

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_tx.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_tx.sh: lake not on PATH" >&2; exit 2; }
[ -d "$ROOT/formal/.lake/build/lib/lean/Specie" ] || {
  echo "validate_refchain_tx.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$(dirname "$OUT")" || exit 2
mkdir "$OUT" || { echo "validate_refchain_tx.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"

if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi
SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") \
  || { echo "validate_refchain_tx.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/ source stamp: ${SRC:0:16}  (this verdict covers THIS tree and no other)"

_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_tx.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_tx.sh: the spliced-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      spliced source manifest: ${EXP:0:16}  (the files whose theorems this lane AUDITS)"
if [ -n "$EXPDIRTY" ]; then
  note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
fi
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tx.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_tx.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_tx.sh: the spliced sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the spliced sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

python3 -I "$(dirname "$0")/judge_control.py" --selftest > "$OUT/judge_selftest.out" 2>&1
if [ $? != 0 ]; then
  bad "control judge: its own selftest failed — no control verdict below can be trusted"
  sed -n '1,14p' "$OUT/judge_selftest.out" | tee -a "$LOG"
else
  njudge=$(grep -c '^  ok ' "$OUT/judge_selftest.out")
  if [ "$njudge" != 20 ]; then
    bad "control judge: $njudge selftest cases ran, not the 20 expected — no verdict below can be trusted"
  else
    note "  ok    control judge: $njudge selftest cases as expected"
  fi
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

inst=$(sed -n '/^theorem validTx_ref/,/^    ValidTx Q H SigVerify/p' "$TX")
nprem=$(printf '%s\n' "$inst" | grep -oE '\(h[A-Za-z0-9_]* :' | grep -vx '(height :' | wc -l | tr -d ' ')
if [ "$nprem" != 10 ]; then
  bad "validTx_ref names $nprem Prop premises, not the 10 this lane and the write-up claim"
fi
nfields=$(sed -n '/^structure ValidTx/,/^-- ── the block rules/p' formal/Specie/Protocol/ValidBlock.lean \
            | grep -cE '^  [a-z_]+ :')
if [ "$nfields" != 18 ]; then
  bad "ValidTx has $nfields fields, not the 18 this lane and the write-up claim"
fi
nvac=$(grep -cE '^theorem f_(lock_amount|lock_chain|lock_commitment|register_chain)' "$TX")
if [ "$nvac" != 4 ]; then
  bad "the file declares $nvac vacuous-field statements, not 4 — the 14/18 split is stale"
fi
for g in validTx_lock validTx_register; do
  grep -q "^theorem $g" "$TX" || bad "the instance that fires the vacuous fields is gone: $g"
done
[ "$nfields" = 18 ] && [ "$nvac" = 4 ] \
  && note "  ok    ValidTx has 18 fields: validTx_ref proves 14 and names 4 vacuous by .spend;" \
  && note "        validTx_lock fires the three lock fields and validTx_register the fourth"

for g in hauth hx0 hx1; do
  case "$inst" in
    *"($g :"*) ;;
    *) bad "the inventory lost a premise that is not a parameter agreement: $g" ;;
  esac
done
case "$inst" in
  *'ValidTx Q H SigVerify height 2 stRef stRef txRef'*) ;;
  *) bad "validTx_ref does not conclude a ValidTx instance over the reference transaction" ;;
esac
[ "$nprem" = 10 ] && note "  ok    validTx_ref concludes a ValidTx INSTANCE and names exactly 10 Prop premises,"
[ "$nprem" = 10 ] && note "        five spend-layer limits, two height bounds, hauth, hx0 and hx1"

for g in f_lock_amount f_lock_chain f_lock_commitment f_register_chain; do
  grep -q "^theorem $g" "$TX" || bad "the vacuous-field statement $g is gone"
done
grep -q 'kind := .spend' "$TX" || bad "txRef is no longer a .spend — the four vacuity claims are stale"

_rg="$OUT/regen"; mkdir -p "$_rg/formal/kat" "$_rg/formal/instances" 2>/dev/null
cp formal/kat/gen_txsigkat.py formal/kat/txsig_vectors.json "$_rg/formal/kat/" 2>/dev/null
if ( cd "$_rg/formal/kat" && python3 gen_txsigkat.py >/dev/null 2>&1 ) \
     && cmp -s "$_rg/formal/instances/RefChainTxSigData.lean" "$ROOT/$TXSIG"; then
  note "  ok    RefChainTxSigData.lean IS what gen_txsigkat.py produces from the exported vectors"
else
  bad "RefChainTxSigData.lean is NOT what gen_txsigkat.py produces — hand-edited, or the vectors changed"
fi

_qp=$(python3 -I "$(dirname "$0")/check_qprod.py" 2>&1)
if [ $? != 0 ]; then
  bad "Qprod does not match production: $(printf '%s\n' "$_qp" | grep MISMATCH | head -2 | tr '\n' ' ')"
else
  note "  ok    $(printf '%s\n' "$_qp" | tail -1)"
fi

AUDIT_EXEMPT="commit_canon zero_bytes f_n_in f_expiry foldl_snd_zero"
_thms=$(python3 -I ci/lean/kat_theorems.py "$TX" 2>/dev/null | sed 's/^Specie\.RefChainTx\.//' | LC_ALL=C sort -u)
[ -n "$_thms" ] || bad "kat_theorems.py found no theorems in $TX — the coverage gate would be vacuous"
for t in $_thms; do
  case " ${EXPECTED[*]} " in
    *" Specie.RefChainTx.$t "*) continue ;;
  esac
  case " $AUDIT_EXEMPT " in
    *" $t "*) continue ;;
  esac
  bad "theorem $t is neither in EXPECTED nor audit-exempt — its axioms are never checked"
done
_thms_sp=$(printf '%s ' $_thms)
for t in $AUDIT_EXEMPT; do
  case " $_thms_sp " in
    *" $t "*) ;;
    *) bad "audit-exempt $t is not a theorem in $TX — the exemption list is stale" ;;
  esac
done
for e in "${EXPECTED[@]}"; do
  grep -qE "^(theorem|def|abbrev|noncomputable def) ${e#Specie.RefChainTx.}( |\(|:|$)" "$TX" \
    || bad "EXPECTED names $e, which is not declared in $TX — the audit list is stale prose"
done

strip() { sed '/^import /d' "$1"; }
mktx() {
  local tx="$1" out="$2"; shift 2
  { cat "$PRE"
    strip formal/kat/PermEval.lean
    strip formal/kat/DigEval.lean
    strip formal/kat/PowEval.lean
    strip formal/kat/BridgeEval.lean
    strip formal/kat/SigEval.lean
    cat "$PRIM" "$TXSIG" "$tx"
    for n in "$@"; do echo "#print axioms $n"; done
  } > "$out"
}
runtx() { ( cd "$ROOT/formal" && timeout "$TIMEOUT" lake env lean --tstack=8388608 --run "$1" ) \
            > "$2" 2>&1; return $?; }

mktx "$TX" "$OUT/tx.lean" "${EXPECTED[@]}"
runtx "$OUT/tx.lean" "$OUT/tx.out"
rc=$?
cat "$OUT/tx.out" >> "$LOG"
if [ "$rc" != 0 ]; then
  bad "the tx run did not complete (exit $rc)"
  sed -n '1,20p' "$OUT/tx.out" | tee -a "$LOG"
else
  grep -qiE '^.*error' "$OUT/tx.out" && bad "the tx run reported an error"
  grep -q "uses 'sorry'" "$OUT/tx.out" \
    && bad "a declaration uses 'sorry': $(grep -n "uses 'sorry'" "$OUT/tx.out" | head -1)"
  TX_OKS=31
  _oks=$(grep -c '^  ok    ' "$OUT/tx.out")
  [ "$_oks" = "$TX_OKS" ] \
    || bad "the tx run printed $_oks ok lines, expected $TX_OKS — a check was added or lost"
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
      *sorryAx*) bad "sorryAx in the tx axiom report: $line" ;;
    esac
  done < "$OUT/tx.out"
  for n in "${EXPECTED[@]}"; do
    grep -q "'$n'" "$OUT/tx.out" || bad "the axiom report never mentions $n"
  done
  for _d in 'discharge authorized: validTx_signed APPLIED' \
            'discharge lock authorized: validTx_lock_signed APPLIED' \
            'discharge register authorized: validTx_register_signed APPLIED'; do
    grep -q "$_d" "$OUT/tx.out" || bad "NOT discharged from production's signature: $_d"
  done
  grep -q '^  EXEC ' "$OUT/tx.out" \
    || bad "the executed side did not report that every comparison and control passed"
  [ $fail -eq 0 ] && note "  ok    ${#EXPECTED[@]} transaction statements, kernel-checked, allowed axioms only"
fi


python3 -I - "$TX" "$OUT/floor_mut_src.lean" <<'PYF'
import sys
src = open(sys.argv[1]).read()
needle = 'def outCoin0 : Coin := { amount := 21000,'
assert src.count(needle) == 1, f"outCoin0's amount is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'def outCoin0 : Coin := { amount := 20999,'))
PYF
if [ $? != 0 ]; then
  bad "control floor_mut was not applied — outCoin0's amount did not match"
else
  mktx "$OUT/floor_mut_src.lean" "$OUT/floor_mut.lean" Specie.RefChainTx.f_floor
  runtx "$OUT/floor_mut.lean" "$OUT/floor_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/floor_mut.out"; then
    bad "control floor_mut COMPILED — an output below FLOOR satisfied the floor rule"
  else
    judge floor_mut "$OUT/floor_mut.lean" "$OUT/floor_mut.out" Specie.RefChainTx.f_floor \
      "the FLOOR rule really binds every output of a two-output transaction" "$rc"
  fi
fi

python3 -I - "$TX" "$OUT/cons_mut_src.lean" <<'PYC'
import sys
src = open(sys.argv[1]).read()
needle = 'def outCoin1 : Coin := { amount := 28978,'
assert src.count(needle) == 1, f"outCoin1's amount is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'def outCoin1 : Coin := { amount := 28979,'))
PYC
if [ $? != 0 ]; then
  bad "control cons_mut was not applied — outCoin1's amount did not match"
else
  mktx "$OUT/cons_mut_src.lean" "$OUT/cons_mut.lean" Specie.RefChainTx.f_conservation
  runtx "$OUT/cons_mut.lean" "$OUT/cons_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/cons_mut.out"; then
    bad "control cons_mut COMPILED — the surplus need not equal the realized fee"
  else
    judge cons_mut "$OUT/cons_mut.lean" "$OUT/cons_mut.out" Specie.RefChainTx.f_conservation \
      "conservation is EXACT: one unit of change breaks it" "$rc"
  fi
fi

python3 -I - "$TX" "$OUT/vsize_mut_src.lean" <<'PYV'
import sys
src = open(sys.argv[1]).read()
needle = 'txRef.outputs.length = 7527 := by'
assert src.count(needle) == 1, f"the vsize claim is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'txRef.outputs.length = 7528 := by'))
PYV
if [ $? != 0 ]; then
  bad "control vsize_mut was not applied — the vsize claim did not match"
else
  mktx "$OUT/vsize_mut_src.lean" "$OUT/vsize_mut.lean" Specie.RefChainTx.vsize_is_the_reference
  runtx "$OUT/vsize_mut.lean" "$OUT/vsize_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/vsize_mut.out"; then
    bad "control vsize_mut COMPILED — the reference vsize would be any value"
  else
    judge vsize_mut "$OUT/vsize_mut.lean" "$OUT/vsize_mut.out" Specie.RefChainTx.vsize_is_the_reference       "the reference shape's vsize IS 7527, production's VSIZE_REF, by arithmetic" "$rc"
  fi
fi

python3 -I - "$TX" "$OUT/slot_mut_src.lean" <<'PYS'
import sys
src = open(sys.argv[1]).read()
# anchored to the SPEND: `txLock` carries an identical input line, so the bare input is no longer
# unique — the two-output line that follows it is what distinguishes `txRef`.
needle = '''inputs := [{ coin := inCoin, slot := inSlot, sig := sRef }]\n    outputs := [{ coin := outCoin0, slot := outSlot0 }, { coin := outCoin1, slot := outSlot1 }]'''
assert src.count(needle) == 1, f"the input's slot is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(
    needle, '''inputs := [{ coin := inCoin, slot := inSlot + 1, sig := sRef }]\n    outputs := [{ coin := outCoin0, slot := outSlot0 }, { coin := outCoin1, slot := outSlot1 }]'''))
PYS
if [ $? != 0 ]; then
  bad "control slot_mut was not applied — the input's slot did not match"
else
  mktx "$OUT/slot_mut_src.lean" "$OUT/slot_mut.lean" Specie.RefChainTx.f_inputs_exist
  runtx "$OUT/slot_mut.lean" "$OUT/slot_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/slot_mut.out"; then
    bad "control slot_mut COMPILED — an input could name a slot the parent state does not hold"
  else
    judge slot_mut "$OUT/slot_mut.lean" "$OUT/slot_mut.out" Specie.RefChainTx.f_inputs_exist \
      "the recorded input slot really is the one holding that commitment" "$rc"
  fi
fi

python3 -I - "$TX" "$OUT/dup_mut_src.lean" <<'PYD'
import sys
src = open(sys.argv[1]).read()
needle = 'def outSlot1 : Nat := 12'
assert src.count(needle) == 1, f"outSlot1 is not unique ({src.count(needle)} matches)"
open(sys.argv[2], 'w').write(src.replace(needle, 'def outSlot1 : Nat := 11'))
PYD
if [ $? != 0 ]; then
  bad "control dup_mut was not applied — outSlot1 did not match"
else
  mktx "$OUT/dup_mut_src.lean" "$OUT/dup_mut.lean" Specie.RefChainTx.f_outputs_distinct
  runtx "$OUT/dup_mut.lean" "$OUT/dup_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/dup_mut.out"; then
    bad "control dup_mut COMPILED — one transaction's two outputs would share a slot"
  else
    judge dup_mut "$OUT/dup_mut.lean" "$OUT/dup_mut.out" Specie.RefChainTx.f_outputs_distinct \
      "a transaction's output slots are DISTINCT" "$rc"
  fi
fi


python3 -I - "$TX" "$OUT/msg_mut_src.lean" <<'PYMS'
import sys
src = open(sys.argv[1]).read()
needle = "    (hmsg : Hm.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)"
assert src.count(needle) == 2, f"expected the agreement twice, found {src.count(needle)}"
open(sys.argv[2], 'w').write(src.replace(needle, "    (hmsg : Hm.txMessage = id)", 1))
PYMS
if [ $? != 0 ]; then
  bad "control msg_mut was not applied — the txMessage agreement did not match"
else
  mktx "$OUT/msg_mut_src.lean" "$OUT/msg_mut.lean" Specie.RefChainTx.authorized_of_witness
  runtx "$OUT/msg_mut.lean" "$OUT/msg_mut.out"
  rc=$?
  if [ "$rc" = 0 ] && ! grep -qiE 'error|sorryAx' "$OUT/msg_mut.out"; then
    bad "control msg_mut COMPILED — the txMessage agreement is decorative, so the placeholder is harmless"
  else
    judge msg_mut "$OUT/msg_mut.lean" "$OUT/msg_mut.out" Specie.RefChainTx.authorized_of_witness \
      "the adapter really needs txMessage to BE MsgLane's, so the identity placeholder is not harmless" "$rc"
  fi
fi

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the TRANSACTION family carries content, in all THREE versions. ValidTx is"
  note "                discharged over production\'s own reference 1-in/2-out spend, whose vsize IS"
  note "                VSIZE_REF so the realized fee is exactly the base fee, with FOURTEEN of its"
  note "                eighteen fields proved, four VACUOUS by .spend (the lock and register"
  note "                implications), and six parameter agreements plus two executed commitment"
  note "                comparisons as premises. The four BLOCK-level transaction fields — txs,"
  note "                no_reuse, no_double_write, inserts_empty — are discharged over a body"
  note "                carrying it. A BRIDGE LOCK and a BRIDGE REGISTER fire the remaining four"
  note "                fields, so no field of ValidTx is now vacuous across the family."
  note "                AUTHORIZATION IS NOT A PREMISE, in any of the three. H.txMessage is the"
  note "                protocol\'s Specie.Machines.MsgLane.txMessage, not the former id placeholder; the signature"
  note "                comes from production\'s own signer through lean_txsig_export.rs; and the"
  note "                circularity is broken by dig_ignores_sig — the digest does not read the"
  note "                signature, so the owner can be the witness\'s root without assuming it."
  note "                Each version has its OWN leaf, hence its OWN owner, because WOTS is"
  note "                ONE-TIME: three signatures over three digests at three roots, each compared"
  note "                against production limb by limb, with the two bridge folds (mint commitment,"
  note "                chain id) compared too."
  note "                WHAT CARRIES THE AUTHORIZATION IS EXECUTION, NOT THE KERNEL. The three"
  note "                validTx_*_signed statements are kernel-checked, but they are APPLIED to"
  note "                comparisons the Lean evaluator runs; the application typechecks, so a"
  note "                comparison cannot drift from the statement, and no closed kernel proof of"
  note "                the executed equalities is produced."
  note "                NOT CLAIMED: a ValidBlock instance containing a transaction. That needs an"
  note "                authenticated 129-block chain, because a coinbase matures 128 heights after"
  note "                it is deposited and nothing else puts a coin in the tree."
  [ -n "$EXPDIRTY" ] && note "                PROVENANCE: the spliced sources were NOT this clone's HEAD: $EXPDIRTY"
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
