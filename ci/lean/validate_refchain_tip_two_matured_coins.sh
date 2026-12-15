#!/usr/bin/env bash
# Validation lane for the reference-chain tip at height 130 over a chain whose block 2 pays two
# coinbase outputs, so the tip matures two coins at once; it also checks the completeness theorem.
# Because the chain prefix differs from the baseline, the chain-dependent baseline files (data,
# chain wrapper, tip, height 129, uniform run, completeness) are replaced by two-matured-coin
# twins; every other baseline source is spliced verbatim and the lane asserts that mechanically.
# It checks regenerated sources byte for byte, no FAIL line, the ValidBlock fields at heights 129
# and 130, the composed run from genesis, the decoded coinbase outputs and ring slot contents,
# the REJECTS controls, and that the theorems use only the three standard axioms.
# It is a light lane: no whole-splice corruption controls. Cost: one Lean run, FULL_SWEEP=1.
set -uo pipefail
cd "$(dirname "$0")/../.."
R=$(pwd)

DATA="formal/instances/RefChain130TwoMaturedCoins.lean"
SOURCES=(
  formal/instances/RefChainRingPre.lean
  formal/kat/PermEval.lean
  formal/kat/DigEval.lean
  formal/kat/PowEval.lean
  formal/kat/BridgeEval.lean
  formal/kat/SigEval.lean
  formal/instances/RefChainChainFixture.lean
  formal/instances/RefChainNative.lean
  formal/instances/RefChainPrim.lean
  formal/instances/RefChainFields.lean
  formal/instances/RefChainDecode.lean
  formal/instances/RefChainRingTwin.lean
  formal/instances/RefChainTxSigData.lean
  formal/instances/RefChainTx.lean
  formal/instances/RefChain130TwoMaturedCoins.lean
  formal/instances/RefChainTwoMaturedCoins.lean
  formal/instances/RefChainTxParse.lean
  formal/instances/RefChainTipTwoMaturedCoins.lean
  formal/instances/RefChainBlock129TwoMaturedCoins.lean
  formal/instances/RefChainUniformTwoMaturedCoins.lean
  formal/instances/RefChainPayloadBinds.lean
  formal/instances/RefChainCompleteTipTwoMaturedCoins.lean
)
DRIVER="ci/lean/refchain_tip_driver_two_matured_coins.lean"
FIXTURE="formal/kat/chain130_two_matured_coins_vectors.json"
GENERATED=(prover/validity/tests/tier1_chain_two_matured_coins_produce.rs formal/instances/RefChain130TwoMaturedCoins.lean formal/instances/RefChainTwoMaturedCoins.lean
           formal/instances/RefChainTipTwoMaturedCoins.lean formal/instances/RefChainBlock129TwoMaturedCoins.lean formal/instances/RefChainUniformTwoMaturedCoins.lean "$DRIVER"
           formal/instances/RefChainCompleteTipTwoMaturedCoins.lean)

COVERED=("${SOURCES[@]}" "$DRIVER" "$FIXTURE"
         formal/kat/chain130_vectors.json formal/kat/txsig_vectors.json formal/Specie/Protocol/ValidBlock.lean
         formal/kat/gen_chain130.py formal/kat/gen_txsigkat.py
         ci/gen_chain_variant_two_matured_coins.py ci/gen_refchain_two_matured_coins.py ci/gen_refchain_driver_two_matured_coins.py ci/gen_refchain_complete_two_matured_coins.py ci/check_chain_fixture_prefix.py
         prover/validity/tests/joint_fixture_produce.rs prover/validity/tests/tier1_chain_produce.rs prover/validity/tests/tier1_chain_two_matured_coins_produce.rs
         ci/lean/kat_theorems.py ci/lean/validate_refchain_tip.sh
         ci/lean/validate_refchain_tip_two_matured_coins.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_tip_two_matured_coins.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_two_matured_coins.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_tip_two_matured_coins.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_REFCHAIN_OUT:-/tmp}"
OUT="$OUT_PARENT/refchaintipf6-$RUN_ID"
LOG="$OUT/lane.log"
LEAN_TIMEOUT="${REFCHAIN_TIP_TWO_MATURED_COINS_LEAN_TIMEOUT:-12000}"
ALLOWED_SET='propext Classical.choice Quot.sound'
AUDITED=(formal/instances/RefChainTwoMaturedCoins.lean formal/instances/RefChainTipTwoMaturedCoins.lean formal/instances/RefChainBlock129TwoMaturedCoins.lean
         formal/instances/RefChainUniformTwoMaturedCoins.lean formal/instances/RefChainCompleteTipTwoMaturedCoins.lean)
EXPECTED_DEFS=(Specie.RefChainCompleteTipTwoMaturedCoins.completeness_130F6 Specie.RefChainCompleteTipTwoMaturedCoins.completeness_130F6_at Specie.RefChainCompleteTipTwoMaturedCoins.chain_complete_130F6)
AXIOMS_OF=()
for _f in "${AUDITED[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "validate_refchain_tip_two_matured_coins.sh: kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && AXIOMS_OF+=("$_n"); done <<< "$_t"
done
AXIOMS_OF+=("${EXPECTED_DEFS[@]}")

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_tip_two_matured_coins.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_tip_two_matured_coins.sh: lake not on PATH" >&2; exit 2; }
[ -d "$R/formal/.lake/build/lib/lean/Specie" ] || { echo "validate_refchain_tip_two_matured_coins.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_tip_two_matured_coins.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"
note "rev=$(git rev-parse HEAD 2>/dev/null || echo UNKNOWN)  dirty=$(git status --porcelain 2>/dev/null | wc -l | tr -d ' ')"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") || { echo "validate_refchain_tip_two_matured_coins.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/Specie corpus stamp: ${SRC:0:16}"
_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_tip_two_matured_coins.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_tip_two_matured_coins.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}"
[ -z "$EXPDIRTY" ] || note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_two_matured_coins.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_tip_two_matured_coins.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_tip_two_matured_coins.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

_bl=$(sed -n '/^SOURCES=(/,/^)/p' ci/lean/validate_refchain_tip.sh \
  | sed -e 's|"\$DATA"|formal/instances/RefChain130TwoMaturedCoins.lean|' -e 's|/RefChainChain\.lean|/RefChainTwoMaturedCoins.lean|' -e 's|/RefChainTip\.lean|/RefChainTipTwoMaturedCoins.lean|' \
        -e 's|/RefChainBlock129\.lean|/RefChainBlock129TwoMaturedCoins.lean|' -e 's|/RefChainUniform\.lean|/RefChainUniformTwoMaturedCoins.lean|' -e 's|/RefChainCompleteTip\.lean|/RefChainCompleteTipTwoMaturedCoins.lean|' \
        -e '/\/RefChainJoin\.lean/d')
_me=$(sed -n '/^SOURCES=(/,/^)/p' "$0")
if [ -n "$_bl" ] && [ "$_bl" = "$_me" ] && grep -qE '^DATA="\$\{REFCHAIN_TIP_DATA:-formal/instances/RefChainChain130\.lean\}"' ci/lean/validate_refchain_tip.sh; then
  note "  ok    the spliced sources are the baseline tip lane's SOURCES, in order, with RefChainChain130/RefChainChain/RefChainTip/RefChainBlock129/RefChainUniform/RefChainCompleteTip replaced by their twins and RefChainJoin not spliced (RefChainPayloadBinds spliced: the hcr form needs it)"
else
  bad "the spliced sources are not the baseline tip lane's SOURCES with exactly those six replacements"
fi

chk_digest() {
  local have want="$2"
  have=$(sha256sum "$1" | cut -d' ' -f1)
  if [ -z "$want" ] && git -C "$R" rev-parse --git-dir >/dev/null 2>&1; then
    want=$(git -C "$R" show "HEAD:$1" 2>/dev/null | sha256sum | cut -d' ' -f1)
  fi
  if [ -z "$want" ]; then bad "cannot establish the expected digest for $1: not a git checkout and the override is unset"
  elif [ "$have" != "$want" ]; then bad "$1 is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
  else note "  ok    $3 digest matches the committed exporter output (${have:0:16})"; fi
}
chk_digest "$FIXTURE" "${SPECIE_REFCHAIN_TWO_MATURED_COINS_DATA_SHA:-}" "this fixture"
chk_digest formal/kat/chain130_vectors.json "${SPECIE_REFCHAIN_BASE_DATA_SHA:-}" "baseline fixture"

if python3 -I ci/check_chain_fixture_prefix.py --baseline formal/kat/chain130_vectors.json --candidate "$FIXTURE" --diverges-at 2 > "$OUT/prefix.out" 2>&1; then
  note "  ok    prefix differential: blocks 0 and 1 identical to the baseline, block 2 the first that differs"
else
  bad "the prefix differential failed"; sed -n '1,12p' "$OUT/prefix.out" | tee -a "$LOG"
fi

FR="$OUT/fresh"
mkdir -p "$FR/formal" "$FR/ci" "$FR/prover/validity/tests"
cp -r formal/instances formal/kat "$FR/formal/" && cp -r ci/lean "$FR/ci/" && cp ci/*.py "$FR/ci/" \
  && cp prover/validity/tests/tier1_chain_produce.rs "$FR/prover/validity/tests/" || { bad "could not stage the scratch root"; }
gen_ok=1
for g in ci/gen_chain_variant_two_matured_coins.py ci/gen_refchain_two_matured_coins.py ci/gen_refchain_driver_two_matured_coins.py ci/gen_refchain_complete_two_matured_coins.py; do
  python3 -I "$g" "$FR" > "$OUT/gen.$(basename "$g").out" 2>&1 || { bad "$g failed in the scratch root"; gen_ok=0; }
done
if [ "$gen_ok" = 1 ]; then
  stale=""
  for f in "${GENERATED[@]}"; do cmp -s "$f" "$FR/$f" || stale="$stale $f"; done
  if [ -z "$stale" ]; then note "  ok    all ${#GENERATED[@]} generated files equal their generators' output from the baseline sources"
  else bad "STALE (differ from their generators' output):$stale"; fi
fi

strip() { sed '/^import /d; /^set_option /d' "$1"; }
nomain() { sed -e '\|^/-- `--run` looks for `main` at the ROOT namespace -/$|d' -e '/^def main : IO Unit :=/d'; }
SPLICE_NOMAIN=(formal/instances/RefChainRingTwin.lean formal/instances/RefChainTx.lean)
SPL="$OUT/tipf6.lean"
out="$SPL"
first=1
for f in "${SOURCES[@]}"; do
  if [ "$first" = 1 ]; then
    cat "$f" > "$out"
    sed -i '1i import Specie.Machines.AuthPathFold\nimport Specie.Machines.DigitExtraction\nimport Specie.Machines.MsgConnection\nimport Specie.Block.NativeBlock\nimport Specie.Machines.WorkSpec\nimport Specie.Machines.ChainHistory\nimport Specie.Block.AggTipJoin\nimport Specie.Block.NativeReconstructed\nimport Specie.Machines.MaturedRest\nimport Specie.Block.GatedDecode\nimport Specie.Block.ChainComplete\nimport Specie.Block.ClassComplete\nimport Specie.Block.PayloadRootBindsOfCR' "$out"
    first=0
  elif printf '%s\n' "${SPLICE_NOMAIN[@]}" | grep -qxF -- "$f"; then strip "$f" | nomain >> "$SPL"
  else strip "$f" >> "$SPL"; fi
done
cat "$DRIVER" >> "$SPL"
for n in "${AXIOMS_OF[@]}"; do echo "#print axioms $n" >> "$SPL"; done
note "--- splice: $(wc -l < "$SPL") lines; running Lean with the composed run ON (FULL_SWEEP=1), timeout ${LEAN_TIMEOUT}s ---"
T0=$(date +%s)
( cd "$R/formal" && FULL_SWEEP=1 stdbuf -oL timeout "$LEAN_TIMEOUT" lake env lean --tstack=8388608 --run "$SPL" ) > "$OUT/main.out" 2> "$OUT/main.err"
MAIN_EXIT=$?
cat "$OUT/main.out" "$OUT/main.err" > "$OUT/all.out"
note "  [time] main run: $(( $(date +%s) - T0 ))s  lean exit=$MAIN_EXIT"
[ "$MAIN_EXIT" = 0 ] || bad "the main run did not exit 0 (see $OUT/main.out and $OUT/main.err)"
grep -E ' error|error:' "$OUT/all.out" | head -5 | tee -a "$LOG" | grep -q . && bad "the main run reported an elaboration error"
grep -n 'FAIL' "$OUT/all.out" | head -5 | tee -a "$LOG" | grep -q . && bad "the main run printed a FAIL line"

NEEDLES=(
  "tip_parent_ring APPLIED" "tip_parent_state APPLIED" "tip_payload APPLIED" "tip_parses APPLIED" "tip_matured_from_ring APPLIED" "tip_cb_count APPLIED"
  "tip_parent_body APPLIED" "tip_parent_parses APPLIED" "tip_cb_leaves APPLIED" "tip_ring_step APPLIED" "tip_ring_root APPLIED" "inputs_exist and outputs_nonzero APPLIED"
  "tip_txs_of_facts APPLIED" "tip_pow APPLIED" "tip_bridge_root APPLIED" "tip_parent_bridge APPLIED" "tip_bridge APPLIED" "tip_next_state APPLIED"
  "tip_state_root APPLIED" "tip_opTable_fold APPLIED -- the table IS the five leaves" "tip_execution_root APPLIED" "height: kernel-proved" "tip_cb_salt: by construction"
  "time: Specie.Protocol.ValidBlock.time holds (executed)" "the three RELEASE fields are VACUOUS"
  "p129_prev APPLIED" "chain129_of_chainOkB APPLIED" "covered129: kernel-proved" "pow_of_powOkBAt APPLIED" "p129_parent_state APPLIED" "p129_parent_ring APPLIED"
  "p129_parent_bridge APPLIED" "bridgeRoot_at 129 APPLIED" "p129_bridge APPLIED" "p129_parent_body APPLIED" "p129_parent_parses APPLIED" "p129_payload APPLIED"
  "p129_parses APPLIED" "p129_cb_salt APPLIED" "p129_cb_count APPLIED" "p129_cb_leaves APPLIED" "p129_ring APPLIED" "p129_ring_root APPLIED"
  "p129_matured_from_ring APPLIED" "p129_state_root APPLIED" "p129_next_state APPLIED" "p129_execution_root APPLIED" "p129_tx_fields_vacuous APPLIED"
  "p129_release_fields_vacuous APPLIED" "p129_opTable_fold APPLIED"
  "valid_block_129 APPLIED" "chained_129 APPLIED" "valid_block_130 APPLIED" "chained_130 APPLIED" "tip_input_commit_ne_zero APPLIED"
  "tip_entering_state_is_derived APPLIED" "chained_to_129 APPLIED" "chained_to_tip APPLIED" "completeness_130F6 APPLIED"
)
TRUE_STEPS=(
  "completeFacts130F6 (the facts completeness_130F6 assumes about the decoded tip)"
  "coinsCheckB (heights 1..129: the coinbase count is the pushed count, TWO at block 2, each push is the exported commitment, each coin is canonical)"
  "completeFacts130F6 REJECTS an expiry past 2^32-1"
  "completeFacts130F6 REJECTS a matured slot past 2^30"
  "completeFacts130F6 REJECTS a non-canonical input owner"
  "completeFacts130F6 REJECTS a non-canonical matured word"
  "completeFacts130F6 REJECTS a non-canonical signature word"
  "completeFacts130F6 REJECTS a second matured slot past 2^30"
  "completeFacts130F6 REJECTS a non-canonical second matured word"
  "state_root REJECTS the first matured coin written twice (the second matured coin is not the first)"
  "state_root REJECTS a perturbed second matured slot"
  "execution_root REJECTS the two matured inserts in the opposite order"
  "execution_root REJECTS a second matured commitment replaced by ZERO"
  "facts129 (the whole decidable bundle at 129)"
  "facts130 (the header/body bundle at the tip)"
  "txFacts130 (the nine facts about the ONE transaction)"
  "ringAt129_eq_ring129B (the recursive ring at 129"
  "slotsOkB (slot 1 is written at height 1 and at no height 2..128)"
  "the minted amount == the amount the tip's input claims"
  "the 129 body matures exactly the tip's entering pair"
  "ring root == header 129's ringRoot"
  "state root == header 129's stateRoot"
  "state_root == header 130's stateRoot"
  "execution_root == header 130's executionRoot (ZERO before the re-mine)"
  "tipRingNextRootA == header 130's ringRoot"
  "tipStateNextRootA == header 130's stateRoot"
  "tipExecA == header 130's executionRoot"
  "powOkB (the tip's own work against its own target)"
  "powOkBAt 129"
  "st129RootA == header 128's stateRoot"
  "ring129RootA == header 128's ringRoot"
  "tipStateRootA == header 129's stateRoot"
  "tipRingRootA == header 129's ringRoot"
  "exec129A == header 129's executionRoot"
  "bridgeRootA == header 129's bridgeRoot"
  "execution_root at 129 == header 129's field (ZERO before the re-mine)"
  "the empty bridge's root (Array) == header 130's bridgeRoot"
  "discrimination: an all-ZERO 348-byte preimage does NOT meet that target"
  "discrimination: the post root ≠ the ENTERING root"
  "discrimination: the tip's op fold ≠ the EMPTY table's ZERO"
  "discrimination: ring root ≠ state root"
  "discrimination: ring root ≠ the EMPTY depth-7 root"
  "discrimination: state root ≠ the EMPTY depth-30 root"
  "block 2 decodes to TWO coinbase outputs, nothing matured, no transactions"
  "block 2's decoded outputs == the exporter's cb2 record (amounts and owners, both outputs)"
  "the amounts split the emission: the two outputs sum to the emission of height 2 (cb_emission at block 2)"
  "the Array-evaluated coinbase salts of block 2's two outputs (indices 0 and 1) == the exporter's"
  "cb_leaves at block 2: BOTH coinbase commitments are non-ZERO"
  "block 2's two Array-computed commitments ARE the pushed ones (ringPushMatchesAt 2)"
  "the ring's pushed list at block 2 is [first, second] and IS the ring entering the tip's slot 2"
  "discrimination: the two pushed commitments differ, and their swap is NOT the exported slot 2"
  "the tip matures TWO coins and the ring's pop at 130 is those two commitments"
  "the tip's two matured commitments ARE block 2's two coinbase commitments, in order"
  "the tip's two matured commitments are the exporter's block-2 commitments (limbs)"
  "discrimination: the two matured SLOTS are distinct and the two matured commitments are distinct"
)
STEPPED2=(version difficulty base_fee cb_amounts cb_emission size capacity no_reuse no_double_write inserts_empty)
STEPPED1=(time)
missing_evidence() {
  local f="$1" n=0 d c
  for d in "${NEEDLES[@]}"; do grep -qF -- "$d" "$f" || { echo "missing: $d"; n=$((n + 1)); }; done
  for d in "${TRUE_STEPS[@]}"; do grep -F -- "done  $d" "$f" | grep -q -- '-> true' || { echo "not true: $d"; n=$((n + 1)); }; done
  for d in "${STEPPED2[@]}"; do
    c=$(grep -E "^  done  ${d}[ (]" "$f" | grep -c -- '-> true')
    [ "$c" -ge 2 ] || { echo "not true twice (tip and 129): $d (found $c)"; n=$((n + 1)); }
  done
  for d in "${STEPPED1[@]}"; do
    c=$(grep -E "^  done  ${d}[ (]" "$f" | grep -c -- '-> true')
    [ "$c" -ge 1 ] || { echo "not true: $d"; n=$((n + 1)); }
  done
  return $n
}
miss=$(missing_evidence "$OUT/all.out"); mrc=$?
if [ "$mrc" = 0 ]; then note "  ok    all $(( ${#NEEDLES[@]} + ${#TRUE_STEPS[@]} + ${#STEPPED2[@]} + ${#STEPPED1[@]} )) required evidence lines present, the executed steps all true"
else bad "$mrc required evidence line(s) absent or false:"; printf '%s\n' "$miss" | tee -a "$LOG"; fi
okc=$(grep -c '^  ok ' "$OUT/all.out")
[ "$okc" -ge 53 ] && note "  ok    $okc ok-lines (floor 53)" || bad "only $okc ok-lines (floor 53)"

grep -vF "completeness_130F6 APPLIED" "$OUT/all.out" > "$OUT/doctored.out"
cmiss=$(missing_evidence "$OUT/doctored.out"); crc=$?
if [ "$crc" != 0 ] && printf '%s\n' "$cmiss" | grep -qF "missing: completeness_130F6 APPLIED"; then
  note "  ok    control: the evidence check goes red, naming the line, when completeness_130F6 APPLIED is removed"
else bad "control: the evidence check did NOT go red when the completeness line was removed"; fi

for n in "${AXIOMS_OF[@]}"; do
  if grep -qF "'$n' does not depend on any axioms" "$OUT/main.out"; then continue; fi
  line=$(grep -F "'$n' depends on axioms:" "$OUT/main.out" | head -1)
  if [ -z "$line" ]; then bad "the axiom report never mentions $n"; continue; fi
  got="${line#*depends on axioms: }"; got="${got#[}"; got="${got%]}"
  IFS=',' read -r -a axs <<< "$got"
  for ax in "${axs[@]}"; do
    ax="$(printf '%s' "$ax" | tr -d '[:space:]')"; [ -z "$ax" ] && continue
    case " $ALLOWED_SET " in *" $ax "*) ;; *) bad "axiom outside the allowed three ($ax): $line" ;; esac
  done
done
grep -q 'sorryAx' "$OUT/all.out" && bad "sorryAx appears in the run's output"
[ "$fail" = 0 ] && note "  ok    ${#AXIOMS_OF[@]} theorems audited, each on the standard axioms only"

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the chain (block 2 pays two coinbase outputs): generated sources fresh, every ValidBlock field at 129 and at the tip, both structures and their Chained steps,"
  note "                the composed run genesis-to-tip, block 2's split and the tip's two matured coins identified, completeness_130F6 applied to executed facts with its REJECTS"
  note "                controls, standard axioms only. The baseline's claims about its own chain and its corruption controls are the baseline tip lane's."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
