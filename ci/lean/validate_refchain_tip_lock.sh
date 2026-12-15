#!/usr/bin/env bash
# Light validation lane for the bridge-lock tip: the `ValidBlock` instance at height 131.
# The tip is a v2 BRIDGE_LOCK over block 130's v3 BRIDGE_REGISTER output; the completeness theorem is
# applied at it. Heights 0..129 are byte-identical to the baseline chain.
# The lane also checks that decoded lock values and bridge roots equal the exporter's own record.
# The lane checks that the generated sources match their generators, that the spliced Lean run
# elaborates with no FAIL line, that the tip's fields and the composed run from genesis hold, and that
# the reject controls fail as they must.
# It runs no corruption controls that re-run the whole splice; the baseline tip lane has those.
# Its one control is on its checker: removing a required evidence line must turn it red.
set -uo pipefail
cd "$(dirname "$0")/../.."
R=$(pwd)

DATA="formal/instances/RefChainChain130.lean"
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
  "$DATA"
  formal/instances/RefChainChain.lean
  formal/instances/RefChainTxParse.lean
  formal/instances/RefChainTip.lean
  formal/instances/RefChainBlock129.lean
  formal/instances/RefChainUniform.lean
  formal/instances/RefChainJoin.lean
  formal/instances/RefChainPayloadBinds.lean
  formal/instances/RefChainCompleteTip.lean
)
F4_SOURCES=(
  formal/instances/RefChain131Lock.lean
  formal/instances/RefChainLock.lean
  formal/instances/RefChainBlock130Lock.lean
  formal/instances/RefChainTipLock.lean
  formal/instances/RefChainUniformLock.lean
  formal/instances/RefChainCompleteTipLock.lean
)
F3_INPUTS=(
  formal/instances/RefChain130Register.lean
  formal/instances/RefChainRegister.lean
  formal/instances/RefChainTipRegister.lean
  formal/instances/RefChainUniformRegister.lean
  ci/lean/refchain_tip_driver_register.lean
)
DRIVER="ci/lean/refchain_tip_driver_lock.lean"
FIXTURE="formal/kat/chain131_lock_vectors.json"
GENERATED=(prover/validity/tests/tier1_chain_lock_produce.rs formal/instances/RefChain131Lock.lean formal/instances/RefChainLock.lean
           formal/instances/RefChainBlock130Lock.lean formal/instances/RefChainTipLock.lean formal/instances/RefChainUniformLock.lean "$DRIVER" formal/instances/RefChainCompleteTipLock.lean
           "${F3_INPUTS[@]}")

COVERED=("${SOURCES[@]}" "${F4_SOURCES[@]}" "${F3_INPUTS[@]}" "$DRIVER" "$FIXTURE"
         formal/kat/chain130_vectors.json formal/kat/chain130_register_vectors.json formal/kat/txsig_vectors.json formal/Specie/Protocol/ValidBlock.lean
         formal/kat/gen_chain130.py formal/kat/gen_txsigkat.py ci/lean/gen_refchain_join.py
         ci/gen_chain_variant_register.py ci/gen_chain_variant_lock.py ci/gen_refchain_register.py ci/gen_refchain_driver_register.py ci/gen_refchain_complete_register.py
         ci/gen_refchain_lock.py ci/gen_refchain_driver_lock.py ci/gen_refchain_complete_lock.py ci/check_chain_fixture_prefix.py
         prover/validity/tests/joint_fixture_produce.rs prover/validity/tests/tier1_chain_produce.rs prover/validity/tests/tier1_chain_register_produce.rs
         prover/validity/tests/tier1_chain_lock_produce.rs
         ci/lean/kat_theorems.py ci/lean/validate_refchain_tip.sh
         ci/lean/validate_refchain_tip_lock.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_tip_lock.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_lock.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_tip_lock.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_REFCHAIN_OUT:-/tmp}"
OUT="$OUT_PARENT/refchaintipf4-$RUN_ID"
LOG="$OUT/lane.log"
LEAN_TIMEOUT="${REFCHAIN_TIP_LOCK_LEAN_TIMEOUT:-12000}"
ALLOWED_SET='propext Classical.choice Quot.sound'
AUDITED=(formal/instances/RefChainLock.lean formal/instances/RefChainBlock130Lock.lean formal/instances/RefChainTipLock.lean
         formal/instances/RefChainUniformLock.lean formal/instances/RefChainCompleteTipLock.lean)
EXPECTED_DEFS=(Specie.RefChainCompleteTipLock.completeness_131F4 Specie.RefChainCompleteTipLock.completeness_131F4_at)
AXIOMS_OF=()
for _f in "${AUDITED[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "validate_refchain_tip_lock.sh: kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && AXIOMS_OF+=("$_n"); done <<< "$_t"
done
AXIOMS_OF+=("${EXPECTED_DEFS[@]}")

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_tip_lock.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_tip_lock.sh: lake not on PATH" >&2; exit 2; }
[ -d "$R/formal/.lake/build/lib/lean/Specie" ] || { echo "validate_refchain_tip_lock.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_tip_lock.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"
note "rev=$(git rev-parse HEAD 2>/dev/null || echo UNKNOWN)  dirty=$(git status --porcelain 2>/dev/null | wc -l | tr -d ' ')"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") || { echo "validate_refchain_tip_lock.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/Specie corpus stamp: ${SRC:0:16}"
_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_tip_lock.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_tip_lock.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}"
[ -z "$EXPDIRTY" ] || note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_lock.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_tip_lock.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_tip_lock.sh: the covered sources are NOT the ones this run was asked to verify" >&2
    echo "  manifest ${EXP:0:16}, expected ${SPECIE_REFCHAIN_EXP_SHA:0:16}" >&2
    exit 2
  fi
  note "  ok    the covered sources ARE the ones this run was asked to verify (${EXP:0:16})"
fi

_bl=$(sed -n '/^SOURCES=(/,/^)/p' ci/lean/validate_refchain_tip.sh)
_me=$(sed -n '/^SOURCES=(/,/^)/p' "$0")
if [ -n "$_bl" ] && [ "$_bl" = "$_me" ] && grep -qF 'DATA="${REFCHAIN_TIP_DATA:-formal/instances/RefChainChain130.lean}"' ci/lean/validate_refchain_tip.sh; then
  note "  ok    the spliced baseline sources are the baseline tip lane's SOURCES, in order"
else
  bad "the spliced baseline sources differ from the baseline tip lane's SOURCES"
fi

have=$(sha256sum "$FIXTURE" | cut -d' ' -f1)
want="${SPECIE_REFCHAIN_LOCK_DATA_SHA:-}"
if [ -z "$want" ] && git -C "$R" rev-parse --git-dir >/dev/null 2>&1; then
  want=$(git -C "$R" show "HEAD:$FIXTURE" 2>/dev/null | sha256sum | cut -d' ' -f1)
fi
if [ -z "$want" ]; then bad "cannot establish the expected digest for $FIXTURE: not a git checkout and SPECIE_REFCHAIN_LOCK_DATA_SHA unset"
elif [ "$have" != "$want" ]; then bad "$FIXTURE is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
else note "  ok    F4 fixture digest matches the committed exporter output (${have:0:16})"; fi

for _base in formal/kat/chain130_vectors.json formal/kat/chain130_register_vectors.json; do
  if python3 -I ci/check_chain_fixture_prefix.py --baseline "$_base" --candidate "$FIXTURE" --diverges-at 130 > "$OUT/prefix.$(basename "$_base").out" 2>&1; then
    note "  ok    prefix differential vs $(basename "$_base"): heights 0..129 identical, 130 the first that differs"
  else
    bad "the prefix differential vs $_base failed"; sed -n '1,12p' "$OUT/prefix.$(basename "$_base").out" | tee -a "$LOG"
  fi
done

FR="$OUT/fresh"
mkdir -p "$FR/formal" "$FR/ci" "$FR/prover/validity/tests"
cp -r formal/instances formal/kat "$FR/formal/" && cp -r ci/lean "$FR/ci/" && cp ci/*.py "$FR/ci/" \
  && cp prover/validity/tests/tier1_chain_produce.rs prover/validity/tests/tier1_chain_register_produce.rs "$FR/prover/validity/tests/" || { bad "could not stage the scratch root"; }
gen_ok=1
for g in ci/gen_chain_variant_lock.py ci/gen_refchain_register.py ci/gen_refchain_driver_register.py ci/gen_refchain_lock.py ci/gen_refchain_complete_lock.py ci/gen_refchain_driver_lock.py; do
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
SPL="$OUT/tipf4.lean"
out="$SPL"
first=1
for f in "${SOURCES[@]}" "${F4_SOURCES[@]}"; do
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
( cd "$R/formal" && FULL_SWEEP=1 stdbuf -oL timeout "$LEAN_TIMEOUT" lake env lean --tstack=8388608 --run "$SPL" ) > "$OUT/main.out" 2>&1
MAIN_EXIT=$?
note "  [time] main run: $(( $(date +%s) - T0 ))s  lean exit=$MAIN_EXIT"
[ "$MAIN_EXIT" = 0 ] || bad "the main run did not exit 0 (see $OUT/main.out)"
grep -E ' error|error:' "$OUT/main.out" | head -5 | tee -a "$LOG" | grep -q . && bad "the main run reported an elaboration error"
grep -n 'FAIL' "$OUT/main.out" | head -5 | tee -a "$LOG" | grep -q . && bad "the main run printed a FAIL line"

NEEDLES=(
  "valid_block_130 APPLIED" "valid_block_131 APPLIED" "chained_130 APPLIED" "chained_131 APPLIED" "chained_to_129 APPLIED" "chained_to_tip APPLIED"
  "tip_input_commit_ne_zero APPLIED" "completeness_131F4 APPLIED"
  "tip_cb_leaves" "tip_ring_root APPLIED" "tip_txs_of_facts APPLIED" "tip_pow APPLIED" "tip_bridge_root APPLIED" "tip_bridge APPLIED" "tip_parent_bridge APPLIED"
  "tip_next_state APPLIED" "tip_state_root APPLIED" "tip_opTable_fold APPLIED" "tip_execution_root APPLIED"
  "tip_txs_of_facts APPLIED (131)" "tip_bridge APPLIED (131)" "tip_bridge_root APPLIED (131)" "tip_opTable_fold APPLIED (131)" "tip_execution_root APPLIED (131)"
  "tip_next_state APPLIED (131)" "tip_state_root APPLIED (131)" "tip_pow APPLIED (131)"
)
TRUE_STEPS=(
  "tipRegB: the registration is a RegisterStepP (the one executed Boolean Specie.Protocol.ValidBlock.bridge rests on)"
  "the decoded chain id IS the Array fold of the decoded params"
  "the decoded chain id == the exporter's chain_id"
  "the decoded params == the exporter's five registration words"
  "the registry root after (Array) limbs == the exporter's registry_root_after"
  "the bridge-op digest (Array) limbs == the exporter's bridge_op_digest"
  "the post-registration bridge root (Array) limbs == the exporter's bridge_root_after"
  "the post-registration bridge root == header 130's bridgeRoot"
  "discrimination: the post-registration bridge root != the genesis bridge root"
  "the empty bridge's root (Array) == header 129's bridgeRoot"
  "the empty bridge's root limbs == the exporter's bridge_root_before"
  "the sentinel registry root limbs == the exporter's registry_root_before"
  "the nullifier root limbs == the exporter's nullifier_root"
  "REJECTS a registration whose spliced anchor is not the params' (RegisterStepP's Boolean goes false)"
  "REJECTS the unchanged genesis bridge root as header 130's field"
  "REJECTS a chain id that is not the Array fold of the params"
  "the decoded lock chain_id == the exporter's lock chain_id"
  "the decoded lock opening (dest, nonce, mint_selector) == the exporter's"
  "the decoded a_lock == the exporter's a_lock"
  "the decoded mint commitment == the exporter's mint_commitment (Array limbs)"
  "the decoded lock's input (slot, amount) == the exporter's"
  "the decoded lock's change output (slot, amount, owner, salt) == the exporter's"
  "the decoded lock's fee ceiling and expiry == the exporter's"
  "the registry root BEFORE the lock (block 130's registration, Array) limbs == the exporter's lock registry_root_before"
  "the registry root AFTER the lock (Array) limbs == the exporter's lock registry_root_after"
  "the nullifier root (unchanged by a lock) limbs == the exporter's lock nullifier_root"
  "the lock's bridge-op digest (the op-3 leaf, Array) limbs == the exporter's lock bridge_op_digest"
  "the bridge root BEFORE the lock (Array) limbs == the exporter's lock bridge_root_before"
  "the bridge root AFTER the lock (Array) limbs == the exporter's lock bridge_root_after"
  "the reserve rose by exactly a_lock (exporter: reserve_after - reserve_before == the decoded a_lock)"
  "the registered chain's entry carries reserve 0 before and a_lock after (slot 1 of the two occupancies)"
  "the lock's chain id is the registered chain id of block 130 (the one block 130's params fold to)"
  "the post-lock bridge root == header 131's bridgeRoot"
  "the bridge root moved: header 131's bridgeRoot != header 130's"
  "the post-lock state root == header 131's stateRoot"
  "the op fold (matured, delete, insert, op-3 lock leaf) == header 131's executionRoot"
  "the post-lock ring root == header 131's ringRoot"
  "REJECTS a lock whose chain id is perturbed (the chain is then not registered: the LockStep Boolean goes false)"
  "REJECTS a lock credited with a perturbed amount (a + 1 against the registry the exporter recorded: the LockStep Boolean goes false)"
  "REJECTS a lock against an UNREGISTERED chain (the registry BEFORE block 130's registration: the LockStep Boolean goes false)"
  "REJECTS a perturbed lock amount in header 131's bridgeRoot (the registry and the digest recomputed at a + 1 do not give the header's field)"
  "REJECTS the unchanged block-130 bridge root as header 131's bridgeRoot"
  "REJECTS a perturbed lock amount in the op table (the op-3 leaf at a + 1 does not give header 131's executionRoot)"
  "REJECTS a mint commitment that is not the Array evaluation of the opening (lock_chain's equality)"
  "REJECTS a lock amount below MIN_LOCK_AMOUNT"
  "REJECTS a lock amount above A_MAX"
  "accepts a lock amount of exactly MIN_LOCK_AMOUNT (21,084 units)"
  "REJECTS a non-canonical mint selector (the opening's scalar must be < p)"
  "the mint commitment is not the sentinel (Array: its 48 bytes are not all zero)"
  "the witness's words ARE the Array digest over the REAL lock (the signed message binds chain_id, mint commitment and a_lock)"
  "REJECTS a perturbed lock chain id in the SIGNED message (the digest over a different chain id is not the witness's words)"
  "REJECTS a perturbed lock amount in the SIGNED message (the digest over a + 1 is not the witness's words)"
  "REJECTS a perturbed mint commitment in the SIGNED message (the digest over another commitment is not the witness's words)"
  "completeFacts131F4 (the facts completeness_131F4 assumes about the decoded blocks)"
  "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"
  "ringAt131_eq_nextB (the recursive ring at 131 IS block 130's tipRingNext, all 128 slots)"
  "completeFacts131F4 REJECTS an expiry past 2^32-1"
  "completeFacts131F4 REJECTS a matured slot past 2^30"
  "completeFacts131F4 REJECTS a non-canonical input owner"
  "completeFacts131F4 REJECTS a non-canonical matured word"
  "completeFacts131F4 REJECTS a non-canonical signature word"
  "completeFacts131F4 REJECTS a non-canonical lock chain id (BC.tlock's chain-id conjunct)"
  "completeFacts131F4 REJECTS a non-canonical lock destination word"
  "completeFacts131F4 REJECTS a non-canonical block-130 matured word (the state entering 131 must be canonical)"
)
missing_evidence() {
  local f="$1" n=0 d
  for d in "${NEEDLES[@]}"; do grep -qF -- "$d" "$f" || { echo "missing: $d"; n=$((n + 1)); }; done
  for d in "${TRUE_STEPS[@]}"; do grep -F -- "done  $d" "$f" | grep -q -- '-> true' || { echo "not true: $d"; n=$((n + 1)); }; done
  return $n
}
miss=$(missing_evidence "$OUT/main.out"); mrc=$?
if [ "$mrc" = 0 ]; then note "  ok    all $(( ${#NEEDLES[@]} + ${#TRUE_STEPS[@]} )) required evidence lines present, the executed steps all true"
else bad "$mrc required evidence line(s) absent or false:"; printf '%s\n' "$miss" | tee -a "$LOG"; fi
okc=$(grep -c '^  ok ' "$OUT/main.out")
[ "$okc" -ge 35 ] && note "  ok    $okc ok-lines (floor 35)" || bad "only $okc ok-lines (floor 35)"

grep -vF "completeness_131F4 APPLIED" "$OUT/main.out" > "$OUT/doctored.out"
cmiss=$(missing_evidence "$OUT/doctored.out"); crc=$?
if [ "$crc" != 0 ] && printf '%s\n' "$cmiss" | grep -qF "missing: completeness_131F4 APPLIED"; then
  note "  ok    control: the evidence check goes red, naming the line, when completeness_131F4 APPLIED is removed"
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
grep -q 'sorryAx' "$OUT/main.out" && bad "sorryAx appears in the run's output"
[ "$fail" = 0 ] && note "  ok    ${#AXIOMS_OF[@]} theorems audited, each on the standard axioms only"

note "----"
if [ $fail -eq 0 ]; then
  note "VERDICT: GREEN — the F4 lock tip over a live parent: generated sources fresh, block 130 and the tip as ValidBlock and Chained steps, the composed run genesis-to-tip (132 blocks),"
  note "                the decoded lock against the exporter's record, the lock-tail REJECTS controls, completeness_131F4 applied to executed facts, standard axioms only. The baseline's claims about"
  note "                heights 0..129 and its corruption controls are the baseline tip lane's."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
