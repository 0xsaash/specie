#!/usr/bin/env bash
# Light validation lane for the bridge-release tip: the `ValidBlock` instance at height 132.
# The tip is one op-4 BRIDGE_RELEASE over block 131's v2 BRIDGE_LOCK of block 130's v3 BRIDGE_REGISTER
# output, which carries the real wrap-VK commitment. The completeness theorem is applied at it.
# The lane also checks that decoded release values and bridge roots equal the exporter's own record.
# Not claimed: that the production release verifier accepts the release. `ReleaseAccepted` is an
# abstract parameter here, and that result belongs to the Rust side.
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
F5_SOURCES=(
  formal/instances/RefChain132Release.lean
  formal/instances/RefChainRelease.lean
  formal/instances/RefChainBlock130Release.lean
  formal/instances/RefChainBlock131Release.lean
  formal/instances/RefChainReleaseParse.lean
  formal/instances/RefChainTipRelease.lean
  formal/instances/RefChainUniformRelease.lean
  formal/instances/RefChainCompleteTipRelease.lean
  formal/instances/RefChainRelease132Accept.lean
)
F4_INPUTS=(
  formal/instances/RefChainTipRegister.lean
  formal/instances/RefChainTipLock.lean
  formal/instances/RefChainUniformLock.lean
  ci/lean/refchain_tip_driver_lock.lean
)
DRIVER="ci/lean/refchain_tip_driver_release.lean"
FIXTURE="formal/kat/chain132_release_vectors.json"
GENERATED=(formal/instances/RefChain132Release.lean formal/instances/RefChainRelease.lean formal/instances/RefChainBlock130Release.lean formal/instances/RefChainBlock131Release.lean
           formal/instances/RefChainTipRelease.lean formal/instances/RefChainUniformRelease.lean "$DRIVER" formal/instances/RefChainCompleteTipRelease.lean)

COVERED=("${SOURCES[@]}" "${F5_SOURCES[@]}" "${F4_INPUTS[@]}" "$DRIVER" "$FIXTURE"
         formal/kat/chain130_vectors.json formal/kat/chain130_register_vectors.json formal/kat/chain131_lock_vectors.json formal/kat/txsig_vectors.json
         formal/Specie/Protocol/ValidBlock.lean formal/kat/gen_chain130.py formal/kat/gen_txsigkat.py ci/lean/gen_refchain_join.py
         ci/gen_chain_variant_release.py ci/gen_refchain_release.py ci/gen_refchain_release_tip.txt ci/gen_refchain_release_c132.txt ci/gen_refchain_driver_release.py ci/gen_refchain_complete_release.py ci/gen_refchain_complete_release.txt
         ci/gen_refchain_lock.py ci/gen_refchain_driver_lock.py ci/gen_refchain_register.py ci/check_chain_fixture_prefix.py
         prover/fold/specie-fold/tests/tier1_chain_release_produce.rs
         ci/lean/kat_theorems.py ci/lean/validate_refchain_tip.sh
         ci/lean/validate_refchain_tip_release.sh ci/lean/source_manifest.sh ci/lean/corpus_stamp.sh)

if [ "${1:-}" = "--print-manifest" ]; then
  _pmraw=$(bash "$(dirname "$0")/source_manifest.sh" --stamp-only "${COVERED[@]}") \
    || { echo "validate_refchain_tip_release.sh: the covered-source manifest failed" >&2; exit 2; }
  _pm=$(printf '%s\n' "$_pmraw" | sed -n 1p)
  case "$_pm" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_release.sh: the manifest is not a sha256 digest: '$_pm'" >&2; exit 2 ;;
  esac
  [ "${#_pm}" = 64 ] || { echo "validate_refchain_tip_release.sh: the manifest is ${#_pm} chars, not 64" >&2; exit 2; }
  printf '%s\n' "$_pm"
  exit 0
fi

RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT_PARENT="${SPECIE_REFCHAIN_OUT:-/tmp}"
OUT="$OUT_PARENT/refchaintipf5-$RUN_ID"
LOG="$OUT/lane.log"
LEAN_TIMEOUT="${REFCHAIN_TIP_RELEASE_LEAN_TIMEOUT:-24000}"
ALLOWED_SET='propext Classical.choice Quot.sound'
AUDITED=(formal/instances/RefChainRelease.lean formal/instances/RefChainBlock130Release.lean formal/instances/RefChainBlock131Release.lean formal/instances/RefChainReleaseParse.lean
         formal/instances/RefChainTipRelease.lean formal/instances/RefChainUniformRelease.lean formal/instances/RefChainCompleteTipRelease.lean formal/instances/RefChainRelease132Accept.lean)
EXPECTED_DEFS=(Specie.RefChainCompleteTipRelease.completeness_132F5 Specie.RefChainCompleteTipRelease.completeness_132F5_at)
AXIOMS_OF=()
for _f in "${AUDITED[@]}"; do
  _t=$(python3 -I ci/lean/kat_theorems.py "$_f" 2>/dev/null)
  [ -n "$_t" ] || { echo "validate_refchain_tip_release.sh: kat_theorems.py found no theorems in $_f -- the axiom audit would be vacuous there" >&2; exit 2; }
  while IFS= read -r _n; do [ -n "$_n" ] && AXIOMS_OF+=("$_n"); done <<< "$_t"
done
AXIOMS_OF+=("${EXPECTED_DEFS[@]}")

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
bad()  { printf '  FAIL  %s\n' "$*" | tee -a "$LOG"; fail=$((fail + 1)); }

for f in "${COVERED[@]}"; do
  [ -f "$f" ] || { echo "validate_refchain_tip_release.sh: no such file: $f" >&2; exit 2; }
done
command -v lake >/dev/null 2>&1 || { echo "validate_refchain_tip_release.sh: lake not on PATH" >&2; exit 2; }
[ -d "$R/formal/.lake/build/lib/lean/Specie" ] || { echo "validate_refchain_tip_release.sh: this clone has no built corpus — run 'lake build' in formal/ first" >&2; exit 2; }

mkdir -p "$OUT_PARENT" || exit 2
mkdir "$OUT" || { echo "validate_refchain_tip_release.sh: $OUT exists — refusing to reuse a run directory" >&2; exit 2; }
: > "$LOG"
note "RUN_ID=$RUN_ID"
note "OUT=$OUT"
note "rev=$(git rev-parse HEAD 2>/dev/null || echo UNKNOWN)  dirty=$(git status --porcelain 2>/dev/null | wc -l | tr -d ' ')"

SRC=$(bash "$(dirname "$0")/corpus_stamp.sh") || { echo "validate_refchain_tip_release.sh: the corpus stamp failed" >&2; exit 2; }
note "  src      formal/Specie corpus stamp: ${SRC:0:16}"
_sfout=$(bash "$(dirname "$0")/source_manifest.sh" --selftest 2>&1) \
  || { echo "validate_refchain_tip_release.sh: the source-manifest selftest failed: $_sfout" >&2; exit 2; }
note "  ok    control manifest: $_sfout"
_man=$(bash "$(dirname "$0")/source_manifest.sh" "${COVERED[@]}") \
  || { echo "validate_refchain_tip_release.sh: the covered-source manifest failed" >&2; exit 2; }
EXP=$(printf '%s\n' "$_man" | sed -n 1p)
EXPDIRTY=$(printf '%s\n' "$_man" | sed -n 2p)
note "  exp      covered source manifest: ${EXP:0:16}"
[ -z "$EXPDIRTY" ] || note "  WARN     NOT this clone's HEAD, so this verdict covers UNCOMMITTED sources: $EXPDIRTY"
if [ -n "${SPECIE_REFCHAIN_EXP_SHA+set}" ]; then
  case "${SPECIE_REFCHAIN_EXP_SHA}" in
    *[^0-9a-f]* | "")
      echo "validate_refchain_tip_release.sh: SPECIE_REFCHAIN_EXP_SHA is set but is not a sha256 digest" >&2; exit 2 ;;
  esac
  [ "${#SPECIE_REFCHAIN_EXP_SHA}" = 64 ] \
    || { echo "validate_refchain_tip_release.sh: SPECIE_REFCHAIN_EXP_SHA is ${#SPECIE_REFCHAIN_EXP_SHA} chars, not 64" >&2; exit 2; }
  if [ "$EXP" != "$SPECIE_REFCHAIN_EXP_SHA" ]; then
    echo "validate_refchain_tip_release.sh: the covered sources are NOT the ones this run was asked to verify" >&2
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
want="${SPECIE_REFCHAIN_RELEASE_DATA_SHA:-}"
if [ -z "$want" ] && git -C "$R" rev-parse --git-dir >/dev/null 2>&1; then
  want=$(git -C "$R" show "HEAD:$FIXTURE" 2>/dev/null | sha256sum | cut -d' ' -f1)
fi
if [ -z "$want" ]; then bad "cannot establish the expected digest for $FIXTURE: not a git checkout and SPECIE_REFCHAIN_RELEASE_DATA_SHA unset"
elif [ "$have" != "$want" ]; then bad "$FIXTURE is not the committed exporter output (have ${have:0:16}, want ${want:0:16})"
else note "  ok    F5 fixture digest matches the committed exporter output (${have:0:16})"; fi

for _base in formal/kat/chain130_vectors.json formal/kat/chain130_register_vectors.json formal/kat/chain131_lock_vectors.json; do
  if python3 -I ci/check_chain_fixture_prefix.py --baseline "$_base" --candidate "$FIXTURE" --diverges-at 130 > "$OUT/prefix.$(basename "$_base").out" 2>&1; then
    note "  ok    prefix differential vs $(basename "$_base"): heights 0..129 identical, 130 the first that differs"
  else
    bad "the prefix differential vs $_base failed"; sed -n '1,12p' "$OUT/prefix.$(basename "$_base").out" | tee -a "$LOG"
  fi
done

FR="$OUT/fresh"
mkdir -p "$FR/formal" "$FR/ci"
cp -r formal/instances formal/kat "$FR/formal/" && cp -r ci/lean "$FR/ci/" && cp ci/*.py "$FR/ci/" || { bad "could not stage the scratch root"; }
gen_ok=1
for g in ci/gen_refchain_release.py ci/gen_refchain_complete_release.py ci/gen_refchain_driver_release.py; do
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
SPL="$OUT/tipf5.lean"
out="$SPL"
first=1
for f in "${SOURCES[@]}" "${F5_SOURCES[@]}"; do
  if [ "$first" = 1 ]; then
    cat "$f" > "$out"
    sed -i '1i import Specie.Machines.AuthPathFold\nimport Specie.Machines.DigitExtraction\nimport Specie.Machines.MsgConnection\nimport Specie.Block.NativeBlock\nimport Specie.Machines.WorkSpec\nimport Specie.Machines.ChainHistory\nimport Specie.Block.AggTipJoin\nimport Specie.Block.NativeReconstructed\nimport Specie.Machines.MaturedRest\nimport Specie.Block.GatedDecode\nimport Specie.Block.ChainComplete\nimport Specie.Block.ClassComplete\nimport Specie.Block.BatchPayload\nimport Specie.Block.BatchBurn\nimport Specie.Block.ReleaseWireParse\nimport Specie.Block.BridgeExec\nimport Specie.Block.PayloadRootBindsOfCR' "$out"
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
  "valid_block_130 APPLIED" "valid_block_131 APPLIED" "valid_block_132 APPLIED" "chained_130 APPLIED" "chained_131 APPLIED" "chained_132 APPLIED"
  "chained_to_129 APPLIED" "chained_to_tip APPLIED"
  "tip_input_commit_ne_zero APPLIED" "completeness_132F5 APPLIED"
  "tip_cb_leaves" "tip_ring_root APPLIED" "tip_txs_of_facts APPLIED" "tip_pow APPLIED" "tip_bridge_root APPLIED" "tip_bridge APPLIED" "tip_parent_bridge APPLIED"
  "tip_next_state APPLIED" "tip_state_root APPLIED" "tip_opTable_fold APPLIED" "tip_execution_root APPLIED"
  "tip_txs_of_facts APPLIED (131)" "tip_bridge APPLIED (131)" "tip_bridge_root APPLIED (131)" "tip_opTable_fold APPLIED (131)" "tip_execution_root APPLIED (131)"
  "tip_next_state APPLIED (131)" "tip_state_root APPLIED (131)" "tip_pow APPLIED (131)"
  "tip_bridge APPLIED (132)" "tip_bridge_root APPLIED (132)" "tip_opTable_fold APPLIED (132)" "tip_execution_root APPLIED (132)"
  "tip_next_state APPLIED (132)" "tip_state_root APPLIED (132)" "tip_pow APPLIED (132)" "tip_release_fields APPLIED (132)" "tip_rel_commit_ne_zero APPLIED (132)"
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
  "coinsCheckB (heights 1..129: one coinbase, its push is the exported commitment, its coin is canonical)"
  "ringAt131_eq_nextB (the recursive ring at 131 IS block 130's tipRingNext, all 128 slots)"
  "the decoded release chain_id == the exporter's release chain_id"
  "the decoded release net == the exporter's net, and the gross matches the exporter and equals net plus its priced release fee"
  "the decoded release dest == the exporter's"
  "the decoded release nf == the exporter's"
  "the decoded release slot == the exporter's idx; the op-4 leaf's tx index is 0 (no ordinary tx), as the exporter's"
  "the derived salt (Array h2(nf, [DOM_BRIDGE_SALT, 0^11])) limbs == the exporter's derived_salt"
  "the released coin's commitment (Array) limbs == the exporter's coin"
  "the registry root BEFORE the release (block 131's lock, Array) limbs == the exporter's release registry_root_before"
  "the registry root AFTER the release (the entry debited by the gross, Array) limbs == the exporter's release registry_root_after"
  "the nullifier root BEFORE the release (the sentinel alone, Array) limbs == the exporter's release nullifier_root_before"
  "the nullifier root AFTER the release (the key spliced in, Array) limbs == the exporter's release nullifier_root_after"
  "the nullifier root MOVED: after != before"
  "the release's bridge-op digest (the op-4 leaf, Array) limbs == the exporter's release bridge_op_digest"
  "the bridge root BEFORE the release (Array) limbs == the exporter's release bridge_root_before"
  "the bridge root AFTER the release (Array) limbs == the exporter's release bridge_root_after"
  "the reserve fell by exactly the GROSS (exporter: reserve_before - reserve_after == the decoded gross)"
  "the registered chain's entry carries reserve a_lock before and a_lock - gross after (slot 1 of the two registries)"
  "the release's chain id IS block 130's registered chain id"
  "the release phase succeeds (the one executed Boolean Specie.Protocol.ValidBlock.bridge rests on: Specie.Block.BridgeExec.runBlockReleases yields Some)"
  "the post-release bridge root == header 132's bridgeRoot"
  "the bridge root moved: header 132's bridgeRoot != header 131's"
  "the post-release state root == header 132's stateRoot"
  "the op fold (matured insert, op-4 release leaf) == header 132's executionRoot"
  "the post-release ring root == header 132's ringRoot"
  "the payload root over the decoded body (coinbase leaf, release leaf with sha256(witness)) == header 132's payloadRoot"
  "payloadLen of the release body == 13 + 56 + 152 (the 152-per-release term is LIVE)"
  "payloadBytes exceeds the witness (proof + release VK), so the witness is IN the payload, and is within MAX_PAYLOAD"
  "the coinbase pays emission(132) plus the priced release fee: the release's fee is the coinbase's third component (exporter: coinbase_fee_component)"
  "the witness's lengths (proof, release VK) == the exporter's"
  "the witness's five registration words ARE block 130's registered params, and their chain-id fold IS the release's chain id"
  "the witness's release_vk_commit word == the exporter's release record's == block 130's REGISTERED release_vk_commit (the real wrap-VK commitment)"
  "REJECTS a perturbed release amount in the released coin's commitment (net + 1: the state root is not header 132's)"
  "REJECTS a perturbed release amount in the op table (the op-4 leaf at net + 1 does not give header 132's executionRoot)"
  "REJECTS a perturbed release amount in the PAYLOAD (the release leaf at gross + 1 does not give header 132's payloadRoot)"
  "REJECTS a perturbed release destination in the PAYLOAD (the release leaf's dest word)"
  "REJECTS a release whose slot (the leaf's idx) is perturbed in the PAYLOAD (idx + 1 does not give header 132's payloadRoot)"
  "REJECTS a release whose slot (the released coin's index) is perturbed in the state root (idx + 1 does not give header 132's stateRoot)"
  "REJECTS a release whose slot is perturbed in the op table (the op-4 leaf's slot at idx + 1 does not give header 132's executionRoot)"
  "REJECTS a perturbed release salt (a coin salted under another domain tag does not give header 132's stateRoot)"
  "REJECTS a reserve debit one unit above the recorded gross"
  "REJECTS a release debited by the NET only (a debit of net does not give the exporter's registry_root_after: the fee is part of the gross)"
  "REJECTS a gross release above the funded reserve"
  "REJECTS a gross release two units above the funded reserve"
  "REJECTS a REPLAYED nullifier: the same release TWICE in one block (the second splice finds the key present, the run fails)"
  "REJECTS a REPLAYED nullifier against the POST-release nullifier tree (a later block releasing the same burn: the key is already present)"
  "the control is not vacuous: the SAME single release is accepted against the registry the exporter recorded"
  "REJECTS a release BEFORE the registry exists (the registry before block 130's registration: no entry for the chain)"
  "REJECTS a release BEFORE the lock funded the reserve (block 130's registry: reserve 0, the gross is above it)"
  "REJECTS a release under another chain id (the chain is not registered: the release phase fails)"
  "REJECTS a perturbed release nullifier in header 132's bridgeRoot (the key and the digest of another nf do not give the header's field)"
  "REJECTS the unchanged block-131 bridge root as header 132's bridgeRoot"
  "REJECTS the unchanged block-131 state root as header 132's stateRoot"
  "REJECTS a release amount below FLOOR"
  "REJECTS a release above MAX_RELEASE_AMOUNT"
  "accepts the minimum net and maximum gross"
  "REJECTS a release at a height at or below AGG_LAG (ReleaseAtRampHeight: height 6 is not above the aggregate lag)"
  "the decoder gates are PER KIND: the spend gate, block 131's lock gate and block 130's register gate are all FALSE of the release body, the release gate is true"
  "REJECTS a release body whose nullifier is non-canonical (the release gate goes false)"
  "REJECTS a release body whose slot is not below CAPACITY (the release gate goes false)"
  "the release's commitment is not the sentinel (Array: its 48 bytes are not all zero)"
  "completeFacts132F5 (the facts completeness_132F5 assumes about the decoded blocks)"
  "completeFacts132F5 REJECTS a non-canonical release nullifier"
  "completeFacts132F5 REJECTS a non-canonical release destination"
  "completeFacts132F5 REJECTS a release slot past 2^30"
  "completeFacts132F5 REJECTS a matured slot past 2^30"
  "completeFacts132F5 REJECTS a non-canonical matured word"
  "completeFacts132F5 REJECTS a non-canonical block-131 matured word (the state entering 132 must be canonical)"
  "completeFacts132F5 REJECTS a non-canonical block-130 matured word (the state entering 132 must be canonical)"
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
[ "$okc" -ge 44 ] && note "  ok    $okc ok-lines (floor 44)" || bad "only $okc ok-lines (floor 44)"

grep -vF "completeness_132F5 APPLIED" "$OUT/main.out" > "$OUT/doctored.out"
cmiss=$(missing_evidence "$OUT/doctored.out"); crc=$?
if [ "$crc" != 0 ] && printf '%s\n' "$cmiss" | grep -qF "missing: completeness_132F5 APPLIED"; then
  note "  ok    control: the evidence check goes red, naming the line, when completeness_132F5 APPLIED is removed"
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
  note "VERDICT: GREEN — the F5 RELEASE tip over a live lock parent: generated sources fresh, blocks 130 and 131 (parents) and the tip as ValidBlock and Chained steps, the composed run genesis-to-tip (133 blocks),"
  note "                the decoded release against the exporter's record, the release-tail REJECTS controls, completeness_132F5 applied to executed facts, standard axioms only."
  note "                ReleaseAccepted is an ABSTRACT parameter: this verdict does NOT show the production verifier accepts the release (that is the Rust accept_batch_release_stateless result). The baseline's claims about"
  note "                heights 0..129 and its corruption controls are the baseline tip lane's."
  note "evidence retained at $OUT"
  exit 0
fi
note "VERDICT: RED — $fail check(s) failed; evidence retained at $OUT"
exit 1
