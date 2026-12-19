#!/usr/bin/env bash
# Joint prover gate: the Rust prover suite plus the C++ three-way byte-identity gate.
# The gate checks that hash, commitment, state-tree and ledger values are reproduced identically by
# C++, Rust-native and in-circuit code. Run from the repo root.
# Plonky3 is a pinned cargo git dependency that cargo fetches.
# GATE_TIER=fast (default) runs native and static checks without the fold circuit bakes.
# GATE_TIER=full adds the fold consensus lane and full-length fuzz. Cheap checks run in both tiers.
# GATE_FAST_PHASE=native|circuits splits the fast tier; GATE_SHARD and GATE_EXPECT_SHA select
# a proof partition of the full tier. Options: --preflight (static only), --proof-plan (list tasks).
# Node make targets are .PHONY and write to distinct paths, so parallel builds do not race.
set -euo pipefail
# GATE_KEEP_GOING=1 (ci/circuit.sh finish sets it): a failing check is recorded with its stage and the
# gate carries on, so one run lists every failure. The gate still exits non-zero at the end.
GATE_FAILURES=()
_stage_name=start
if [ "${GATE_KEEP_GOING:-0}" = 1 ]; then
  set +e -E
  trap '[ -n "${FUNCNAME[0]:-}" ] || GATE_FAILURES+=("$_stage_name: $BASH_COMMAND")' ERR
fi
# check_failed: the check just reported has failed. Stop, or under GATE_KEEP_GOING=1 record it and go on.
check_failed() {
  [ "${GATE_KEEP_GOING:-0}" = 1 ] || exit 1
  GATE_FAILURES+=("$_stage_name: see the output above")
}
# report_failures: under GATE_KEEP_GOING=1, list every recorded failure and exit non-zero.
report_failures() {
  [ "${#GATE_FAILURES[@]}" -eq 0 ] && return 0
  echo "prover gate: FAILED - ${#GATE_FAILURES[@]} check(s):"
  printf '  - %s\n' "${GATE_FAILURES[@]}"
  exit 1
}
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
green() { printf '\033[32m%s\033[0m\n' "$1"; }

J="${GATE_J:-$( (nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null) || echo 4 )}"
TIER="${GATE_TIER:-fast}"
[ "$TIER" = fast ] || [ "$TIER" = full ] || { echo "GATE_TIER must be fast|full (got '$TIER')"; exit 2; }
SHARD="${GATE_SHARD:-all}"
SHARD_LABEL="$SHARD"
PART=1
PARTS=1
if [[ "$SHARD" =~ ^(fold|bridge)-([1-9][0-9]*)-of-([1-9][0-9]*)$ ]]; then
  SHARD="${BASH_REMATCH[1]}"
  PART="${BASH_REMATCH[2]}"
  PARTS="${BASH_REMATCH[3]}"
  [ "$PART" -le "$PARTS" ] && [ "$PARTS" -le 31 ] || {
    echo "invalid proof partition: $SHARD_LABEL" >&2; exit 2;
  }
fi
PREFLIGHT_ONLY=0
PROOF_PLAN_ONLY=0
case "${1:-}" in
  "") ;;
  --preflight) PREFLIGHT_ONLY=1 ;;
  --proof-plan) PROOF_PLAN_ONLY=1 ;;
  *) echo "usage: ci/prover-gate.sh [--preflight|--proof-plan]" >&2; exit 2 ;;
esac
if [ "$PREFLIGHT_ONLY" = 1 ] && [ "$SHARD" != all ] && [ "$SHARD" != base ]; then
  echo "preflight requires GATE_SHARD=all or base" >&2; exit 2
fi
case "$SHARD" in all|base|fold|bridge) ;; *) echo "GATE_SHARD must be all|base|fold|bridge" >&2; exit 2 ;; esac
if [ "$PROOF_PLAN_ONLY" = 1 ] && [ "$SHARD" != fold ] && [ "$SHARD" != bridge ]; then
  echo "proof plan requires GATE_SHARD=fold or bridge (optionally partitioned)" >&2; exit 2
fi
unset SPECIE_FOLD_CACHE_DIR
if [ "$SHARD" != all ]; then
  [ "$TIER" = full ] || { echo "shards require GATE_TIER=full" >&2; exit 2; }
  HEAD=$(git -C "$ROOT" rev-parse HEAD)
  [ "$PROOF_PLAN_ONLY" = 1 ] || { [ -n "${GATE_EXPECT_SHA:-}" ] && [ "$HEAD" = "$GATE_EXPECT_SHA" ]; } || {
    echo "shard $SHARD: HEAD does not match GATE_EXPECT_SHA" >&2; exit 2;
  }
  [ "$PROOF_PLAN_ONLY" = 1 ] || [ -z "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ] || {
    echo "shard $SHARD: tracked checkout is dirty" >&2; exit 2;
  }
fi
FAST_PHASE="${GATE_FAST_PHASE:-all}"
unset GATE_FAST_PHASE
case "$FAST_PHASE" in
  all|native|circuits) ;;
  *) echo "GATE_FAST_PHASE must be all|native|circuits" >&2; exit 2 ;;
esac
if [ "$FAST_PHASE" != all ]; then
  [ "$TIER" = fast ] && [ "$SHARD" = all ] && [ "$PREFLIGHT_ONLY" = 0 ] && [ "$PROOF_PLAN_ONLY" = 0 ] || {
    echo "fast phases require GATE_TIER=fast, GATE_SHARD=all and no preflight/proof-plan mode" >&2; exit 2;
  }
  HEAD=$(git -C "$ROOT" rev-parse HEAD)
  [ -n "${GATE_EXPECT_SHA:-}" ] && [ "$HEAD" = "$GATE_EXPECT_SHA" ] || {
    echo "fast phase: HEAD does not match GATE_EXPECT_SHA" >&2; exit 2;
  }
  [ -z "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ] || {
    echo "fast phase: tracked checkout is dirty" >&2; exit 2;
  }
fi
GATE_TMPDIR="$(mktemp -d "${TMPDIR:-/tmp}/specie-prover-gate.XXXXXX")"
export TMPDIR="$GATE_TMPDIR"
mkdir -p "$ROOT/release-evidence"
GATE_LOG_DIR="${GATE_LOG_DIR:-$(mktemp -d "$ROOT/release-evidence/prover-gate.XXXXXX")}"
mkdir -p "$GATE_LOG_DIR"
GATE_LOG_DIR="$(cd "$GATE_LOG_DIR" && pwd)"
export GATE_LOG_DIR
echo "prover gate logs: $GATE_LOG_DIR"
VK_PIN_OK=0
FOLD_HEAVY_OK=0
_t0=$(date +%s); _last=$_t0
stage() {
  local now; now=$(date +%s)
  [ "$_last" = "$_t0" ] || printf '    (%ss)\n' "$((now-_last))"
  _last=$now; _stage_name=$1; echo "=== $1 ==="
}
trap 'printf "\n  total: %ss (tier=%s)\n" "$(( $(date +%s) - _t0 ))" "$TIER"; rm -rf "$GATE_TMPDIR"' EXIT

activate_proof_cache() {
  local cache_root="${GATE_RUN_CACHE_DIR:-}"
  if [ -n "$cache_root" ] && [ "$PROOF_PLAN_ONLY" != 1 ]; then
    [ -n "${GATE_RUN_ID:-}" ] && [ -n "${GATE_EXPECT_SHA:-}" ] &&
      [ "$(git -C "$ROOT" rev-parse HEAD)" = "$GATE_EXPECT_SHA" ] &&
      [ ! -L "$cache_root" ] && [ -f "$cache_root/owner" ] &&
      [ "$(cat "$cache_root/owner")" = "$GATE_RUN_ID $GATE_EXPECT_SHA" ] || {
        echo "shared proof cache belongs to another run or source" >&2; return 2;
      }
    printf 'proof_cache: %s %s %s\n' "$GATE_RUN_ID" "$GATE_EXPECT_SHA" "$cache_root"
  else
    cache_root="$GATE_TMPDIR"
  fi
  export SPECIE_FOLD_CACHE_DIR="$cache_root/fold-cache" SPECIE_FOLD_SAMPLE_CACHE=1
  mkdir -p "$SPECIE_FOLD_CACHE_DIR"
}

# Every partition walks the same plan before selecting its assigned commands.
# Records one proof task in the plan and returns success only if this partition runs it.
proof_selected() {
  local id=${PROOF_TOTAL:-0} label=$1
  PROOF_TOTAL=$((id + 1))
  printf 'proof_plan: %s %s %s\n' "${PROOF_FAMILY:-$SHARD}" "$id" "$label"
  if [ "$((id % ${PARTS:-1} + 1))" -ne "${PART:-1}" ]; then return 1; fi
  PROOF_SELECTED=$((${PROOF_SELECTED:-0} + 1))
  printf 'proof_task: %s %s %s\n' "${SHARD_LABEL:-$SHARD}" "$id" "$label"
  [ "${PROOF_PLAN_ONLY:-0}" != 1 ]
}

proof_partition_done() {
  [ "${PROOF_SELECTED:-0}" -gt 0 ] || { echo "empty proof partition: $SHARD_LABEL" >&2; return 1; }
  local result=PASS
  [ "$PROOF_PLAN_ONLY" != 1 ] || result=PLAN
  printf 'proof_partition: %s %s total=%s selected=%s\n' "$result" "$SHARD_LABEL" "$PROOF_TOTAL" "$PROOF_SELECTED"
}

# Builds the named cargo test binaries and runs the selected ones in parallel, failing on zero passes.
par_tests() {
  local dir=$1; shift; local names=() rt=(--show-output -Z unstable-options --report-time) cargo_opts=()
  while [ $# -gt 0 ] && [ "$1" != "--" ]; do
    case "$1" in
      --test) names+=("$2"); shift 2 ;;
      --features) cargo_opts+=("$1" "$2"); shift 2 ;;
      *) echo "  par_tests: expected --features or --test <name>, got '$1'"; return 2 ;;
    esac
  done
  [ "${1:-}" = "--" ] && { shift; rt+=("$@"); }
  local selected=()
  for n in "${names[@]}"; do
    if proof_selected "$n ${cargo_opts[*]-} -- ${rt[*]}"; then selected+=("$n"); fi
  done
  [ "${#selected[@]}" -gt 0 ] || return 0
  names=("${selected[@]}")
  local args=()
  if [ "${#cargo_opts[@]}" -gt 0 ]; then args=("${cargo_opts[@]}"); fi
  for n in "${names[@]}"; do args+=(--test "$n"); done
  local batch; batch=$(mktemp -d "$GATE_LOG_DIR/batch.XXXXXX")
  local exes; exes=$(cd "$dir" && cargo test --release --no-run --message-format=json "${args[@]}" 2>"$batch/build.stderr" | python3 "$ROOT/ci/cargo_test_exes.py") \
    || { cat "$batch/build.stderr" >&2; echo "  par_tests: BUILD FAILED"; return 1; }
  [ "$(printf '%s\n' "$exes" | grep -c .)" = "${#names[@]}" ] || { echo "  par_tests: expected ${#names[@]} binaries, built $(printf '%s\n' "$exes" | grep -c .)"; return 1; }
  export GATE_BATCH_DIR="$batch"
  printf '%s\n' "$exes" | xargs -P "${GATE_FOLD_PAR:-2}" -I{} bash -c '
    n=$(basename "$1" | sed "s/-[0-9a-f]*$//")
    log="$GATE_BATCH_DIR/$n.log"
    started=$SECONDS
    # This test replaces the fork table before its bake.
    if [ "$n" = fork_activation_fold_negatives ]; then
      env -u SPECIE_FOLD_CACHE_DIR "$1" "${@:2}" > "$log" 2>&1; rc=$?
    else
      "$1" "${@:2}" > "$log" 2>&1; rc=$?
    fi
    printf "  [%s] wall=%ss exit=%s log=%s\n" "$n" "$((SECONDS-started))" "$rc" "$log"
    summary=$(grep -E "test result" "$log" || true)
    printf "%s\n" "$summary" | sed "s/^/  [$n] /"
    if [ "$rc" -ne 0 ] || ! grep -Eq "test result: ok\\. [1-9][0-9]* passed" <<< "$summary"; then
      echo "  [$n] FAILED (rc $rc or zero tests passed)"
      cat "$log"
      exit 1
    fi
  ' _ {} "${rt[@]}"
}

# Run a cargo test command in $1, streaming live output to stderr while capturing summaries,
# and fail unless exit == 0, at least one test passed, and no binary ran 0 tests with 0 ignored
# (catches empty targets and unmatched filters).
run_cargo_tests() {
  local dir="$1"; shift
  local log
  log="$(mktemp "$GATE_TMPDIR/cargo-step.XXXXXX")"
  local rc=0 errexit=0
  case $- in *e*) errexit=1 ;; esac
  set +e
  ( cd "$dir" && "$@" ) 2>&1 | tee "$log" >&2
  rc=${PIPESTATUS[0]}
  [ "$errexit" = 0 ] || set -e
  local summaries
  summaries="$(grep -E '^test result:' "$log" || true)"
  if [ "$rc" -ne 0 ] || [ -z "$summaries" ]; then
    echo "  FAIL: cargo test exited $rc or produced no test result summary" >&2
    rm -f "$log"
    return 1
  fi
  if grep -Eq '^test result: ok\. 0 passed; 0 failed; 0 ignored;' <<< "$summaries"; then
    echo "  FAIL: cargo test binary reported 0 passed and 0 ignored (empty target or unmatched filter)" >&2
    rm -f "$log"
    return 1
  fi
  if ! grep -Eq '^test result: ok\. [1-9][0-9]* passed;' <<< "$summaries"; then
    echo "  FAIL: cargo test reported zero passing tests" >&2
    rm -f "$log"
    return 1
  fi
  printf '%s\n' "$summaries"
  rm -f "$log"
}

if [ "$SHARD" = all ] || [ "$SHARD" = base ]; then
stage "gate self-check (every ci/ script parses + canary)"
bash "$ROOT/ci/check_gate_parses.sh"

stage "full gate shard controls"
python3 "$ROOT/ci/full_gate_shards.py" --selftest

stage "verifier profile and artifact pins"
python3 "$ROOT/docs/spec/tools/check_release_profile.py"
python3 "$ROOT/ci/check_genesis_network_pins.py"
bash "$ROOT/ci/prover_pin.sh" --source-only
bash "$ROOT/ci/vendor_integrity.sh"

if [ "$FAST_PHASE" != circuits ]; then
stage "consensus VALUE-drift guard (no hand-typed constants)"
"$ROOT/ci/check_no_magic_consts.sh"

stage "reject-reason channels: every consensus reject reason is classified by enforcement channel"
"$ROOT/ci/check_reject_channels.sh"

stage "bridge fold bindings: selected test markers are present"
"$ROOT/ci/check_fold_weld_faithfulness.sh"
python3 "$ROOT/ci/release_record.py" selftest
python3 "$ROOT/ci/receipt_capture.py" selftest
python3 "$ROOT/ci/node_evidence.py" --selftest
python3 "$ROOT/ci/mutants_lib.py"
python3 "$ROOT/ci/check_conformance_stamp.py"
python3 "$ROOT/ci/check_test_seams.py"

stage "KAT consumers: every conformance family listed and cited C++ checker in make check"
"$ROOT/ci/check_kat_independence.sh"

stage "KAT consumers: every JSON file and derived-value block has a reader"
python3 "$ROOT/ci/kat_consumers.py" --selftest
python3 "$ROOT/ci/kat_consumers.py" --prover

stage "conformance export: regenerate, compare, consume, and check spec sentinels"
"$ROOT/ci/conformance.sh"

stage "stateless-fold seam: fold_core.rs (the VK-side core) holds no chain-state"
"$ROOT/ci/check_stateless_seam.sh" "$ROOT"

stage "export completeness: every consensus OP_*/DOM_* is exported or classified"
"$ROOT/ci/check_export_completeness.sh"

stage "reject completeness: every spec reject is classified + every native reject is exported"
"$ROOT/ci/check_reject_completeness.sh"

stage "pow-weld completeness: every proven-data pow_words field is welded in the fold (or classified)"
"$ROOT/ci/check_pow_weld_completeness.sh" "$ROOT"

stage "spec reference-lint: every file / test / make-target the spec cites resolves to a real artifact"
"$ROOT/ci/check_spec_refs.sh"
python3 "$ROOT/ci/check_spec_citations.py"
python3 "$ROOT/ci/lean/check_required_theorems.py"

stage "panic=unwind guard: no linked crate sets panic=abort"
"$ROOT/ci/check_panic_unwind.sh"

stage "bridge gate outcomes: listed error names and referenced Rust files"
"$ROOT/ci/check_outcome_matrix.sh"

stage "release acceptance comparison vectors"
run_cargo_tests "$ROOT/prover/fold/specie-fold" env SPECIE_ACCEPT_EXPORT_OUT="$GATE_TMPDIR/accept_vectors.json" \
    cargo test --release --test lean_accept_export
if ! cmp -s "$GATE_TMPDIR/accept_vectors.json" "$ROOT/formal/kat/accept_vectors.json"; then
  echo "FAILED: lean_accept_export did not reproduce formal/kat/accept_vectors.json (or did not run)."
  echo "        Regenerate from production and commit the vector plus AcceptKat.lean."
  check_failed
fi
python3 "$ROOT/formal/kat/gen_acceptkat.py" --check
report_failures
if [ "$PREFLIGHT_ONLY" = 1 ]; then
  echo "prover_preflight: PASS $(git -C "$ROOT" rev-parse HEAD)"
  exit 0
fi

stage "Rust prover suite (prover/validity/)"
run_cargo_tests "$ROOT/prover/validity" cargo test --release --features test-fixtures --test fork_activation_negatives
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test fingerprint_depth_invariance --test tx_end_class_pin --test lock_slack_determinacy --test pq_w24_primitives --test pq_w24_exec_digest_vs_circuit --test pq_w24_tx_seam_fuzz --test pq_w24_base_fee_sweep --test pq_w24_l2_attribution --test pq_w24_block_tx_audit_merged --test pq_w24_bridge_selector_pins --test pq_w24_registry_index_pi --test pq_w24_placement_accumulator --test duplicate_input_values --test pq_w24_bridge_lock_l2 --test pq_w24_block_tx_audit_degenerate --test consensus_interaction_corpus --test pq_w24_bridge_op_fold --test pq_w24_msg_binding --test release_boundary_battery --test mixed_block_air_repro --test bridge_root --test native_gate_negatives --test domain_binding_negatives --test state_root_differential --test reconstruct_live_sibs_gate --test stateless_composition_gate --test wire_fuzz_bridge --test panic_unwind_pinned
VALIDITY_SWEEP="$(python3 "$ROOT/ci/validity_sweep.py")"
run_cargo_tests "$ROOT/prover/validity" cargo test --release $VALIDITY_SWEEP
run_cargo_tests "$ROOT/prover/validity" cargo test --release --lib

stage "C++ three-way byte identity gate (node/consensus/)"
( cd "$ROOT/node/consensus" && SPECIE_SLOW="$([ "$TIER" = full ] && echo 1)" make -j"$J" check 2>&1 | tee >(cat >&2) | grep -E "====|rror|not found|No such|Segmentation" )

stage "Durable engine differential, crash, and fuzz gate (node/consensus/)"
( cd "$ROOT/node/consensus" && SPECIE_PERF="$([ "$TIER" = full ] && echo 1)" make -j"$J" check-engines ROUNDS="${GATE_ROUNDS:-$([ "$TIER" = full ] && echo 3000 || echo 400)}" N="${GATE_SCALE_N:-$([ "$TIER" = full ] && echo 20000 || echo 5000)}" 2>&1 | tee >(cat >&2) | grep -E "====|rror|not found|No such|Segmentation" )

stage "C++ unit harnesses (Boost: ledger / state_tree / state_engine)"
( cd "$ROOT/node/consensus" && make -j"$J" test 2>&1 | tee >(cat >&2) | grep -E "Running|No errors|error|failure" | tail -6 )

fi
if [ "$FAST_PHASE" != native ]; then
if [ "$TIER" = full ]; then
  stage "packed Poseidon2 equals scalar under every SIMD profile this host can run"
  # One build per profile, each in its own target dir; the lane count proves the profile took effect.
  case "$(uname -m)" in
    x86_64)
      SIMD_PROFILES="avx2:8:-C target-cpu=x86-64 -C target-feature=+avx2:"
      grep -qw avx512f /proc/cpuinfo 2>/dev/null \
        && SIMD_PROFILES="$SIMD_PROFILES|avx512:16:-C target-cpu=x86-64-v4:simd-avx512" ;;
    aarch64|arm64) SIMD_PROFILES="neon:4::" ;;
    *) echo "no packed SIMD profile for $(uname -m)" >&2; exit 1 ;;
  esac
  IFS='|' read -r -a SIMD_LIST <<< "$SIMD_PROFILES"
  for SIMD in "${SIMD_LIST[@]}"; do
    IFS=: read -r SIMD_NAME SIMD_LANES SIMD_FLAGS SIMD_FEATURES <<< "$SIMD"
    PACKED_LOG="$GATE_TMPDIR/poseidon2_packed.$SIMD_NAME.log"
    if ! ( cd "$ROOT/prover/validity" && RUSTFLAGS="$SIMD_FLAGS" CARGO_TARGET_DIR="$ROOT/prover/validity/target/simd-$SIMD_NAME" cargo test --release --features "$SIMD_FEATURES" --test poseidon2_packed -- --nocapture ) > "$PACKED_LOG" 2>&1; then
      cat "$PACKED_LOG"
      check_failed
    fi
    grep -Eq "^packed lanes $SIMD_LANES\$" "$PACKED_LOG" && grep -Eq '^test result: ok\. 1 passed;' "$PACKED_LOG" || {
      cat "$PACKED_LOG"
      echo "poseidon2_packed [$SIMD_NAME]: expected one passing test at $SIMD_LANES lanes" >&2
      check_failed
    }
    echo "  ok   poseidon2_packed [$SIMD_NAME]: $SIMD_LANES lanes equal scalar"
  done
  stage "every composed constraint on the production class-128 signed trace"
  run_cargo_tests "$ROOT/prover/validity" cargo test --release --test class128_signed_all_constraints
  stage "fold VK pins — do both committed pins describe the CURRENT production circuits?"
  VK_PIN_LOG="$GATE_TMPDIR/fold_vk_pin.log"
  if ! ( cd "$ROOT/prover/fold" && cargo test --release --test fold_vk_pin -- --ignored --nocapture ) > "$VK_PIN_LOG" 2>&1; then
    cat "$VK_PIN_LOG"
    check_failed
  fi
  cat "$VK_PIN_LOG"
  grep -Eq '^test result: ok\. 2 passed; 0 failed; 0 ignored;' "$VK_PIN_LOG" || {
    echo "fold_vk_pin: expected both production circuits to be checked" >&2
    check_failed
  }
  VK_PIN_OK=1
fi

stage "fold consensus lane (IVC / canonicity / PoW-combiner soundness anchors)"
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release \
    --test specie_profile_pin \
    --test derive_bundle_gate \
    --test bundle_chain_conformance \
    --test bundle_bridge_conformance \
    --test perm_diff \
    --test aggregate_kats \
    --test aggregate_fixture_pins \
    --test nbits_to_target_gadget_vs_native \
    --test ring24_wrap \
    --test pow_combiner_gadget_vs_native \
    --test blake3_multiblock_vs_native \
    --test perm24_gadget_vs_native \
    --test history_gadget \
    --test cpu_layout \
    --test history_height_gate \
    --test canonical_bits_check \
    --test mutation_batch_bridge_soundness \
    --test fri_soundness_floor \
    --test inner_air_crosscheck \
    --test subext_algebra \
    --test arithmetic_subext_gate \
    --test poseidon2_koalabear_gate \
    --test release_accept_kats \
    --test batch_domain_mismatch \
    --test release_native_fold_parity \
    --test fold_bundle_abi \
    --test fold_ingress_panic_safety \
    --test wrap_r8_binding_gate \
    --test ring_slot_alias_adversarial \
    --test vd_pinning_adversarial \
    --test fold_poison_pill_fuzz \
    --test height_limb_binding \
    --test slot_opening_depth \
    --test u32_add_contract

run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release --lib

run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release --test bridge_op_ceiling_negative negative_body_is_well_formed_and_over_budget

stage "fold cdylib isolation boundary (only the specie_* C ABI is globally exported)"
"$ROOT/prover/fold/ci/cdylib_boundary.sh"
fi
fi

if [ "$TIER" = full ] && { [ "$SHARD" = all ] || [ "$SHARD" = fold ]; }; then
PROOF_TOTAL=0
PROOF_SELECTED=0
PROOF_FAMILY=fold
activate_proof_cache
stage "full tier: fold proof and soundness binaries"
par_tests "$ROOT/prover/fold/specie-fold" \
    --test height_limb_alias_lane \
    --test coinbase_funding_controls --test fork_activation_fold_negatives --test payload_execution_boundary \
    --test release_preproc_pin --test reg_descriptor_removal_preconditions \
    --test wrap_verifier_negatives --test wrap_transition_negatives --test server_roundtrip --test bridge_then_reorg \
    --test fold_step_weld_negatives --test alternative_placement_stateful --test bundle_entry_negatives \
    --test stateless_reorg_behavioral --test live_genesis_fixture --test canonicity_varying_difficulty --test preprocessed_pin_negative \
    --test history_classed_abi --test indexed_insert_obligations --test bridge_opfold_slot_pins \
    --test balance_direction_obligations --test mint_chain_weld_obligations --test pi_weld_gate_unit --test panic_unwind_pinned

par_tests "$ROOT/prover/fold/specie-fold" --test consensus_gate -- \
    classed_fold_step_out_of_rule_basefee_unprovable --exact --test-threads=1
par_tests "$ROOT/prover/fold/specie-fold" --test consensus_gate -- \
    --skip classed_fold_step_out_of_rule_basefee_unprovable --exact --test-threads=1

if [ "${GATE_HEAVY:-0}" = "1" ]; then
  stage "full tier: HEAVY fold acceptance (GATE_HEAVY=1; serial per binary, 115-146 GB peaks observed)"
  GATE_FOLD_PAR=1 par_tests "$ROOT/prover/fold/specie-fold" \
    --test block_from_body_roundtrip --test maturation_roundtrip -- --test-threads=1
  FOLD_HEAVY_OK=1
else
  GATE_FOLD_PAR=1 par_tests "$ROOT/prover/fold/specie-fold" --test block_from_body_roundtrip -- \
      two_output_coinbase_fold_stateless_matches_adapter_dev_fri --exact --test-threads=1
  echo "  SKIP     remaining heavy body/maturation acceptance — set GATE_HEAVY=1 to run both complete suites."
fi

if proof_selected block_from_body_roundtrip/durable_cache; then
run_cargo_tests "$ROOT/prover/fold/specie-fold" env -u SPECIE_FOLD_SAMPLE_CACHE cargo test --release --test block_from_body_roundtrip durable_cache_bake_store_then_load_and_prove_dev_fri -- --ignored
fi

if proof_selected fold_poison_pill_fuzz/isolated; then
poison_worker_stderr="$GATE_TMPDIR/poison-worker.stderr"
if ! run_cargo_tests "$ROOT/prover/fold/specie-fold" \
    env POISON_MEM_KB="${POISON_MEM_KB:-134217728}" POISON_STDERR="$poison_worker_stderr" \
    cargo test --release --test fold_poison_pill_fuzz poison_pill_fuzz_block_seam -- --ignored --show-output; then
  [ ! -f "$poison_worker_stderr" ] || cat "$poison_worker_stderr" >&2
  check_failed
fi

fi
proof_partition_done
fi

if [ "$TIER" = full ] && { [ "$SHARD" = all ] || [ "$SHARD" = bridge ]; }; then
PROOF_TOTAL=0
PROOF_SELECTED=0
PROOF_FAMILY=bridge
if [ "$SHARD" = bridge ]; then
  activate_proof_cache
fi
stage "full tier: bridge-in soundness suite + DIGACC valid⇔provable differential"
par_tests "$ROOT/prover/fold/specie-fold" --features fault-injection \
    --test bridge_dummychain_e2e \
    --test bridge_lock_roundtrip \
    --test mixed_block_tx_and_release \
    --test bridge_ramp_release_noop \
    --test bridge_op_ceiling_negative \
    --test release_bridged_effect_binding \
    --test release_bridged_component \
    --test bridge_op_from_bundle \
    --test release_vk_binding \
    --test batch_burn_wrap \
    --test bridge_block_wrap \
    --test fold_bridge_k32 \
    --test bridge_fold_weld_soundness
if proof_selected wire_block_tx24_differential/ignored; then
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release --test wire_block_tx24_differential -- --ignored
fi

if proof_selected release_digest_and_rogue; then
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release \
    --test release_bridged_digest_welds \
    --test rogue_translator_cross_chain_release \
    --test rogue_translator_burn_chain_weld
fi

if proof_selected composition_and_network; then
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release \
    --test consensus_composition \
    --test bridge_pi_weld_gate \
    --test fold_step_pi_weld_gate \
    --test network_binding_negatives
fi

if proof_selected cabi_network_and_atomicity; then
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release \
    --test cabi_network_and_atomicity -- --show-output
fi

par_tests "$ROOT/prover/fold/specie-fold" \
    --test bridge_regtest_maturation_fold \
    --test bridge_register_roundtrip \
    --test bridge_then_v1_noop_block \
    --test bridge_aggregate_identity_vk \
    --test release_bridged_aggregate \
    --test burn_wrap_shape \
    --test burn_verify_component \
    --test vk_commit_gadget \
    --test spike_witnessed_vk \
    --test release_e2e_kat
unset SPECIE_FOLD_CACHE_DIR
proof_partition_done
fi
report_failures
if [ "$PROOF_PLAN_ONLY" = 1 ]; then
  echo "prover_shard: PLAN $SHARD_LABEL $HEAD (no tests executed)"
  exit 0
fi
if [ "$TIER" = fast ]; then
  echo "  fold BAKES skipped (tier=fast): consensus_gate ~700s + canonicity_varying_difficulty 419s + server_roundtrip ~954s + maturation_roundtrip ~4min + durable_cache round-trip ~1030s."
  echo "  Run GATE_TIER=full for these fold bakes before a release."
fi

if { [ "$SHARD" = all ] || [ "$SHARD" = base ]; } && [ "$FAST_PHASE" != native ]; then
stage "optional fold-VK generator reproduction"
if [ "${VK_FRESH:-0}" = "1" ]; then "$ROOT/ci/check_vk_fresh.sh"; else echo "  (generator reproduction skipped; set VK_FRESH=1 to run it)"; fi

stage "optional op-stream differential corpus reproduction"
if [ "${OP_STREAM_FRESH:-0}" = "1" ]; then "$ROOT/ci/check_op_stream_corpus_fresh.sh"; else echo "  (corpus reproduction skipped; set OP_STREAM_FRESH=1 to run it)"; fi

stage "wrap-verifier mutation-matrix profile freshness"
"$ROOT/ci/check_wrap_matrix_fresh.sh"

stage "constraint extractor: eval-generated grouping algebra vs golden"
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test pq_w24_constraint_extract

stage 'Poseidon2 perm block: the export IS `emit_perm`, at every compression site'
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test pq_w24_perm_export --test pq_w24_perm_sites --test pq_w24_perm_model --test perm_block_gating_census

stage "component leaf-field census: every committed leaf field is bound into the hash"
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test component_field_census

stage "consensus differential: C++ authority <-> Rust reference"
DUMP_LOG="$GATE_TMPDIR/dumpcorpus.log"
if ! ( cd "$ROOT/prover/validity" && SPECIE_DIFF_CORPUS_OUT="$GATE_TMPDIR/differential_corpus.txt" cargo test --release --test consensus_differential differential_dump_corpus -- --ignored --nocapture > "$DUMP_LOG" 2>&1 ); then
  cat "$DUMP_LOG"
  check_failed
fi
cat "$DUMP_LOG"
grep -q "wrote differential corpus" "$DUMP_LOG" || {
  echo "  FAIL: differential_dump_corpus did not regenerate the corpus (no 'wrote' line)"
  check_failed
}
if ! cmp -s "$GATE_TMPDIR/differential_corpus.txt" "$ROOT/node/test/fixtures/differential_corpus.txt"; then
  diff -u "$ROOT/node/test/fixtures/differential_corpus.txt" "$GATE_TMPDIR/differential_corpus.txt" || true
  echo "  FAIL: committed differential corpus is stale"
  check_failed
fi
( cd "$ROOT/node/consensus" && make -j"$J" check-differential 2>&1 | tee >(cat >&2) | grep -E "====|rror|not found|No such|Segmentation" )
( cd "$ROOT/node/consensus" && make -j"$J" check-differential-abi 2>&1 | tee >(cat >&2) | grep -E "====|rror|not found|No such|Segmentation" )

CAPLOG="$GATE_TMPDIR/capvectors.log"
if ! ( cd "$ROOT/prover/validity" && SPECIE_CAPACITY_VECTORS_OUT="$GATE_TMPDIR/capacity_class_vectors.txt" cargo test --release --test capacity_class_vectors -- --ignored dump_capacity_vectors --nocapture ) > "$CAPLOG" 2>&1; then
  cat "$CAPLOG"
  check_failed
fi
grep -q "wrote capacity vectors" "$CAPLOG" || {
  echo "  FAIL: dump_capacity_vectors did not regenerate the vectors (no 'wrote' line)"
  check_failed
}
if ! cmp -s "$GATE_TMPDIR/capacity_class_vectors.txt" "$ROOT/node/test/fixtures/capacity_class_vectors.txt"; then
  diff -u "$ROOT/node/test/fixtures/capacity_class_vectors.txt" "$GATE_TMPDIR/capacity_class_vectors.txt" | head -20 || true
  echo "  FAIL: committed capacity vectors are stale against state_machine.rs"
  check_failed
fi
( cd "$ROOT/node/consensus" && make -j"$J" check-capacity-differential 2>&1 | tee >(cat >&2) | grep -E "====|rror|not found" )

if [ "$TIER" = full ]; then
stage "full tier: #[ignore]d soundness guards (deep sweeps + production-FRI 1000-tx e2e)"
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test consensus_differential differential_deep_sweep -- --ignored
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test pq_w24_tx_seam_fuzz seam_deep_sweep -- --ignored
run_cargo_tests "$ROOT/prover/validity" cargo test --release --test pq_w24_e2e_1000 w24_1000tx_production_total -- --ignored
else
  echo "  (fast tier: #[ignore]d soundness guards skipped; run GATE_TIER=full before a release)"
fi

report_failures
if [ "$FAST_PHASE" = all ]; then
green "JOINT GATE GREEN — C++/Rust/AIR differentials and classified KATs passed on this tree."
echo "       SCOPE: this is a PASSING-VECTOR result on this tree, not a domain proof. Cross-repo independence"
echo "       is a consumer contract and is only as strong as the last matching-revision execution of the"
echo "       node's production functions over the current export — which this gate does NOT run (no node"
echo "       adoption, no node ASERT, no node parse-boundary)."
fi
fi
if [ "$TIER" = full ] && { [ "$SHARD" = all ] || [ "$SHARD" = base ]; }; then
  [ "$VK_PIN_OK" = 1 ] || { echo "fold_vk_pin: missing successful production pin check" >&2; check_failed; }
  echo "fold_vk_pin: PASS 2/2 production circuits and metadata"
fi
if [ "$TIER" = full ] && [ "${GATE_HEAVY:-0}" = 1 ] && { [ "$SHARD" = all ] || [ "$SHARD" = fold ]; }; then
  [ "$FOLD_HEAVY_OK" = 1 ] || { echo "fold_heavy: missing successful acceptance run" >&2; check_failed; }
  if [ "$PARTS" = 1 ]; then
    echo "fold_heavy: PASS 2/2 serial acceptance binaries"
  else
    echo "fold_heavy: PASS assigned partition $PART/$PARTS"
  fi
fi
report_failures
if [ "$SHARD" != all ]; then
  echo "prover_shard: PASS $SHARD_LABEL $HEAD"
fi

if [ "$FAST_PHASE" != all ]; then
  echo "prover_phase: PASS $FAST_PHASE $HEAD"
fi
report_failures
