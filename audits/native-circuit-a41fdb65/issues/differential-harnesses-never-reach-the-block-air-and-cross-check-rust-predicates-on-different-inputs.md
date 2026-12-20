# The "C++ <-> Rust/AIR" differential harnesses never evaluate the block AIR, compare the executionRoot against a shim-written fold, and check most rejects on the C++ side only; their READMEs do not state these gaps

**Severity**: Info
**Impact**: No disagreement is shown. `full_block_diff` and `diff_consensus` are cited as cross-implementation agreement evidence, but they never run the committed block AIR or its constraints on a block. Several of their "cross-checks" compare the C++ node with code written inside the test shim, or with Rust predicates fed different inputs from the C++ case. A native/circuit disagreement in executionRoot op order, reject class, placement or any post-state value outside the five scripted roots would pass both harnesses, and their documentation does not say so.
**Validation Status**: Plausible
**Location**: `node/test/equivalence/full_block_diff/README.md:1-29`; `node/test/equivalence/full_block_diff/full_block_diff_test.cpp:493-595, 597-777, 779-790`; `node/test/equivalence/full_block_diff/rust_shim/src/lib.rs:112-213, 380-437`; `node/test/equivalence/diff_consensus/README.md:9-28`; `node/test/equivalence/diff_consensus/diff_consensus_test.cpp:685-822`; `prover/validity/src/air/base_fee_next_model.rs:1-7`; `prover/validity/src/air/block_tx24.rs:2962, 3091`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for` (lines 196-197)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/differential-harness-coverage` (line 197). This is a verification gap.
**In scope of audit?** Yes. The scope names "the full-block C++/Rust/AIR differential harness and the diff_consensus harness, read to judge what agreement they do and do not establish".

## Description

Sub-property 197 requires that the full-block C++/Rust/AIR differential and `diff_consensus` compare the values that matter (state root, ring root, history frontier, registry and nullifier roots, `bridgeOpDigest`, next base fee, reject class, coverage-relevant PIs), and that their gaps are known. Reading both harnesses shows this:

**`full_block_diff` (titled "Full-Block C++ <-> Rust/AIR Consensus Differential Harness")**
1. *No AIR evaluation.* No block trace is built and no `block_tx24` constraint is evaluated. The only "AIR" pieces are two native helpers:
   - `air::base_fee_next_model::{witness, check}` (`rust_shim/src/lib.rs:423-437`), which is "an integer witness model of the base-fee update rule as it is encoded inside the block AIR" that the AIR's `derive_base_fee` fragment "follows" (`base_fee_next_model.rs:1-3`). It is a hand model, not the constraints.
   - `air::block_tx24::bridge_op_digest_of_slots`, a native function the prover uses to fill the `PI_BRIDGE_OP_DIGEST` public input (`block_tx24.rs:3091`). It is not the in-circuit accumulator.
2. *executionRoot is compared against a fold written in the shim.* `fb_rust_producer_body_exec_and_bridge` builds its own op sequence: matured inserts, then per transaction inputs, outputs and the lock or register leaf, then releases above `AGG_LAG` with the last `txi`. It folds them with `exec_leaf_12_*` and `hash_two_n12` (`rust_shim/src/lib.rs:133-210`). The op order and the set of ops, which are the agreement question, are encoded by the test author in the shim. They are not taken from the AIR's op-digest accumulator or from a production Rust function. The C++ side (`BuildBlockOps` + `ComputeExecutionRoot`, `full_block_diff_test.cpp:562-564`) is production code. The C++ `payload_vbytes` is also recomposed in the test (`:588-592`) rather than taken from the node's `block_shape.hpp`.
3. *The "`validate_block` rule matrix" is not a same-input cross-check.* `fb_rust_state_machine_checks` evaluates four independent Rust predicates (`coinbase_outputs_valid`, `bridge_tx_position_reject`, `expiry_ok`, `v2_lock_change_floor_ok`) on scalar arguments the harness passes (`rust_shim/src/lib.rs:380-418`). It does not validate a block. In negative case 1 the Rust call gets `required_cb + 1`, `expiry = height - 1` and `change = FLOOR - 1`, values unrelated to the C++ block being rejected (`full_block_diff_test.cpp:702-737`). In negative case 2 the five fault cases (`CoinbaseWrongEmission`, `CoinbaseBadSalt`, `ExpiredTx`, `BridgeLockUnregisteredChain`, `BelowFloor`) are asserted on C++ only, and nothing on the Rust side runs (`:739-776`). The README nonetheless says it "cross-checks ... targeted fault cases ... against Rust `state_machine`" (`README.md:23-26`).

**`diff_consensus`**
4. *Chain replay is scripted ops, not blocks.* `CheckMultiBlockChain` (`diff_consensus_test.cpp:685-822`) drives C++ `LedgerState::create/spend`, `CoinbaseRing::pop/push`, `RegistryTree`, `apply_releases` and `HistFrontier` with harness-chosen operations, and compares five roots, the next base fee and the release rc with the Rust replay. It does not parse, validate or connect a block. Placement (assigned slots P1-P9, matured insert positions), transaction validity, ordering and header rules are not exercised. It runs only at `kRingDepth = 3` (regtest) and `kStateDepth = 12` (`:686-687`), never at the mainnet and testnet ring depth 7. Both sides are the C++ node structures and the Rust reference structures. Neither is the AIR.

**What neither harness compares**: any accept or reject of the committed block AIR, coverage-relevant PIs (header id, cumulative work, history anchor, network limbs), reject class beyond the placed-block codes and the release rc, and the executionRoot or `bridgeOpDigest` as the circuit computes them.

The harness READMEs list only covered surfaces and do not name these gaps. The full-block README's title claims AIR coverage. `formal/cbmc/README.md:4-7` cites `diff_consensus` as where "Cross-language C++ <-> Rust equivalence is verified directly". So the gaps are not known to a reader of the cited evidence. That the harnesses are never gated is already filed (`verus-cbmc-differential-evidence-stale-pins-and-never-gated`). This issue is about what they would establish when run.

## Attack Scenario and Steps

This is a verification gap. An illustrative escape:
1. A change reorders the block AIR's op-digest accumulator, for example placing the v2 lock-reserve leaf before the transaction's outputs, together with the native `exec_root` path the prover uses. It does not touch C++ `BuildBlockOps`.
2. `full_block_diff` still passes. Its Rust side is the shim's own hand-written order, which still matches C++. It never evaluates the AIR.
3. `diff_consensus` still passes, because it never computes an executionRoot.
4. Native and circuit now disagree on `executionRoot` for every block with a v2 lock. That is a completeness gap: no honest prover can produce a proof for that block that the node accepts. The harnesses that are cited as full-block C++/Rust/AIR evidence would not show it. Other lanes might catch it, such as the conformance `execution_kats.json` and `pq_w24_exec_digest_vs_circuit`, but those are not what is cited here.

**Attack Requirements and Assumptions:**
- A regression or deliberate change on one side. These harnesses are evidence, not enforcement.

## Impact on Users

None directly. Auditors and maintainers relying on these harnesses as cross-implementation agreement evidence get much less than the titles and READMEs suggest.

## Technical Details / Code Analysis

`node/test/equivalence/full_block_diff/rust_shim/src/lib.rs:399-418` (the Rust "validate_block" counterpart):
```rust
    let mut flags = 0u32;
    if coinbase_outputs_valid(cb, required_cb) {
        flags |= 1 << 0;
    }
    if bridge_tx_position_reject(vers).is_some() {
        flags |= 1 << 1;
    }
    if expiry_ok(expiry_h, height).is_ok() {
        flags |= 1 << 2;
    }
    if v2_lock_change_floor_ok(v2_change).is_ok() {
        flags |= 1 << 3;
    }
```

`node/test/equivalence/full_block_diff/full_block_diff_test.cpp:741-748` (C++-only negative cases):
```cpp
    if (specie_core::validate_block(make_cb(req_cb + 1), good_txs, st, params, fx, &sub, &reg) !=
        specie_core::BlockReject::CoinbaseWrongEmission)
      Diverge("cpp_bad_cb_emission", "expected CoinbaseWrongEmission");
    auto bad_salt_cb = good_cb;
    bad_salt_cb[0].salt[0] ^= 1;
    if (specie_core::validate_block(bad_salt_cb, good_txs, st, params, fx, &sub, &reg) !=
        specie_core::BlockReject::CoinbaseBadSalt)
      Diverge("cpp_bad_cb_salt", "expected CoinbaseBadSalt");
```

`node/test/equivalence/full_block_diff/rust_shim/src/lib.rs:148-158` (exec-root fold composed in the shim):
```rust
    for tx in &txs {
        txi += 1;
        for inp in &tx.inputs {
            let cm = commitment_of_12(c, inp.amount, &inp.owner, &inp.salt);
            let leaf =
                exec_root_w24::exec_leaf_12_txbound(c, OP_INPUT_DELETE, txi, inp.idx, &cm);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
```

`node/test/equivalence/diff_consensus/diff_consensus_test.cpp:686-687`:
```cpp
  constexpr size_t kRingDepth = 3;
  constexpr int kStateDepth = 12;
```

## Reproduction

None (no toolchain). Confirming fault injection: in a throwaway copy, swap the order of the lock-reserve leaf and the output leaves in `block_tx24`'s op-digest accumulator and in the prover's native op list. Then run `bash node/test/equivalence/full_block_diff/run.sh` and `bash node/test/equivalence/diff_consensus/run.sh`. The prediction is that both pass while `prover/validity` `pq_w24_exec_digest_vs_circuit` or the node's aggregate verification against a freshly proven block fails. A second injection: change C++ `validate_block` to return `TxInvalid/ExpiredTx` one height late. `full_block_diff` still passes, because its Rust `expiry_ok` call is never given the C++ block's expiry.

## Recommendations

- Rename the full-block harness, or extend it: build the `block_tx24` trace for the generated block, run the AIR constraint checker (the debug constraint evaluator the prover already has), and compare the resulting PIs with the C++ `executionRoot`, `bridgeOpDigest`, next base fee and accept or reject.
- Make the `validate_block` matrix same-input: run the Rust `state_machine` block validator on the same block, and compare reject classes, for every fault case.
- Drive `diff_consensus` chain replay from real block bodies through the node's connect path at both ring depths (3 and 7) and the production state depth.
- Add a "Not covered" section to both READMEs listing the omissions above, and correct `formal/cbmc/README.md:4-7`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
