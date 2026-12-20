# Sub-property Audit Run: aggregate PI binding children (header-to-transition, coverage window, proof-byte independence, wire acceptance)

**Batch**: `security-properties.md#aggregate-public-input-binding-agreement`, children 3-6.

Each child was argued directly from the code it names. The ticked parent's verdict was not used as a premise.

## Items audited
- A (Header-to-transition binding inside the aggregate): the argument closes. In the production classed step (`canonicity.rs:build_cyclic_ivc_canonicity_classed`, lines 890-960 and 1122-1183), each of the following is welded to the same `pow_words` limbs that `c_pow_hash_combiner` hashes into `id_latest`, in `Header::serialize` / `CBlockHeader::Serialize` byte order with canonical root limbs:
  - the block AIR's new state root
  - the ring update's new root
  - the execution-root PI
  - `bridge_root(reg_latest, null_latest, bridgeOpDigest)`
  - the 2-limb base fee (upper limbs forced to zero)
  - the parent id
  - the authenticated height

  No issue.
- B (Coverage-window agreement): the argument closes for agreement with the aggregate's height semantics:
  - The aggregate height PI equals the number of folded blocks, which equals `A.nHeight`; the verifier binds it to `A->nHeight`.
  - `AggproofVerdict` exempts `N <= AGG_LAG`, so the floor `N-AGG_LAG` is at least 1, and it compares `A->nHeight` from same-branch cursors (`OnSameBranch` is the ancestor relation in both directions).
  - The release ramp is `h <= AGG_LAG` on both sides.

  A node-internal asymmetry (the store-scan fallback considers only strict ancestors) is recorded as out of scope, not filed.
- C (Proof-byte independence): the argument closes:
  - The node keys aggregates by block id, never by bytes.
  - The only byte comparisons (`node_context.cpp:4554, 4594`) check that stored bytes are the bytes just verified. That check fails safe.
  - Prover caches are keyed by statement (nBits) or by circuit.
  - The per-block-id store slot is sound because every carried PI the next step consumes is determined by the verified header chain (sub-leaf below).

  No issue.
- D (Aggregate wire acceptance agreement): the argument closes for wire acceptance:
  - Every production verify path ends in `decode_aggregate`. These are in-process `FoldVerifier`, daemon `VerifierClient` → `serve_verify` / `serve` OP_VERIFY, and the history receipt.
  - `decode_aggregate` checks, in order, the size cap, magic, version, then canonical re-encode. plonky2 `verify` checks the PI count.
  - The outer caps (p2p `MAX_AGGPROOF_BYTES`, `AggregateStore`) use the same `MAX_AGG_SIZE`.
  - The remaining verdict-class divergence (rc 1/2 remapped by the daemon, `rulesVersion` ignored) is the existing issue `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`. I did not re-file it.
  - The mock verifier is REGTEST-only.

## Items deferred
- None.

## Items skipped
- None.

## Issues filed
- None new. D depends on the existing `issues/plausible/daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs.md`.

## Sub-leaves identified
- Inside A: `In-circuit header byte reconstruction is canonical`. Root limbs go through `c_canonical_msg_word` (31-bit split plus the `c_assert_lt_p_band` check that rejects values ≥ p). Every other limb is a 16-bit `split_le`. So each `pow_words` vector has exactly one byte string, and it equals `Header::serialize` (offsets checked by hand: limbs 1-2 nVersion, 3-18 hashPrev, 19-34 payloadRoot, 35-40 nTime/nBits/nNonce, 41-52 stateRoot, 53-58 rulesVersion/extraNonce, 59-94 ring/exec/bridge roots, 95-98 baseFee). The argument closes.
- Inside A: `Every transition output is welded to its header limb`. The argument closes (details in the argument summary).
- Inside C: `Carried public-input determinism`. Every PI the next fold step consumes but the external verifier does not check is a function of the verified header chain (under Poseidon2/BLAKE3 collision resistance). Those PIs are `q_latest`, `reg_latest`/`null_latest`, `bf_lo`/`bf_hi`, `pl_latest`, `load_latest` and `hist_peaks`. So two distinct valid aggregates for one block id are interchangeable as `prev_agg`, and first-verified-wins storage per block id is sound. The argument closes. It relies on `payload_vbytes`/`block_load` being count-determined (`block_tx24.rs:3174-3208, 3662-3664`), with the counts fixed by the execution leaves and the ring leaf.
- Inside D: `Single decoder on every verify path`. The argument closes (details in the argument summary).

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, and the full `security-properties.md`.
- `failure-modes.md`:
  - § Aggregate public-input binding disagreement (268-281)
  - § Header roots not bound to computed post-state (58-62)
  - constant-literal item (21)
  - untrusted proof shape (370)
- `spec-statements.md`:
  - `#rule-aggproof-coverage`
  - `#rule-aggproof-external-verifier`
  - `#rule-aggproof-deferral`
  - `#def-aggwire`
  - `#prooffhandling-gate`
  - `#chainagg-pow-work`
  - the §proofs statement at line 691 (R', Q', executionRoot, bridgeRoot, baseFee, height and linkage bound inside the aggregate)
- Prior runs used as research only: `capclass-select-bounds-aggpi-external-steplink-children.md` and `bridge-capclass-aggpi-history-parents.md`. Existing issue: the daemon rc remap.
- Code:
  - Prover:
    - `prover/fold/specie-fold/src/canonicity.rs` (560-611, 649-1206)
    - `gadgets.rs` (140-260, 380-520)
    - `abi.rs` (55-200, 425-475, 600-660)
    - `encoding.rs`
    - `server.rs` (40-190, 270-320)
    - `vk.rs` (288-345)
    - `fold_core.rs` and `pipeline.rs` cache declarations
    - `prover/validity/src/header.rs` (1-250)
    - `air/block_tx24.rs` (PI layout 2800-2845; DACC/BDACC 3800-3830; payload/load 3630-3664)
    - vendored plonky2 `util/serialization/mod.rs` (`read_proof_with_public_inputs`, `read_field_vec`) and `plonk/validate_shape.rs`
  - Node:
    - `node/src/chainstate/block.cpp` (`Serialize`, `GetHash`) and `blake3_pow.cpp` (`PowWords`/`PowDigest`)
    - `node/consensus/ledger.hpp` (`BASE_FEE_MAX`)
    - `node_context.cpp`:
      - 545-562 (gate)
      - 781-799 (restart restore)
      - 4081-4294 (branch, cursors, verdict)
      - 4360-4400 (inputs)
      - 4448-4663 (coverage height, relay ingest, erase, commit)
      - 4885-4947 (producer adoption)
      - 5030-5047
      - 5197-5223 (tip serving)
    - `node_producer_env.hpp:Commit`
    - `aggregate_verifier.hpp`, `aggregate_verifier_fold.cpp`, `prover_client.cpp` (730-870)
    - `aggregate_store.cpp`
    - `p2p/net_processing.cpp` (3359-3435)
    - `chainstate_manager.cpp:PassesCoverageGate`
    - `init.cpp` aggproof and mock gating

## Argument summary

### A: Header-to-transition binding inside the aggregate
**Claim (strongest reading).** For every block folded into a valid aggregate, each of the following must be a limb of that block's header bytes, and those bytes must be the BLAKE3 preimage of the identifier the aggregate carries for the block:
- the state root output by the block AIR / transition
- the ring root output
- the execution root
- the bridge root (from the bridge aggregate's latest registry/nullifier roots and the block's `bridgeOpDigest`)
- the base fee
- the height the block AIR used
- the parent identifier

For the tip, that identifier is `id_latest`, which the node checks. For intermediate blocks, it is the next step's `hashPrev`. The adversary is any prover choosing witnesses.

1. **Header limb stream.** `pow_words` is 108 virtual targets (`canonicity.rs:890`):
   - `[0] = DOM_POW` is pinned.
   - `[99..108)` are forced to zero.
   - Each non-root limb is split into 16 bits twice (lines 897-900, and again in the combiner).
   - nVersion and rulesVersion are pinned to the constants (901-910).

   This is the circuit's model of `Header::pow_words` (`header.rs:140-187`), which the node mirrors in `blake3_pow.cpp:PowWords`. The offsets PW_OFF_* = 1, 3, 37, 41, 53, 59, 71, 83, 95 equal the limb order of the serializer.
2. **Identifier from the same limbs.** `c_pow_hash_combiner` (`gadgets.rs:453-513`) computes the identifier from the same limbs:
   - It computes `digest = c_pow_fold(pow_words)`, the left fold with `c_perm24`, which is the same shape as `Header::pow_digest`.
   - Its BLAKE3 preimage is DOM_POW_OUTER as big-endian bytes, PREFIX_LEN=292 as little-endian bytes, then for limbs 1..98 their little-endian bytes (4 bytes per root limb via `c_canonical_msg_word`, 2 bytes per other limb), then the 12 digest limbs as canonical 4-byte little-endian words.

   That is byte-for-byte `Header::pow_hash` / native `PowHash`, given that `CBlockHeader::Serialize` (`block.cpp:40-55`) writes the same fields at the same offsets (nVersion LE32, hashPrev raw, payloadRoot raw, nTime/nBits/nNonce LE32, stateRoot 48 raw, rulesVersion LE32, extraNonce LE64, ring/exec/bridge 48 raw, baseFee LE64).

   `id_groups` (938-940) takes 16-bit groups of the BLAKE3 output words. This matches `id_groups_kb` (`id[2g] | id[2g+1] << 8`) as used by the verifier.
3. **Canonicity of the byte reconstruction.** KoalaBear p = 2^31 − 2^24 + 1 < 2^32, so a raw 32-bit split of a root limb would have an alias x+p. `c_canonical_msg_word` instead splits to 31 bits, and `c_assert_lt_p_band` forbids bits 24..30 all set together with a nonzero low 24 bits, which is exactly the range ≥ p. Bit 31 is the constant 0. Non-root limbs are 16-bit, so their decomposition is unique. Hence `pow_words` determines a unique byte string. The node rejects non-canonical root limbs (`PowWords` returns nullopt, and `GetHash` gives the null id), so there is no native header whose bytes the circuit could not reproduce.
4. **Transition outputs welded to the limbs** (classed step, the production builder per `vk.rs:337`):
   - **stateRoot.** `pow_words[41..53) == new_root`, where `new_root` is the class-muxed block PI `[12..24)` (912). `r_latest` is welded to the same `new_root` (965).
   - **ringRoot.** `pow_words[59..71) == ring_q_new` (913). `ring_q_new` is the new root of the ring Merkle update whose leaf_new / leaf_old are welded to the block's coinbase and matured PIs (873-888). `q_latest` is also welded to `ring_q_new` (986).
   - **executionRoot.** `pow_words[71..83) == op_digest`, the block PI at `3*N2+6`. In the AIR that PI is the last-row `DACC` accumulator, the `def:execroot` fold (`block_tx24.rs:3811-3817`), not the bridge digest (which is `BDACC` → `PI_BRIDGE_OP_DIGEST`). The variable name `op_digest` is misleading, but the weld is correct.
   - **bridgeRoot.** `pow_words[83..95) == c_bridge_root(reg_latest, null_latest, PI_BRIDGE_OP_DIGEST)` (1134-1142). The structure is P(P(P(reg‖null)‖DOM‖0)‖digest), matching the native `BridgeRoot(bd)`. `reg_latest`/`null_latest` are the bridge aggregate's outputs when the digest is nonzero, otherwise the entering roots (`gadgets.rs:165-204`).
   - **baseFee.** `pow_words[95..99)` == the muxed block PI `PI_FEE..+4` (920-927), and limbs 97 and 98 are asserted zero (1177-1178). The header carries a u64, but native `BASE_FEE_MAX = 2^32−1` (`ledger.hpp:116`), so for every node-valid header the high limbs are zero. There is no completeness loss. `bf_lo/hi_latest` are welded to the same limbs.
   - **Height.** The header has no height field. `new_height = condition·inner_height + 1` (1084). The block AIR's `PI_HEIGHT` limbs are welded to the canonical bits of `new_height` (`c_bind_height_limbs`, 1106-1120). The same bits drive the ring slot (1108-1110) and the bridge aggregate's height (1143-1156). Height is therefore bound to the header chain through parent linkage (next bullet).
   - **Parent linkage.** `pow_words[3..19)` == `cond ? inner.id_latest : id_initial` (1054-1060). A restart can only fold a child of the genesis id (it sets `new_height = 1`).
5. **Composition.** The verifier binds `id_latest` to `pow_hash(A header)` from the node's index (`abi.rs:157-161`). By (2)–(4), every root, the base fee and the parent id of A's step are A's header fields. By induction through `hashPrev`, each earlier step's header is the node's ancestor header at the same height, under BLAKE3 collision resistance. Each such step's transition outputs are welded to that header's limbs. The argument closes.
6. **Residual dependencies.** These are argued in other subtrees:
   - The in-circuit BLAKE3 and Poseidon2 compute the native functions.
   - The block AIR's `PI_FEE` equals the derived base fee.
   - `payloadRoot` is a native-only obligation, by design.
   - The unclassed `build_cyclic_ivc_canonicity_direct` (`canonicity.rs:380-611`) binds height by field reconstruction only (580-583). It is not the pinned production VK (only `derive_fold_fixed_point_classed` builds the designated circuit), so it is noted, not filed.
7. **Failure-mode cross-check** (`failure-modes.md` 58-62):
   - Computed root never compared to the header: refuted (all four roots and the base fee are welded).
   - Header limbs not connected to outputs: refuted.
   - Root rewritten before comparison: the verifier parses the node's serialized header bytes directly.
   - Non-canonical alias: refuted by the band check.
8. **How to confirm.** Write a Rust unit test over the classed targets:
   - (a) Set a witness whose `pow_words[EXECROOT]` differs from the block PI and assert that proving fails.
   - (b) Set a root limb's 31-bit decomposition to represent x+p and assert that the band check fails.
   - (c) For random headers, assert that in-circuit `id_groups` equals `id_groups_kb(Header::pow_hash)`.

   For a fault injection, delete the `pow_words[PW_OFF_EXECROOT]` connect and run the fold KAT suite. It should still pass, which shows the weld is the only enforcement and that the KAT suite does not catch its removal.

### B: Coverage-window agreement
**Claim.** The node treats a block B at height N > AGG_LAG as coverable exactly when it holds an aggregate, verified against A's index entry, for a block A on B's branch with `height(A) ≥ N − AGG_LAG`. Here "height(A)" must mean the same thing as the aggregate's height PI, and blocks with N ≤ AGG_LAG are exempt. The release ramp (`h ≤ AGG_LAG`) must be the same boundary on both sides.

1. **Aggregate height semantics.**
   - In-circuit `height = condition·inner + 1`. A restart (`condition = 0`) forces `hashPrev = id_genesis`, so height counts headers from genesis, and genesis is height 0.
   - The verifier requires `pis[72] == A->nHeight` (`abi.rs:168-170`; the input comes from `DeriveAggVerifyInputs`/`VerifyAggregateForAncestor`, `node_context.cpp:4366, 4399`).
   - `hist` bounds height below 2^24 (bits 24..30 are zero), so `as_canonical_u32` is exact.

   So "aggregate height" = `A.nHeight` = node height.
2. **Window.** `AggproofVerdict` (`node_context.cpp:4217-4294`):
   - `N ≤ AGG_LAG` → exempt.
   - `floor_h = N − 6 ≥ 1`.
   - Covered if `CoverageForBranch(B) ≥ floor_h`, else it scans ancestors N−1..floor_h.
   - This matches `#rule-aggproof-coverage` and `#prooffhandling-gate` (short-circuit before the floor, so `-1` never satisfies a non-positive bound).

   AGG_LAG = 6 in `consensus_constants.h:102`, `ledger.hpp:33` and `state_machine.rs:39` (static_asserts pin the node copies to `specie_core`).
3. **Same branch.** `OnSameBranch(a, b)` is true iff the lower block is the ancestor of the higher at its height (4081-4086), which covers A=B, A an ancestor of B, and B an ancestor of A. `CoverageForBranch` applies it to both cursors, and the cursors advance only in `NoteAggregateAdopted`. Its callers are:
   - restart restore (rc 0)
   - the verdict scan (cache plus `Has`, or rc 0)
   - relay ingest (rc 0, or re-verified held bytes)
   - producer adoption (rc 0 on the top fold)
4. **Gate wiring.**
   - `SetCoverageGate` (552-561) uses `AggCovered(AggproofVerdict(&index, true))`.
   - `PassesCoverageGate` (`chainstate_manager.cpp:739-744`) returns true for latched blocks. A block is latched only after it has passed the gate and connected. The same-branch relation is immutable, so the latch does not widen coverage.
   - Enforcement cannot be turned off on value-bearing networks (`init.cpp:355-357`).
5. **Release ramp.** The native code rejects releases at `height ≤ AGG_LAG` (`SubmitBlock` 2866, prescreen, the commit path). The AIR requires `h − (AGG_LAG+1)` to be a 29-bit nonnegative value on release rows (`block_tx24.rs:4042-4051`). The fold refuses ramp releases in `parse_block_body`/`build_real_bridge_aggregate`. Same boundary on both sides.
6. **Gap found, out of scope.**
   - **Store-scan asymmetry.** The store-scan fallback (4248) considers only strict ancestors N−1..floor_h, whereas the cursor path and the spec also accept A = B and descendants. After a restart, restore walks only the active chain (781-799). So a stored, ingest-verified aggregate for a not-yet-activated B, or for a descendant of B, is not found until a peer re-supplies it; the already-held path then re-verifies and adopts it.
   - This is conservative: it never grants extra coverage. It is a node-liveness matter, not a native-versus-circuit disagreement, so it is not filed (see Out-of-scope observations).
   - **How to confirm.** In a unit test, store a valid aggregate for B at N > 6 with no cursor, then assert that `AggproofVerdict(B)` is Pending.
7. **Failure-mode cross-check** (`failure-modes.md` 273):
   - Count-vs-height semantics: equal (item 1).
   - Same-branch definition: matches.
   - Hard-coded AGG_LAG literals: pinned.

### C: Proof-byte independence
**Claim.** No node or prover decision does any of the following:
- treat two byte-different aggregates or proofs with the same statement as different statements
- treat two byte-equal objects as interchangeable across different statements
- require a re-proved object to byte-match a stored one

All acceptance must be decided by verification under the designated key plus the PI bindings.

1. **Node keys.**
   - `AggregateStore` files, `m_agg_verified_ancestors`, the cursors, inv/getdata (`MSG_AGGPROOF`, keyed by ancestor hash) and `AGG_ALREADY_HELD` are all keyed by block id or `CBlockIndex*`, never by aggregate bytes or a hash of them.
   - The p2p handler's request decision compares heights (`net_processing.cpp:3238`).
2. **Byte comparisons that do exist.** There are two: `now_held == held_agg` (4554) and `held == agg` (4594). Each asks whether the bytes in the store are the bytes that were just verified, before setting the verified flag for that block id. If an honest, byte-different aggregate raced in, the result is no adoption from this message. The held bytes stay unflagged and are verified later by `AggproofVerdict`. That outcome fails safe (no false coverage) and is transient. Neither comparison assumes reproducibility.
3. **Canonical-encoding check.** The `decode_proof_canonical` round-trip compares an object with its own re-encoding. It removes malleability; it does not compare two proofs.
4. **Stale-flag safety.** The verified flag is cleared on every byte change:
   - `CommitAggregate` erases the flag and the cursors.
   - `EraseProvablyBadAggregateAt` erases it.
   - The relay writes only when the slot is not yet held.

   Verification inputs are derived from immutable index fields (header, `nHeight`, `nChainWork`), so a cached verdict stays valid for that index entry.
5. **Prover caches.**
   - `work_proofs: HashMap<u32 nBits, proof>` (`fold_core.rs:36`) is keyed by the value that fully determines the work statement (target and work).
   - The dummy identity bridge aggregate is block-independent, because the domain binding is skipped when the digest is zero (`gadgets.rs:209-233`).
   - The `OnceLock` caches in `pipeline.rs` hold circuit data.
   - The fold bake cache is checked by VK digest.
   - The ABI's held-aggregate (rc 6) path returns the output of the step just proved; it does not re-prove.

   No cache returns a proof for a different statement.
6. **Interchangeability of valid aggregates** (sub-leaf). First-verified-wins per block id is sound only if every valid aggregate for A gives the next step the same carried values. The external verifier binds R, the id, cum work, height, network and the history anchor. The remaining consumed PIs are each bound as follows:
   - `q_latest` → ringRoot limbs (A1)
   - `reg_latest`/`null_latest` → bridgeRoot limbs under Poseidon2 collision resistance
   - `bf_lo/hi` → baseFee limbs
   - `hist_peaks` → a function of the ids
   - `pl_latest`/`load_latest` → `payload_vbytes(n_cb, shapes, n_rel)` and `block_load(...)`. These are count-determined formulas, with the counts fixed by the execution leaves (`tx_index`, op type) and the ring leaf (`has2`).
   - `q_initial`, `reg_initial`, `null_initial` → pinned constants.

   Hence any valid aggregate for A works as `prev_agg` for A+1. The argument closes.

   **How to confirm.** Prove A twice (bytes differ under nondeterministic grinding), check that both verify, then fold A+1 from each.
7. **Failure-mode cross-check** (`failure-modes.md` 275):
   - Equality on proof bytes: only the self-consistency checks in (2).
   - Cache or dedup keys: statement or id only.
   - Re-prove and compare: none found on any node or prover decision path. (Conformance KAT regeneration may byte-compare, but that is evidence tooling, not a decision.)

### D: Aggregate wire acceptance agreement
**Claim.** Each node verify path accepts or rejects any byte string identically on the wire-level checks. The paths are:
- in-process `FoldVerifier`
- daemon `VerifierClient` → `specie-proverd` (verify socket and main socket)
- the relay pre-checks
- the store read/write caps
- the history-receipt verify
- the REGTEST mock

The wire-level checks are framing (`SAGG`), version `0x01`, size ≤ `MAX_AGG_SIZE` = 524288, and the canonical proof encoding (`#def-aggwire`).

1. **Single decoder.**
   - `verify_aggregate_impl` (`abi.rs:104-133`) is the only verify core. It is reached from `specie_verify_aggregate` and from `specie_verify_history_receipt` (`abi.rs:269`).
   - `FoldVerifier::Verify` calls it with the bytes unchanged.
   - Both daemon OP_VERIFY handlers (`server.rs:122-160`, 287-307) call `specie_verify_aggregate` on a length-prefixed copy.
   - `decode_aggregate` (`encoding.rs:42-56`) checks, in order:
     1. size cap
     2. magic
     3. version
     4. `decode_proof_canonical` (parse against `vk.common` under `catch_unwind`, then `to_bytes() == bytes`)
   - `vk.verify` then calls `validate_proof_with_pis_shape`, which requires `public_inputs.len() == common.num_public_inputs` (`validate_shape.rs:23`). This closes the gap that the PI length is read from the stream (`read_proof_with_public_inputs` reads `pi_len`). The vendored `read_field_vec` does not pre-allocate.
2. **Outer caps use the same constant.** p2p `MAX_AGGPROOF_BYTES = MAX_AGG_SIZE` (`net_processing.cpp:103, 3383`), and `AggregateStore::Write/Read/Size` (`aggregate_store.cpp:39, 92, 117`) use it too. Rust `MAX_AGG_SIZE` is test-pinned to `conformance/consensus_constants.json`. The daemon's `MAX_FRAME` = 128 MiB is a superset and sits in front of the same decoder. Every node caller pre-caps at 512 KiB, so the daemon's u32 length field cannot truncate.
3. **`AggregateInputsWellSized`.** It does not size-check the aggregate. That is harmless: the aggregate length is passed explicitly and capped in `decode_aggregate`. Its checks on header, cum-work, root and id sizes run identically in `FoldVerifier` and `ProverClient::Verify`.
4. **Verdict-class divergence** (already filed). Empty aggregate: `FoldVerifier` gives rc 1 (Invalid, peer penalised), while the daemon gives op status 1, which becomes -1 (TransientUnavailable). Also, the daemon ignores `rulesVersion`. Both are in `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`. The p2p oversize pre-check gives NotSupplied with no penalty, versus rc 3 (Invalid) at the ABI. Both are reject verdicts and only peer scoring differs. Not filed.
5. **Mock verifier.** It accepts a 32-byte BLAKE3 sentinel without `SAGG` framing, which is a different wire acceptance. `EnableMockVerifier` returns false off REGTEST, and `init.cpp:525-534` turns `-provemock`/`-verifymock` into InitError there. Not reachable on value-bearing networks.
6. **Known pending rebake.** Recorded once as known: the checked-in `fold_vk.bin/json` and verifier profile predate the 23/59/62 recursion-profile raise. I did not examine it further.
7. **How to confirm.** Write a differential test that feeds the same vectors through `FoldVerifier`, `VerifierClient`+daemon and the p2p handler, and asserts equal `ClassifyAggCoverage` classes. The vectors are:
   - empty
   - 524289 bytes
   - `SAGh`
   - version 2
   - KAT plus one trailing byte
   - KAT with a cap limb v+p
   - KAT with a PI limb v+p
   - a KAT with `pi_len` + 1

   Only the empty vector should differ, which is the existing issue.

## Unanchored findings
- None.

## Out-of-batch findings
- None new. Related existing issues: `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs` (D) and `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table` (it affects every verify on mainnet; not re-filed).

## Out-of-scope observations (node liveness, not native-versus-circuit; not filed)
- **Store-scan omits A=B and descendants** (`node_context.cpp:4248`), and restart restore walks only the active chain. A held, verified aggregate for a not-yet-activated block stays unused after restart until a peer re-sends it. Fails safe.
- **An unverifiable held aggregate blocks a valid relayed one.** In `VerifyStoreAggImpl`'s already-held path (4518-4545), if the held bytes fail verification, the function returns `AGG_ALREADY_HELD` without verifying the incoming bytes and without erasing the held ones. Only `AggproofVerdict(erase_bad=true)` erases, and it scans strict ancestors only, so a bad held aggregate for the best-header block itself is never erased by the gate. Only local code writes unverified bytes (`CommitAggregate` from the local producer), and an unreadable or over-cap file behaves the same way (`Has` is true, `Read` fails, so `AGG_ALREADY_HELD`). No remote attacker path. Bears on the unaudited sibling "Only verified aggregates count as coverage".
- **`CommitAggregate` overwrites a verified relayed aggregate.** It replaces it with unverified local bytes, clears the flag and steps `m_agg_active` back (4637-4663). This is possible when a relay lands between the producer's `Assemble` and `Commit` for the same H. Coverage regresses until `ProduceBundleUpTo` verifies the top fold. Same sibling.

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**:
  - Under `#aggregate-public-input-binding-agreement/proof-byte-independence`: `Carried public-input determinism — every public input the next fold step consumes but the external verifier does not bind (ring, registry and nullifier latest, base-fee triple, history peaks) is a function of the verified header chain, so any two valid aggregates for one block are interchangeable`.
  - Under `#header-to-transition-binding-inside-the-aggregate`: `In-circuit header serialization is canonical and equals the native header encoding` (repeats an earlier run's proposal; this run confirmed it).
- **To `failure-modes.md`**:
  - `Coverage predicate implemented more than once (cursor path, store-scan fallback, restart restore) with different same-branch extents (strict ancestors within the window vs A=B and descendants).`
  - `A held aggregate that fails verification blocks ingest of a valid aggregate for the same block id (already-held path returns without verifying the incoming bytes).`
  - `Locally produced aggregate overwrites a verified aggregate for the same block id, regressing coverage.`
  - `Misleadingly named weld (op_digest welded to the executionRoot limbs): a refactor that takes the name at face value would weld the bridge-op digest instead.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/canonicity.rs` lines 890-960 (`pow_words` welds to state/ring/exec roots and base fee; nVersion/rulesVersion pins; PoW predicate)
  - `prover/fold/specie-fold/src/gadgets.rs:c_canonical_msg_word` / `c_assert_lt_p_band`
  - `prover/validity/src/header.rs:Header::pow_words` / `pow_hash`
  - `node/src/chainstate/blake3_pow.cpp:PowWords` / `PowDigest` / `PowHash`
  - `node/src/node/node_context.cpp:OnSameBranch` (4081-4086)
  - startup aggregate restore (781-799)
  - `LatestAggregateTip` (5197-5223)
  - `node/src/node/node_producer_env.hpp:Commit` (157-185)
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/validate_shape.rs` (PI count check) and `util/serialization/mod.rs:read_proof_with_public_inputs` (PI length read from the stream)
- **To `spec-statements.md`**: `def:powdigest`'s limb order and canonical-root requirement (the source of PW_OFF_*), if not already extracted.

## Missing from targets
- No new entries. A cargo/cmake toolchain is still needed to run the confirmation tests named above (already recorded in `missing.md`).

## Ambiguities / uncertainties
- A, and the C sub-leaf, assume that in-circuit BLAKE3 and Poseidon2 match the native functions, and that the block AIR's `PI_FEE`, `PI_PAYLOAD_LEN` and `PI_BLOCK_LOAD` follow the native formulas. Both are argued in other subtrees.
- B: I read "the ramp exemption" both as the coverage exemption for N ≤ AGG_LAG and as the release ramp. Both agree.
- D: I treated the regtest mock as out of production scope, per the property's test-code exclusion and its REGTEST-only runtime gate.
