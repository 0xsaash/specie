# Sub-property Audit Run: capacity-class and aggregate-PI children (selection, bounds, external bindings, step linkage)

**Batch**: `security-properties.md#capacity-class-agreement` children 2-3 and `#aggregate-public-input-binding-agreement` children 1-2.

## Items audited
- A (Class set and selection agreement — the node's top class and class set equal the classes the fold can verify, and the smallest fitting class is selected and bound in-circuit): the argument closes for the class set and for verdict agreement. Selection minimality is not bound in-circuit; it is consensus-neutral today, filed at Info as `fold-class-selector-not-bound-to-smallest-fitting-class`.
- B (Class bounds support circuit arithmetic — the class bound the node enforces is sufficient for the circuit's no-wrap and segment-count assumptions): the argument closes. Every in-circuit accumulator and range decomposition I could locate is integer-exact for any ≤ 4095-segment trace, and node-valid blocks stay within each carry/range window. No issue.
- C (External verifier bindings — the node supplies and checks the genesis root and identifier, the covered block's stateRoot, hashPow and height, native cumulative work, network_id and root(F_1) from its own chain, with the public-input count and cyclic VK data pinned): the argument closes on testnet and regtest, citing `abi.rs:verify_aggregate_impl` and `node_context.cpp:DeriveAggVerifyInputs/VerifyAggregateForAncestor`. Mainnet fails closed through the existing issue `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table`, which I reference and do not re-file. No new issue.
- D (Step-linkage bindings — each folded block's entering state, ring, registry and nullifier roots and parent identifier equal the previous aggregate's latest values, and the base case pins the genesis values the node uses): the argument closes, citing `canonicity.rs:1028-1150` and `gadgets.rs:c_bridge_fold_weld`. No issue.

## Items deferred
- None.

## Items skipped
- None.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/fold-class-selector-not-bound-to-smallest-fitting-class.md` (Info)

## Sub-leaves identified
- Inside A: `Class set equality across node, prover and keys`. The class set is {128,256,512} in all of these:
  - node `ledger.hpp:SIG_CLASSES` and generated `consensus_constants.h:SIG_CLASSES` / `TOP_SIG_CLASS`
  - `state_machine::SIG_CLASSES`
  - fold `pipeline.rs:SIG_CLASSES`, with a test against `state_machine`
  - `FoldCore::new` bake (`fold_core.rs:250`)
  - per-class wrap slots (`pipeline.rs:1555-1562`)
  - `conformance/{mainnet,regtest}/fold_vk.json` "classes"
  - generated `consts.tex`

  The argument closes. `gen_fold_vk` without `--full` bakes only [128,256], but the pinned artifacts are `--full`.
- Inside A: `Fold fit test equals the native class test`. `n_sig ≤ c ∧ n_seg ≤ 8c-1` (`prove.rs:362-371`) holds iff `c ≥ max(n_in, ⌊s_real/8⌋+1)` (`ledger.hpp:block_capacity_load`). The term sets are the same, matured coins included. The argument closes.
- Inside A: `Producer class and bundle padding use the same matured count`.
  - `NodeFoldClient::Fold` takes the matured count from the decoded bundle (`node_fold_client.hpp:57-73`).
  - `BlockSegParams` takes it from the ring witness that is written into the same bundle (`node_producer_env.hpp:120-131, 220-245`).
  - The emitter pads to `8·load_class-1` (`witness_emitter.cpp:392`).

  The argument closes.
- Inside A: `Selector minimality`. Not enforced; filed at Info.
- Inside B: `Load decomposition soundness`. `seg+7 = 8·BL_Q + BL_R` (3-bit), `BLOAD - nin = BL_D1` (13-bit), `BLOAD - BL_Q = BL_D2` (13-bit) (`block_tx24.rs:3641-3649`). This forces `BL_Q = ceil(seg/8)` and `BLOAD = max(nin, BL_Q)` whenever `seg, nin < p/8 - 2^13`, which the class structure guarantees (seg ≤ 4095). The argument closes.
- Inside C: `Header-byte to pow_words correspondence`. `c_pow_hash_combiner` (`gadgets.rs:453-513`) serializes limbs 1..99 in the same field order as `Header::serialize`:
  - 16-bit limbs little-endian byte pairs
  - root limbs as canonical 32-bit little-endian words
  - prefix length 292

  So the in-circuit `id_latest` and the verifier's `hdr.pow_hash` hash the same bytes. The argument closes, modulo BLAKE3 gadget correctness (another subtree).

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, and the property header and subtree in `security-properties.md`.
- `failure-modes.md` § Capacity-class disagreement and § Aggregate public-input binding disagreement (lines 262-284).
- `spec-statements.md`: `def-capclass-selection`, the INV-EXACTNESS no-wrap statement (line 683), the `def:chainagg` PI table (line 749), `foldif-size-bound`, `modpremises-s3-class-selection`, `companion-capclass-rationale`.
- Prior run `bridge-capclass-aggpi-history-parents.md` and the existing issues (mainnet table, daemon rulesVersion), consulted as research.
- Code:
  - Node: `node/consensus/ledger.hpp` (25-130), `node/src/consensus/block_shape.hpp`, `ledger_abi.cpp` (175-200), `node_context.cpp` (2228-2245, 2850-2930, 3267-3305, 3881-3940, 4360-4400, 4505-4545, 4900-4918, 5195-5215, 775-795), `node_fold_client.hpp`, `node_producer_env.hpp` (100-245), `witness_emitter.cpp` (370-410), `witness_bundle.hpp` (25-60), `aggregate_verifier_fold.cpp`, `chainparams.cpp` (20-140), `coinbase_ring.hpp`, `chainstate/block.cpp:GetHash`, `consensus_constants.h`.
  - Prover: `prove.rs` (270-410), `fold_core.rs` (240-310, 715-730), `canonicity.rs` (600-1206), `gadgets.rs` (`c_bridge_fold_weld`, `c_pow_hash_combiner`), `abi.rs` (60-200), `network_pins.rs`, `bundle.rs` (20-60), `pipeline.rs` (1487-1640), `header.rs` (60-240), `ring_w24.rs`, `mmr.rs:work_from_target`, `block_tx24.rs` (140-200, 2810-2837, 3590-3665, 3900-3935), `Cargo.toml` features, `cmake/Rust.cmake`.

## Argument summary

### A: Class set and selection agreement
**Claim (strongest reading).** Three things must hold:
1. The set of classes the node treats as valid equals the set of block-wrapper keys the pinned fold verifies.
2. For every node-valid block, the class the node derives fits, and a fold step in that class exists.
3. The class used in-circuit is the smallest fitting one, and is bound.

Adversary: a block producer choosing block shape; any prover choosing the class.

1. **Native.** `BlockCapacityClass` → `specie_block_capacity_class` → `block_capacity_class(block_capacity_load(...))` returns the first c in {128,256,512} with c ≥ L_cap, else 0.
   - Verdict sites:
     - `SubmitBlock` prescreen, with matured = 0 (weaker; superseded)
     - `DeriveV9Transition` with the real popped matured count (`node_context.cpp:3293-3297`), reached from `SubmitBlock` connect (2921) and `VerifyBlockRootsForAdmission` (3923)
   - Class 0 → INVALID / LIE.
2. **Class set.** The sites listed in the sub-leaf all equal {128,256,512}. `FoldCore::new` bakes one wrapper per class with a shared `CommonCircuitData` (asserted at `canonicity.rs:695-698`). The VK pinned through `FoldVkFor` carries all three (`fold_vk.json` "classes").
3. **Fit equivalence.** See the sub-leaf. A node-valid block (class ≠ 0) fits its node class in the fold, so it is provable in that class (completeness). A block with no node class fits no fold class (`prove.rs:368` → `CapacityClassExceeded`), so the fold refuses it (consistent).
4. **Bound in-circuit.**
   - The selector is one-hot (`canonicity.rs:700-710`).
   - The verifier data is muxed by the selector (`lab_selected_block_key`, using cap and digest, with cap-height equality asserted).
   - The proof's preprocessed commitment is pinned to the selected class's canonical commitment (`canonicity.rs:837-846`).

   So the circuit verifies exactly one baked class wrapper. Minimality is not constrained (gap → Info issue). Consensus neutrality: every PI muxed from the class proof (`canonicity.rs:711-835, 920-926, 1115-1150`) is computed from real operations in the block AIR. `PI_BLOCK_LOAD` uses only real-segment accumulators (`SEGACC`, `NINACC`). No PI encodes the class or the padding count (PI list at `block_tx24.rs:2810-2837`). The node never reads the class from an aggregate.
5. **Failure-mode cross-check.**
   - Class set and top class (1024 vs 512): the 1024 figure is only in informative node-spec text (`foldif-size-bound`). Code uses 512 everywhere.
   - No-fit handling: the node rejects; the fold returns a rule-screen halt.
   - Bundle bound derived from the top class: `kMaxSegs` = `MAX_SEGS` = 4095 on both sides. The node's `kMaxBundleSize` exceeds the Rust `MAX_BUNDLE_SIZE` only by margin and ring-term slack, and real bundles (≤ 2 matured) fit the Rust cap.

### B: Class bounds support circuit arithmetic
**Claim.** Each in-circuit equation that relies on a bound on term counts must be:
- integer-exact for every trace the circuit admits (soundness), and
- satisfiable for every node-valid block (completeness).

The node's bound is `n_in ≤ 512`, `s_real ≤ 4095`, and hence `n_tx ≤ 512` because each tx has ≥ 1 input.

1. **Structural segment bound.** A class-c wrapper verifies a block AIR whose fixed schedule has `1 + 2(4c-1) = 8c-1` segments and c signature slots (`pipeline.rs:1505-1506, 1519-1528`). So any admitted trace has ≤ 4095 segments, whatever the node does. Soundness of no-wrap rests on this circuit-side bound; the node's bound matters for completeness.
2. **Accumulators.** The circuit-side bound keeps every accumulator integer-exact, and node-valid blocks stay within every range window:
   - `SEGACC`, `NINACC`, `RELACC` ≤ 4095.
   - `VSACC` ≤ 512 · 2^18.
   - The load decomposition is sound (sub-leaf). `BL_D1`/`BL_D2` need ≤ 512 < 2^13 for node-valid blocks.
   - Base-fee inputs: `BFN_LD` 14 bits ≥ 512; `BFN_PL` 29 bits ≥ MAX_PAYLOAD (25 bits).
   - Per-tx conservation (`block_tx24.rs:3596-3608`) is bounded by MAXIN/MAXOUT = 32 (`NINCAP`/`NOUTCAP`), independent of class.
3. **Block-level amount sum.** Coinbase equation (`block_tx24.rs:3902-3917`): `ACB - em - Σsec - Σrelfee = kc·2^16` per limb with `kc ∈ [-2048, 2047]`.
   - For ≤ 4095 tx-ends, every limb sum is < 2^28. The field equation is therefore integer-exact for any admitted trace.
   - Node-valid blocks (n_tx ≤ 512, n_rel ≤ 32, total ≤ 2·A_MAX) need `kc ∈ [-546, 1]`, which agrees with the prior coinbase run.
   - The spec constraint `(8·512-1)(2^16-1) = 268,365,825 < p = 2,130,706,433` holds.
4. **Segment-count assumptions in the fold.** The fold requires a class-padded S-stream of exactly `8·load_class-1` entries. The node emitter produces exactly that for the node class (A sub-leaf). The bundle decoders bound counts by 4095 on both sides.
5. **Known pending rebake** (recorded once, not examined): the checked-in `fold_vk.json` / verifier profile predate the 23/59/62 recursion-profile raise in the source.

### C: External verifier bindings
**Claim.** For every node verify path, `rc = 0` implies the following PIs equal values the node derives from its own index for block A:
- `[0,12)` = the node's `RGenesisStateRootBytes()`
- `[12,24)` = A.stateRoot
- `[24,40)` = the node's genesis hash
- `[40,56)` = PowHash(A header)
- `[56,72)` = A.nChainWork − genesis.nChainWork
- `[72]` = A.nHeight
- `[149,151)` = network_id of the node's genesis
- `[151,163)` = root(F_1(genesis id))

In addition, the proof must be of the designated circuit, with 587 PIs and the pinned cyclic VD.

1. **Inputs from own chain.** Every call site obtains A from the node's own block index. These are restart restore (788), relay ingest/readopt via `VerifyStoreAggImpl` → `LookupBlockIndex(ancestor)` (4517-4532), producer adoption (4912), tip serving (5212) and pull (4262). Each derives inputs through `DeriveAggVerifyInputs` / `VerifyAggregateForAncestor` (4360-4399):
   - header = `A->GetBlockHeader().Serialize()`
   - height = `A->nHeight`
   - cum work = `A->nChainWork - g->nChainWork`, as big-endian
   - groot = `RGenesisStateRootBytes()`
   - gid = genesis `GetBlockHash()` raw bytes

   `GetBlockHash` = `PowHash` (`chainstate/block.cpp:33-38`), the same function as Rust `Header::pow_hash`.
2. **VK and PI count.**
   - `FoldVerifier` uses `FoldVkFor(rules_version, ring_depth)`, the pinned bytes; an empty VK → `VK_UNAVAILABLE` (fail-closed).
   - `decode_aggregate` decodes against `vk.common`, which fixes the PI count.
   - `check_cyclic_proof_verifier_data` forces the PI-embedded VD to equal the pinned VD before `vk.verify` (`abi.rs:124-131`).
3. **Comparisons** (`abi.rs:135-188`). Each slot is compared exactly:
   - genesis root: bytes of the canonical limbs
   - tip `stateRoot`: against the header field
   - genesis id: against the 16-bit groups
   - tip id: against `pow_hash` of the supplied header, which must be canonical
   - cum work: reversed to little-endian, then grouped
   - height: canonical u32 against u64
   - network: via `network_of_genesis(gid)`
   - history anchor: `Frontier::genesis(gid).root()`

   The `history` feature is a default feature and `cmake/Rust.cmake` does not disable defaults. Offsets are `NET_OFF_CLASSED` = 149 and `HIST_OFF_CLASSED` = 151, which match the `def:chainagg` table.
4. **In-circuit counterparts.**
   - `r_latest` = `new_root` = `pow_words[STATEROOT]`.
   - `id_latest` = `id_groups(c_pow_hash_combiner(pow_words))`. The byte order matches `Header::serialize` (sub-leaf), so the in-circuit id equals the verifier's `pow_hash`, and the same `pow_words` carry the ring, execution and bridge roots and the base fee.
   - `cum_latest` is a 17-bit carry chain over `work_from_target` limbs with final carry 0.
   - Native `GetBlockProof` = `~T/(T+1)+1` = Rust `work_from_target` (`mmr.rs:77-83`).
   - `network` is pinned from `id_initial` (`c_pin_network_from_genesis`) and equals each block proof's `PI_NETWORK`.
   - `hist_anchor` = `c_hist_root(F_1(id_initial))`.
5. **Genesis table.** Testnet and regtest ids in `network_pins.rs` are the byte reversals of the node's `TESTNET_GENESIS_HASH` / `REGTEST_GENESIS_HASH` (checked by hand). Mainnet is `None`, so verify fails closed with rc 5; this is the existing issue.
6. **Residuals.**
   - The `-prove` daemon verify path ignores `rulesVersion` (existing issue `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`); it agrees today because exactly one rulesVersion is valid.
   - Correctness of the outer BLAKE3 gadget is assumed (another subtree).

### D: Step-linkage bindings
**Claim.** In every classed fold step, the entering value of each carried quantity equals one of two things:
- the inner (previous) aggregate's latest value, when `condition = 1`, or
- a genesis value equal to what the node uses at genesis, when `condition = 0`.

The parent identifier must equal the previous `id_latest`, or `id_initial`.

1. **State.** `initial_root == inner_initial`, and `r_in = cond ? inner_latest : initial_root` must equal the block proof's entering root `old_root` (`canonicity.rs:1040-1046`). At base, the verifier checks `initial_root` = the node's `RGenesisStateRootBytes()`, which is also the genesis header `stateRoot` (`chainparams.cpp:60-63`).
2. **Ring.** `q_initial == inner_q_initial`, and it is pinned to `q_genesis_at(ring_depth)` (`canonicity.rs:978-985`). `q_in = cond ? inner_q_latest : q_initial` must equal the ring update's old root (`canonicity.rs:1047-1053`). `q_genesis_at` = `CoinbaseRing::new_with_depth(d).root()`, an all-empty ring folded with `hash_two_n12`, which matches the node's `RingGenesisRoot(2^d)` (`coinbase_ring.hpp:60-92`) used for the genesis `ringRoot`. The VK is chosen per ring depth (`FoldVerifier::m_ring_depth`).
3. **Registry and nullifier.** `reg_initial`/`null_initial` equal the inner's values and are asserted equal to the `Registry::seeded()`/`Nullifier::seeded()` roots. Entering = `cond ? inner_latest : initial`. When `bridgeOpDigest ≠ 0`, the bridge aggregate's `reg_in`/`null_in` must equal entering; otherwise latest = entering (`gadgets.rs:165-204`). The genesis header `bridgeRoot` constant equals `bridge_root(seeded, seeded, 0)` (prior run).
4. **Parent id.** `id_initial == inner_id_initial`, and `id_in = cond ? inner_id_latest : id_initial` must equal header `hashPrev` (`canonicity.rs:1054-1060`). At base, the verifier checks `id_initial` = the node's genesis hash. So a restart (`condition = 0`) can only fold a child of genesis, at `new_height = 1`.
5. **Other carried values.**
   - height = `cond·inner + 1`
   - cum work = `cond·inner + work`
   - base-fee triple = `cond ? inner : (F_FEE, 0, 0)` (1150-1170)
   - history `entering = cond ? inner_peaks : F_1(id_initial)`
   - network = inner network, pinned from `id_initial`
6. **Recursion.** `conditionally_verify_cyclic_proof_or_dummy` forces the inner proof (when `condition = 1`) to be of the same circuit. Combined with C's pinned VD, induction gives: the aggregate attests a header chain from the node's genesis to A, each step entering at the previous step's welded header roots. Under BLAKE3 collision resistance, that chain is exactly A's ancestry.
7. **Inner PI offsets.** These match the published layout: `qi_off = 73`, bridge at 97, base fee at 145, network at 149, history at 151.

## Unanchored findings
- None.

## Out-of-batch findings
- None new. I depend on, and do not re-file, the existing issues `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table` (C) and `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs` (C).

## Out-of-scope observations
- There are two native copies of the class table: `node/consensus/ledger.hpp:SIG_CLASSES`, a hand literal, and generated `consensus_constants.h:SIG_CLASSES`. I found no `static_assert` tying them together. They are equal today.
- `node/specs` fold-interface text still derives `MAX_SEGS`/`MAX_BUNDLE_SIZE` from `TOP_SIG_CLASS = 1024`. This is informative document drift; the code uses 512.

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**:
  - Reword `#capacity-class-agreement/class-set-and-selection` to "...and the class used in-circuit is one of the baked classes that fits, with no consumed public input depending on which fitting class is used". Alternatively, keep the wording and treat the Info issue as the open item.
  - Under `#aggregate-public-input-binding-agreement/external-verifier-bindings`: `In-circuit header serialization equals the native header encoding` (the `c_pow_hash_combiner` byte order and limb canonicity against `Header::serialize` / `CBlockHeader::Serialize`).
- **To `failure-modes.md`**:
  - Under Capacity-class: `A public input consumed by the fold or node depends on the selected class or its padding count, making the free class selector consensus-relevant.`
  - Under Capacity-class: `Two native copies of the class table (hand literal and generated constant) drift.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/canonicity.rs:lab_selected_block_key` (651-675) and the preprocessed pin (837-846).
  - `node/src/node/node_producer_env.hpp:BlockSegParams` (220-245).
  - `node/src/chainstate/coinbase_ring.hpp:RingGenesisRoot`.
  - `prover/validity/src/mmr.rs:work_from_target`.
- **To `spec-statements.md`**:
  - `def:capclass`: "The selected class MUST be the smallest c ... satisfying c ≥ L_cap" (already extracted as `#def-capclass-selection`). Annotate it as not enforced by either side.

## Missing from targets
- None.

## Ambiguities / uncertainties
- A's wording ("smallest ... bound in-circuit") is not what is implemented. I filed it at Info rather than closing it silently, because the spec states it as a MUST. If the operator treats minimality as a producer-policy statement, the issue can be invalidated as by-design.
- C and D both assume the in-circuit BLAKE3 and Poseidon2 gadgets compute the native functions. That is argued in other subtrees.
- Known pending rebake: recorded once (see B.5).
