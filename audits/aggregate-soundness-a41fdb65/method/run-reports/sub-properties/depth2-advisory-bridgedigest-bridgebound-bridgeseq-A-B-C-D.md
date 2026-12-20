# Sub-property Audit Run: advisory coverage, bridge-op digest/bridgeRoot binding, bridge bound consistency, intra-block bridge sequencing (A-D)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.96, l.97, l.98 (Aggregate statement binding / Bridge and release proof composition in the aggregate / {Bridge-op digest and bridgeRoot binding, Per-block bridge operation bound consistency, Intra-block bridge sequencing consistency}).

This run used static reading only. There was no toolchain and no network. The target is `targets/specie/specie/` (archive a41fdb65), and every path below is relative to it. Each item was argued on its own terms and not by composition from the ticked parent l.94.

## Authoritative report

Items audited:
- B (Bridge-op digest and bridgeRoot binding): the argument closes. The bridge-block AIR threads `BD` from `PI_BD_IN` to `PI_BD_OUT` one segment at a time. Each active segment folds `H(BD_in, H(op_w, right))`, and NOP segments pass `BD` through (`bridge_block24.rs:1386-1396, 1617-1636, 1707-1727`). The fold forces the aggregate's `BD_IN = 0` and `BD_OUT = block_digest` whenever `bridge_sel` is set (`gadgets.rs:194-201`). `block_digest` is the class-selected `PI_BRIDGE_OP_DIGEST` of the verified block wrapper (`canonicity.rs:819-832`). The header's bridgeRoot words are copy-constrained (`connect`) to `c_bridge_root(reg_latest, null_latest, block_digest)` (`canonicity.rs:1137-1141`). That formula equals native `bridge_root` (`registry_tree.hpp:240-245`) and Rust `bridge_root_12` (`hash.rs:64-75`). Every member of each check is anchored to a verified PI or to the header. No issue filed.
- C (Per-block bridge operation bound consistency): the argument closes. Every site derives from one source. Rust `registry_w24::MAX_BRIDGE_PROOFS = 32` and `MAX_RELEASE_BATCHES = 4` generate `conformance/consensus_constants.json`, which generates `consensus_constants.h:87-89`. The circuit enforces the limits by construction: 32 fixed bridge-block segments, 4 batch slots, and static asserts at `bridge_block24.rs:37-46`. Native Connect (`PrescreenBody` → `BridgeOpsWithinCeiling`, `<= 32`) and `DeserializeBlockBody` (`1..=4` batches, `1 <= b_cnt <= 32`, `n_rel <= 32`) use the same constants. So do the producer, emitter and template builder (`>` / `>=` used correctly) and the bundle codec (C++ and Rust: flag 2 with `2 <= count <= 32`, the same stream-2 byte budget). Each v2/v3 tx maps to exactly one in-circuit lock/register segment. No provable block can exceed the native ceiling, and I found no off-by-one. No issue filed.
- D (Intra-block bridge sequencing consistency): the argument closes. Native `BridgeState::ApplyBlock` (`bridge_state.cpp:576-748`) runs registers and locks in one tx-order pass. It then applies releases in body order against the running trees, inserting the nullifier and then debiting, atomically. Its per-chain aggregate check is equivalent to sequential no-underflow, because every release is a debit. In-circuit, the op order is the block AIR's segment order (forced by the digest weld). The block AIR puts lock and register segments immediately after their host tx (`block_tx24.rs:4080-4087`) and allows no tx start after any release (`block_tx24.rs:3410-3413`). A release segment is neither OUT nor DEL, so neither a lock nor a register can follow one. The bridge-block threads REG/NULL across segments in that order, with balance credit/debit and no borrow (`bridge_block24.rs:2014-2063`). Same-block register→lock, lock→release, register→release, duplicate registration and duplicate nullifier are handled identically. No issue filed.

Items deferred:
- A (Upstream advisory coverage: each published advisory against Plonky3 or plonky2 is patched or genuinely unreachable in the production configuration): deferred again. The "each published advisory" quantifier cannot be settled from in-tree evidence, and I did not fill the advisory set from memory. `targets/upstream/` and `targets/specie/deps/` still do not exist. No GHSA/RustSec export and no upstream changelog after `cf7bd91` or plonky2 0.2.2 is in the tree. The in-tree record is unchanged: six dispositions at `prover/validity/vendor/PATCHES.md:48-57` (m23j patched, 3g92 unreachable, hj49 unreachable, vrmm patched, f69f patched, vj64 not applicable). `prover/fold/vendor/PATCHES.md` has no advisory section. A re-dispatch needs:
  - (1) GHSA advisory exports for `Plonky3/Plonky3`, `telosnetwork/plonky3`, `0xPolygonZero/plonky2` and the Telos `plonky2_goldibear` fork, plus RustSec entries for the `p3-*` and `plonky2` crates (or the operator's `ADVISORIES.md`);
  - (2) the pristine bases `plonky3-telos-cf7bd91` and `plonky2_goldibear-3244adf7`;
  - (3) upstream history after those bases, to map each advisory's fix to a file and function.

  All three should be placed under `targets/upstream/` or `targets/specie/deps/`, and A dispatched alone, since it shares no context with B-D.

Items skipped:
- None.

**Issues filed**: none.

**Unanchored findings**: none.

**Out-of-batch findings**: none filed. Observations are under "Out-of-scope observations" and "Notes" below.

## Sub-leaves identified

- Inside B: `Bridge-block digest pipe threading`: `BD_IN` is constant within a segment (`S_LOCK..P_TMP1` hold, l.1382-1384). On row 63, the next segment's `BD_IN` equals this segment's `P_TMP2` (l.1394). The last row's `P_TMP2` equals `PI_BD_OUT` (l.1388). An active segment captures `P_TMP2 = H(BD_IN, H(op_w, right))` at row 34; a NOP copies `BD_IN` (l.1707-1712). **Closes.**
- Inside B: `Leaf encoding equality across the bridge-block AIR, block AIR and native`. The op word is `[tag, txi, slot_lo, slot_hi, rel·gross_lo, rel·gross_hi, 0^6]` in all three. The right-hand word is:
  - lock: `H(amount_word, mint_commitment)`;
  - release: `H(commitment(net, dest, H(nf, DOM_BRIDGE_SALT)), nf)`;
  - register: `H(cid, cid)`.

  Sources: `bridge_block24.rs:1595-1634`, `block_tx24.rs:2962-2995` and l.3784-3806, `block_transition.cpp:241-262` and l.61-81. **Closes.** Every field the bridge-block uses for state (lock cid, amount; register cid; release gross, nf, slot) is inside the leaf. The release's chain id is not; see Notes.
- Inside B: `Digest anchor`. The weld compares the bridge aggregate's PI to the block wrapper's PI, and both are verified PIs. The block digest itself (not the aggregate's copy) feeds bridgeRoot, which is `connect`ed to the header words inside the in-circuit block id. **Closes.**
- Inside B: `bridgeRoot formula parity` (Rust in-circuit, Rust native, C++). In all three it is `h2(h2(h2(reg, null), [DOM_BRIDGE_ROOT, 0^11]), digest)`, with `c_perm24` / `perm_block().1` / `h2` all taking the first 12 limbs of the width-24 permutation. **Closes.**
- Inside B: `No-bridge block`. `block_digest = 0` gives `bridge_sel = 0`, roots pass through, and bridgeRoot is `bridge_root(reg, null, 0)`. That equals native `BridgeRoot(Word{})` for a body with no bridge ops (native `ComputeBridgeOpDigest` starts from zero). **Closes.**
- Inside C: `Single source of the constants` (Rust → JSON → C++ header; spec macros from the same JSON). **Closes.**
- Inside C: `Circuit ceiling is structural`. The block AIR has no explicit count of bridge segments. The ceiling holds because the bridge-block has 32 segments and the digests must be equal. A 33-leaf block digest would need a Poseidon2 collision. **Closes** (under hash assumptions). See Notes for the missing negative test.
- Inside C: `Native count ↔ circuit segment count`. One lock segment per v2 tx: a lock segment requires a preceding tx-end of a lock tx (l.4087, 4084). A lock segment is not OUT/DEL, so it cannot be a tx-end, and two cannot be adjacent. Register works the same way (l.4079-4081, `SREGW·(1−prevout)`). Releases map 1:1. **Closes.**
- Inside D: `Canonical op order in the block AIR`: ordinary txs, then lock/register txs (rule:bridgeposition, l.3411), then releases (def:placement, l.3413). **Closes.**
- Inside D: `Registry/nullifier per-op threading and allocation order`. Nullifier tree roots depend on insertion order, and the order is fixed by the digest. **Closes** (also argued in `depth2-advisory-witnessbody-intrablock-parentlink`, re-read here).
- Inside D: `Aggregate per-chain check equivalent to sequential debits`. **Closes.**

## Context loaded

- Docs: AUDIT-PROCESS (skimmed), AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (head), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`, `research.md`; `missing.md`.
- `security-properties.md`: property paragraph and l.40-110.
- Prior runs as research input: `depth4-advisory-netid-ringdepth-bridgesel` (bridge selector, A deferral), `depth2-advisory-witnessbody-intrablock-parentlink` (bridge chain and leaf binding), `depth2-fork-bridge-history-hash` (parent l.94 composition), `depth2-advisory-version-roots-payloadroot` (payloadRoot non-binding).
- Code read directly:
  - `prover/validity/src/air/bridge_block24.rs`: l.1-320, 1285-1840, 1990-2075;
  - `block_tx24.rs`: l.2950-2995, 3330-3440, 3770-3832, 4050-4110;
  - `registry_w24.rs`: l.26-47;
  - `hash.rs`: l.59-75;
  - `poseidon2_w24.rs`: l.119-154;
  - `prover/fold/specie-fold/src/gadgets.rs`: l.91-235;
  - `canonicity.rs`: l.800-840, 1120-1150;
  - `pipeline.rs`: l.836-915, 1015-1050;
  - `bundle.rs`: l.40-60, 560-600;
  - `fold_core.rs`: l.350-385;
  - `prove.rs`: l.815-835, 1040-1060;
  - node: `consensus/bridge_op_ceiling.hpp`, `chainstate/block_prescreen.hpp`, `chainstate/block_transition.cpp` l.20-106 and 215-283, `chainstate/bridge_state.cpp` l.125-150 and 560-800, `consensus/bridge_release.hpp`, `consensus/registry_tree.hpp` l.140-245, `consensus/fold/witness_emitter.cpp` l.300-320 and 384-395, `consensus/fold/witness_bundle.{hpp,cpp}` (bounds);
  - `cmake/gen_consensus_constants.py` l.100-135; `conformance/consensus_constants.json` l.130-142.
- Spec: `specie-data-structures-spec.tex` rule:bridgeposition (l.1426-1435), tab:consts (l.2376-2377); `node/specs/BLOCK-BODY-WIRE-FORMAT.md` l.17-32; `BRIDGE-IN-RELAYER.md` l.244-290.
- Tests (grep only): `bridge_op_ceiling_negative.rs`, `bridge_ceiling.rs`, `bridge_block_air.rs::bridge_block_air_same_block_reg_multi_lock_release`, `bridge_lock_roundtrip.rs::bridge_register_then_lock_stateful_roundtrip_dev_fri`.

## Argument summary

### B. Bridge-op digest and bridgeRoot binding

**Claim (strongest reading).** For every block covered by an accepted aggregate, with the prover choosing all witnesses:
- (i) the sequence of ops the bridge aggregate applied to the registry and nullifier trees is exactly the sequence whose leaves fold, from zero, to the block AIR's `PI_BRIDGE_OP_DIGEST`;
- (ii) the header's bridgeRoot equals `bridge_root(reg_out, null_out, that digest)`, where `reg_out` and `null_out` are the bridge aggregate's output roots (or the entering roots when there are no ops);
- (iii) the formula equals the native rule.

**Argument.**
1. *Leaf content covers every state-affecting field.* The bridge-block pipe computes the leaf at row 33 as `H(op_w, P_TMP3)` (`pin_hp(33, op_w, p3_w)`, l.1621-1631). `op_w` takes the op tag from the boolean, one-hot `S_LOCK/S_REL/S_REG/S_NOP` (l.1326-1340), plus TXI, SLOT and `s_rel·AMT`. `P_TMP3` at row 33 is:
   - lock: `hp_out(27) = H(amt_w, mint)`, where `mint = H(H(H([DOM_BRIDGE_MINT, MINT_SEL], CHAIN_ID), DEST), AUX)` (rows 24-27, cap at 27·s_lock, hold 28-32);
   - release: `hp_out(31) = H(H(H(net_w, DEST), H(AUX, DOM_BRIDGE_SALT)), AUX)` (rows 28-31);
   - register: `hp_out(32) = H(CHAIN_ID, CHAIN_ID)`.

   I traced the cap/hold schedules of `P_TMP1/2/3` (l.1688-1712). `P_TMP3` is zero entering row 28 except on lock, so the "cap and hold" double-count at rows 31/32 adds zero. The same columns (`CHAIN_ID`, `AMT`, `AUX` = nf, `DEST`) feed the registry key (row 6, `reg_old_key = CHAIN_ID` for lock/release), the balance arithmetic (l.2014-2063) and the nullifier key (rows 17-18, `H(cid, H(nf, DOM_NULLIFIER))`). Because those columns are constant across the segment (l.1382-1384), the leaf and the state transition read the same values.
2. *Digest threading.* Row 34 computes `H(BD_IN, leaf)` and captures it into `P_TMP2` only for active ops; a NOP copies `BD_IN` (l.1706-1712). `P_TMP2` is held through rows 35-62 and fed to the next segment's `BD_IN` on row 63 (l.1394). The last row binds it to `PI_BD_OUT` (l.1388). The first row binds `BD_IN` to `PI_BD_IN` (l.1382). NOPs are a trailing suffix (l.1338-1340), and a NOP leaves REG and NULL unchanged (l.1396-1397).
3. *Anchor of the digest.* `c_bridge_fold_weld` asserts `bridge_sel·agg.PI[24..36] = 0` and `bridge_sel·(agg.PI[60..72] − block_digest) = 0` (`gadgets.rs:194-201`). `agg` is verified under a constant VK (`canonicity.rs:820-822`). The re-exposure chain is: stage-1 wrap → stage-2 uniform circuit, which re-registers PIs `0..PI_CORE_COUNT`, network and height (`pipeline.rs:897-905`) → compressed (`pipeline.rs:1039-1043`). This keeps offsets 0/12/24/36/48/60. `block_digest` is `Σ class_sel·class_block.PI[PI_BRIDGE_OP_DIGEST]`, the block AIR's BDACC (`block_tx24.rs:3820-3828`), which starts from 0 and folds the same leaf site LPERM used for the executionRoot. So the digest is anchored to a verified block proof whose executionRoot is welded to the header.
4. *bridgeRoot anchor.* `pow_words[PW_OFF_BRIDGEROOT + i]` is `connect`ed to `c_bridge_root(reg_latest, null_latest, block_digest)` (`canonicity.rs:1137-1141`). `reg_latest` and `null_latest` are `select(bridge_sel, agg.PI[36/48], x_entering)`, and `x_entering` is the carried root (genesis-pinned at the base case, `gadgets.rs:183-193`). The pow words are the preimage of the in-circuit block id, which the node compares with the indexed header (ticked siblings). This is a copy constraint to header-exposed words, not a consistency check between witnesses.
5. *Formula parity.* In-circuit: `perm(perm(reg‖null)[..12] ‖ [DOM,0..]) [..12]`, then `perm(state ‖ digest)[..12]` (`gadgets.rs:144-161`). Rust native: `bridge_root_12` (`hash.rs:64-75`) with `hash_two_n12 = perm_block().1` = the first 12 limbs. C++: `bridge_root` (`registry_tree.hpp:240-245`). `DOM_BRIDGE_ROOT = 0x42524F54` in all three.
6. *Native side.* `BlockCommit::Connect` compares `m_bridge->BridgeRoot(BridgeOpDigestFromBody)` after `ApplyBlock` with the header (`block_commit.cpp:193`). The native digest uses the same leaf (`block_transition.cpp:241-262`).

**Failure-mode cross-check.**
- Digest recomputed but only consistent with witnesses: no. Both ends are verified PIs, and the block-side value is the one used in the header root.
- bridgeRoot computed from the aggregate's copy of the digest instead of the block's: no. The block's digest is used, and the aggregate's is equated to it.
- Non-zero `BD_IN`: forced to 0.
- Leaf omits a field the transition uses: only the release chain id, which is pinned by the batch statement instead (Notes).

**Confirmation scenarios.**
- (i) Fault injection: change `c_bridge_root`'s third argument to `agg.PI[60..72]` and remove the `g_bd_out` assert. A test that sets the bridge-block's last op to a different `dest` should then fold. Restore the code and expect rejection at `gadgets.rs:199-200`.
- (ii) In `bridge_block_air.rs`, change `PI_BD_OUT` by one limb on a valid trace and expect `verify` to fail at the last-row bind (l.1388).
- (iii) Mine a regtest header with a bridgeRoot computed from `digest = 0` while the body has a lock. Expect the fold to be unprovable: the block digest is non-zero, so `bridge_sel = 1` and the root differs.

### C. Per-block bridge operation bound consistency

**Claim.** Every site agrees on two limits: at most 32 bridge ops (locks + registers + releases) and at most 4 release batches. Soundness direction (in scope): no provable block exceeds a native bound. Completeness direction (liveness, recorded only): no natively valid block exceeds a circuit bound.

**Sites.**

| Site | Bound | Location |
|---|---|---|
| Source | `MAX_BRIDGE_PROOFS = 32`, `MAX_RELEASE_BATCHES = 4` | `prover/validity/src/registry_w24.rs:28,32` → `gen_conformance.rs` → `conformance/consensus_constants.json:137-138` → `cmake/gen_consensus_constants.py:119-124` → `consensus_constants.h:87-89`; spec macros via `gen_spec_consts.py:174-175` |
| Circuit | 32 segments, 4 slots (static-asserted) | `bridge_block24.rs:37-46`; `TOTAL_ROWS = 32·64`; `BSEL` sum = `s_rel`, per-slot count (l.1346-1356, 1404-1416) |
| Native Connect | `CountBridgeOps <= 32` | `block_prescreen.hpp:29` (`bridge_op_ceiling.hpp:27-42`) |
| Native ApplyBlock | `1..=4` witnesses, `1 <= b_cnt <= 32`, Σ b_cnt = n_rel | `bridge_state.cpp:608-620` |
| Body codec | `n_rel <= 32`, `1 <= nwit <= 4`, `1 <= b_cnt <= 32` | `transaction.cpp:698, 717, 724` (serializer asserts l.591-598) |
| SubmitBlock / admission / template | ceiling; `n_batches >= 4` stop; `ops + b_cnt > 32` skip | `node_context.cpp:2240, 2861, 3300, 5624-5630` |
| Producer emitter | `ops.size() > 32` → TooManyOps | `witness_emitter.cpp:314, 390` |
| Bundle codec | flag 2 ⇒ `2 <= count <= 32`; stream-2 budget `2 + 32·6101` | C++ `witness_bundle.cpp:416`, `.hpp:49`; Rust `bundle.rs:575`, l.47-50 (test l.998-999) |
| Fold prover | `wire_batches.len() > 4` reject | `fold_core.rs:376`, `prove.rs:826, 1050` |
| Release screen / VK | `releases.len() > 32` reject | `screen.rs:103`, `vk.rs:187` |

Every comparison is the inclusive bound `<= 32` / `<= 4`, written as `> MAX` reject or `>= MAX` stop-before-adding. I found no `<` vs `<=` mismatch.

**Soundness direction.**
1. A provable block's digest is a fold of at most 32 leaves (B, step 2; 32 segments). The block AIR's BDACC folds one leaf per lock/release/register segment (`g_bdacc = sc1·(SLOCKW+SRELW+SREGW)`). With more than 32 such segments, the digests can only be equal through a Poseidon2 collision.
2. Each v2 tx contributes exactly one lock segment:
   - `next[SLOCKW]` requires the current segment to be `STXEW` (l.4087);
   - `STXEW·next[SLOCKW]` requires `SLKTX` (l.4086);
   - a lock-tx end must be followed by a lock (l.4076);
   - a lock segment is never `STXEW`, because `stxe·(1−out−del)=0` (l.3376) and lock excludes del/ins (l.3360).

   Each v3 tx contributes exactly one register segment (l.4079-4081, `SREGW·(1−prevout)=0`). So the circuit count equals native `n_v2 + n_v3 + n_rel`.
3. Batches: at most 4 slots, and every release is in exactly one slot. Native allows up to 4 witnesses. Because payloadRoot is documented non-binding, the circuit statement is "some grouping into at most 4 batches exists", and a native-valid encoding with at most 4 witnesses exists for it.

**Completeness direction (liveness; out of scope, recorded only).** The limits are equal, so a block within 32/4 has a bridge-block witness. Other capacity limits of the block AIR (segments, signature class) are not bridge-count limits and were not examined.

**Confirmation scenarios.**
- (i) Circuit-level negative test (does not exist today): build a block AIR trace with 33 lock segments and a bridge-block witness with the first 32. Expect the fold to fail at `g_bd_out`.
- (ii) Regenerate `consensus_constants.h` from a JSON with `max_bridge_proofs = 33` and expect the build-time `const _: () = assert!(MAX_OPS == 32)` to fire only on the Rust side. That shows the Rust static assert is the drift guard.
- (iii) `bridge_ceiling.rs::every_kind_and_mixed_count_uses_one_budget` and `bridge_op_ceiling_negative.rs` already cover the producer/native counter.

### D. Intra-block bridge sequencing consistency

**Claim.** For every covered block, the aggregate's registry, nullifier and reserve (registry balance) transitions are the native `ApplyBlock` transitions. Same-block interactions get the same accept/reject outcome and the same resulting roots. The interactions are: register then lock, lock then register, register then release, lock then release, duplicate register, duplicate nullifier, and multiple releases on one chain.

**Native order** (`bridge_state.cpp:576-748`):
1. One pass over `bb.txs` in order. A register runs `CheckRegistration` against `IsRegistered` on the running registry (so a duplicate within the block is rejected) and inserts. A lock runs `CreditReserve(t.chain_id, a_lock)`, and gets `NotRegistered` if the chain is absent at that point.
2. If `height > AGG_LAG`, batches are processed in witness order over contiguous slices of `bb.releases`, each slice single-chain and registered after step 1, and the proof is verified against the post-step-1 registry words and anchor.
3. `apply_releases` (`bridge_release.hpp:33-80`) checks per-chain Σ gross against the post-step-1 balance. Then, for each release in order, it runs `nullifier.insert(cid, nf)` (replay against the running tree, including earlier releases in this block) and `registry.debit`. It is atomic.

**In-circuit order.**
1. The op order is the block AIR's bridge-segment order, because the digests are equal (B).
2. The block AIR fixes that order as host-tx order for locks and registers, then all releases:
   - no tx start after a lock/register unless it is a lock/register tx (l.3411);
   - no tx start after any release (l.3413);
   - a release is not OUT, DEL or tx-end, so it cannot precede a lock (which needs a tx-end) or a register (which needs `prevout`).

   This equals native `AppendBodyOps` (`block_transition.cpp:61-81`): locks/registers at their tx index, then releases at `txi = n_txs`.
3. The bridge-block applies the ops sequentially (`REG_IN(k+1) = REG_OUT(k)`, `NULL_IN(k+1) = NULL_OUT(k)`, l.1392-1393):
   - lock/release open the entry keyed by `CHAIN_ID` at the running root (rail A, row 30 `MA_ONODE = REG_IN`);
   - lock credits and release debits with no final borrow (l.2052-2063);
   - register performs an indexed non-membership insert at the running root;
   - release inserts `H(cid, H(nf, DOM_NULLIFIER))` into the running nullifier tree (non-membership at that point).

**Interaction table.**

| Same-block interaction | Native | Circuit |
|---|---|---|
| register A, then lock A | ok | ok (registered at the lock's `REG_IN`) |
| lock A, then register A | `NotRegistered` | membership of A fails (unprovable) |
| register A twice | `Duplicate` | second non-membership fails |
| lock A, then release A | ok if Σ releases ≤ balance after lock | sequential debits after credit: same predicate (all debits are monotone) |
| register A, then release A | balance 0, so underflow unless a lock intervenes; proof checked against this block's reg words | same; release W_PARAM folds to `CHAIN_ID` (row 4) opened in the registry |
| two releases with the same (cid, nf) | `ReplayedNullifier` | second insert fails |
| release order | body order, nullifier tree append order | digest order = body order (equal digests), same append order |

**Failure-mode cross-check.**
- Native validating against pre-block state while the circuit uses running state: not the case. Both use the running state, and the comment at `bridge_state.cpp:727-728` states it.
- Two-pass native (all registers first): not the case. It is a single pass.
- Release interleaved before a lock in-circuit: excluded by the block AIR (above).
- Anchor drift within a block: the anchor is static (`advance` is test-seam only, `registry_tree.hpp:190`). Lock/release keep `ANCHOR` and `MONO` unchanged (rows 5 and 14 use the same `anc_w`/`MONO`).

**Confirmation scenarios.**
- (i) Positive tests exist: `bridge_block_air_same_block_reg_multi_lock_release` and `bridge_register_then_lock_stateful_roundtrip_dev_fri`.
- (ii) Missing negatives to add:
  - a bridge-block witness with lock A before register A in the same block: expect trace generation or `verify` to fail at the row-30 `MA_ONODE = REG_IN` bind;
  - a block AIR trace with a lock segment placed after a release segment: expect failure at l.4087;
  - two releases with the same nf on one chain: expect non-membership failure;

  and a native `ApplyBlock` test of each of the same three bodies expecting `NotRegistered`, `BridgeTxNotLast`-equivalent, and `ReplayedNullifier`.

### A. Upstream advisory coverage (deferred)

See "Items deferred". In-tree, I can confirm only that the six recorded dispositions are present and unchanged. Completeness over "each published advisory" needs the external advisory set, which is absent.

## Out-of-scope observations (not filed)

- `BridgeState::ApplyBlock` skips the whole release branch when `height <= AGG_LAG` (l.603), so a ramp-height body's releases are ignored, not rejected, at that layer. Connect rejects them earlier (`PrescreenBody` ReleaseHeight), and the block AIR enforces release height. This is native-only and defensive. Bridge-release/node scope.
- `RegistryTree::credit` uses `SPECIE_ENSURE` on u64 balance overflow, while the circuit rejects (carry 0). Divergence would need a reserve above 2^64 base units, which supply bounds make unreachable.
- `ProjectOnto` (template/SubmitBlock projection) calls `ApplyBlock` without a release verifier. That path is a projection, not acceptance. Bridge-release scope.

## Notes

- *Release leaf omits chain id.* The release's chain is fixed by its batch slot's `chain_id` PI, which equals the in-circuit-verified batch proof's chain and the registry entry opened. It is not in the digest leaf (native `AppendBodyOps` likewise folds `H(coin, nf)` only). Because payloadRoot is documented non-binding (l.77, ticked), the aggregate's statement is "some valid body with these roots". A body whose release batch is for chain Y while the circuit debited chain X gives different registry roots, hence a different bridgeRoot, so the header pins the choice. Not a gap.
- *Circuit ceiling negative evidence.* `bridge_op_ceiling_negative.rs` exercises the producer guard, not the circuit's structural refusal. The circuit side rests on the 32-segment shape plus the digest weld. No test shows a 33-op block AIR trace failing to fold. This is fragility, not a gap (scenario C(i)).
- Recursion-profile VK mismatch (operator-known) was not encountered here.
- Related unlabeled items: l.99 (In-circuit release-batch verification) and l.100 (Release gross-amount binding) are adjacent. Step B1 shows the release gross in the leaf is the same `AMT` column that is debited, which bears on l.100, but I did not argue the coinbase-fee leg.

## Items to add to enumeration lists

- **To `security-properties.md`** (under l.94):
  - `Canonical bridge-op order in the block AIR — lock and register segments follow their host transaction's outputs, and no lock, register or new transaction follows a release, so the in-circuit op order equals native AppendBodyOps order.`
  - `Bridge-op ceiling is enforced in-circuit by the bridge-block shape — the block AIR carries no bridge-segment count, and the 32-op ceiling holds only through the fixed 32-segment bridge-block and the digest weld.`
- **To `failure-modes.md`**:
  - `Release or lock segment interleaving: an AIR that allows a bridge op of one kind after a release lets the in-circuit sequential balance/nullifier order differ from the native lock-before-release order.`
  - `Digest leaf omits a field the state transition uses (e.g. chain id), leaving it bound only through a side statement.`
- **To `code-locations.md`**:
  - `prover/validity/src/air/block_tx24.rs` eval l.3393-3413 (PREVBRG/ANYBRG/ANYREL position rules) and l.4056-4088 (HOSTW/SLKTX/SRGTX lock/register placement);
  - `node/src/chainstate/block_prescreen.hpp` (`PrescreenBody`);
  - `node/consensus/bridge_release.hpp` (`apply_releases`);
  - `node/src/consensus/bridge_op_ceiling.hpp`.
- **To `spec-statements.md`**: rule:bridgeposition (`specie-data-structures-spec.tex` l.1426-1435) and tab:consts rows for `MAX_BRIDGE_PROOFS` / `MAX_RELEASE_BATCHES` (l.2376-2377), if not already extracted.

## Missing from targets

- Same as prior runs, for A: GHSA/RustSec advisory exports for `Plonky3/Plonky3`, `telosnetwork/plonky3`, `0xPolygonZero/plonky2` and the Telos `plonky2_goldibear` fork; pristine bases `plonky3-telos-cf7bd91` and `plonky2_goldibear-3244adf7`; upstream history after them. They could go under `targets/upstream/` or `targets/specie/deps/`.
- The `nightly-2026-10-08` toolchain, to run the proposed negative tests C(i) and D(ii). This is an environment requirement.

## Ambiguities / uncertainties

- C's wording "no natively valid block is unprovable" is a liveness claim. I argued only that the bridge-count limits are equal on both sides, not overall block-AIR capacity.
