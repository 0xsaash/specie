# Sub-property Audit Run: ring slot / ring leaf / matured insertion / maturity boundary (children of "Coinbase ring and maturity agreement")

**Batch**: `security-properties.md` — children of "Coinbase ring and maturity agreement" (lines 86-89). Each child was argued on its own, from the code on both sides. None was concluded from the parent's verdict.

## Items audited
- A (Ring slot and pop/replace agreement): the argument closes. The native side is `NodeContext::ComputeRingTransition`, which uses `CoinbaseMaturityRing::slot_of = h mod N` and overwrites the slot with `this_cb`. The circuit side is the fold's inline ring update (`canonicity.rs:851-887`). Its slot is welded to the low `ring_depth` bits of the canonical height (`canonicity.rs:1106-1111`, `gadgets.rs:c_canonical_msg_word` + `c_assert_lt_p_band`). Q is linked to the previous `q_latest` or to the pinned `q_genesis_at` (`:973-980`, `:1047-1053`). Q' is welded to header `ringRoot` (`:913`). The node compares its root with header `ringRoot` at submit, admission and connect.
- B (Ring-leaf encoding agreement): the argument closes. The native leaf is `h2(c0|0, c1|0)` in both `coinbase_ring.hpp` and `consensus/ring.hpp`, and the Rust `ring_w24::leaf_of` is the same. In-circuit, `leaf_new = h2(ccb, has2·ccb1)` and `leaf_old = h2(matured_leaf, has2mat·mcb1)` (`canonicity.rs:877-887`), and the AIR zero-forces absent commitments (`block_tx24.rs:3757-3769`). A one-coin slot can be told apart from `[c0, 0]` only because present commitments are Poseidon2 outputs and so nonzero. Neither side checks nonzero explicitly, and the two sides are identical here.
- C (Matured-coin insertion agreement): the argument closes for count, ring-pop order, membership and slots. The count and order are forced by the ring leaf through `PREVMAT`/`MAT2ACC`/`has2mat ∈ {0,1}`/`t1_last` (`block_tx24.rs:3431-3446, 3761-3769`). The inserted cell is the same `o` (`NNODE = matc1·ia·o`). Slots are bound through the executionRoot leaf, `IDXLO_W`/`IDXHI_W` with `sopw ∋ smat`. One residual gap is the matured segments' *position* and `tx_index`, which is already filed as `block-air-matured-insert-position-unconstrained-exec-root-off-p5` and is not re-filed.
- D (Maturity boundary agreement): the argument closes. Natively, the pop is empty for `h < N` (the loop never reaches `k = h-N`). At `h = N` it is empty because the genesis body is always empty: genesis is header-only, and `GetBlockBody` has a height-0 fallback. For `h > N` it pops block `h-N`. In-circuit, the slot `h mod 2^d` has not been written since genesis for `h ≤ 2^d`, so `leaf_old = h2(0,0)` and zero `MAT` segments are forced. The first spendable height is `h+N+1` on both sides, because inputs must be present in the parent root (AIR RP path `smlast·(sdel+sins+smat)·(rpo - r_old)`, native `spend_at_placed` `i ∉ created`).

## Items deferred
- None.

## Items skipped (with reason)
- None. (The sibling "Ring-depth agreement" child was not assigned and is not claimed. A to D assume `ring_depth` (fold or VK) = `nRingDepth` and `nCoinbaseMaturity = 2^nRingDepth`. The second is enforced by `ConsensusInvariantsHold`. The first was not re-verified here.)

## Sub-leaves identified
- Inside A: `Ring slot index canonicity`. The fold's ring slot equals the low `d` bits of a canonical 31-bit decomposition of the authenticated height. A non-canonical decomposition (h+p) would shift the slot by 1 mod 2^d, because p ≡ 1 mod 2^24. `c_assert_lt_p_band` excludes it. The argument closes.
- Inside A: `Single-slot ring update`. The old and new leaves are folded along the same sibling targets with the same bits (`canonicity.rs:857-868`), so exactly one slot changes. The child order (`bit=1 ⇒ (sibling, node)`) matches the native `level[2j], level[2j+1]`. The argument closes.
- Inside A: `Sliding-window ring equals chained ring`. The node rebuilds the ring from the bodies of ancestors `h-1 … h-N`. The circuit carries Q across fold steps from a pinned empty genesis. By induction, slot `s` after height `h` holds block `k`'s coinbase for the unique `k ∈ (h-N, h]`, `k ≥ 1`, `k ≡ s`, and is otherwise empty, on both sides. Two invariants this depends on: (i) the genesis body is never stored or staged (genesis enters only via `BlockManager::Initialize`, and `AcceptBlockHeader` rejects `genesis-via-accept`); (ii) every ancestor coinbase in the window yields its commitment (`ComputeRingTransition` silently skips a failing `CoinbaseCommitment`, which is unreachable for parsed bodies). The argument closes.
- Inside B: `Arity binding depends on nonzero commitments`. `h2(c0,0)` for `[c0]` and for `[c0, 0]` coincide. Distinguishing them relies on Poseidon2 preimage resistance (a commitment is never `EMPTY`). This is the same on both sides, so it is no disagreement. The argument closes conditionally.
- Inside C: `Matured count forced by the popped leaf`. A third MAT makes `has2mat = 2`, which fails booleanity. A missing MAT with a nonzero popped `c0` fails `(1-t1_last)·matured_leaf = 0`. An extra MAT against a one-coin pop needs `mcb1 = 0`, which is a hash preimage. The argument closes.
- Inside C: `Matured insertion position and tx_index (P5)`. Gap: this is already filed, see Issues.

## Context loaded
- `security-properties.md`: header paragraphs and lines 70-100. `failure-modes.md`: lines 146-178 (nonempty commitment, same-block spend, op order, coinbase ring section), 298, 303, 341, 358. `spec-statements.md`: `#def-ring-structure`, `#def-ring-pop-insert` (lines 489-497), `#bodygrammar-matured-slots` (451-453), P5 (137), `#blockproof-presence-bits`, `#blockproof-eq1-matured`, `#blockproof-eq2-ring-push`, `#blockproof-eq4-5-ring-slot-salt` (675-717), genesis (841), `Q_genesis` KAT (861). `code-locations.md`: the ring and matured entries (lines 29-43, 113-119, 137-143, 384-389, 433-445, 481-492, 584-591, 908-915, 1154, 1171, 1424-1441, 1455-1463, 1516-1537, 1594-1616).
- Code read:
  - Native: `node/src/chainstate/coinbase_ring.hpp` (all); `node/consensus/ring.hpp` (all); `node/src/node/node_context.cpp`: `RingDepth`, `GetBlockBody` (3155-3190), `ComputeRingTransition` (3192-3246), `AssignPlacementForMint`, `DeriveV9Transition` (3267-3316), `GetConfirmedRingWitnessByHash` (3493-3546), `DeriveCheckedEffects` and `VerifyBlockRootsForAdmission` (3843-3937); `node/src/chainstate/block_transition.cpp` (1-200: `AppendBodyOps`, `BuildBlockOps`, `AssignPlacement`, `BuildPlacedBlock`, `SerializeEffects`); `block_commit.cpp` Connect effects block (198-232); `chainparams.cpp` (genesis, `ConsensusInvariantsHold`, per-network depths); `block_manager.cpp::Initialize`; the pending-payload staging paths; `witness_emitter.cpp::BuildRingSlotWitness`; the `SPECIE_ENSURE` definition.
  - Circuit and prover: `prover/fold/specie-fold/src/canonicity.rs` (700-1130); `gadgets.rs` (`c_perm24`, `c_canonical_msg_word`, `c_assert_lt_p_band`, `c_bind_height_limbs`); `fold_core.rs` (`precheck_header_canonicity`, `ring_statement_from_slot`, `entering_height`, `fold` 680-880); `prove.rs::parse_block_body` (260-330); `prover/validity/src/air/block_tx24.rs` (3330-3470, 3690-3830; PI builder 3076-3120); `ring_w24.rs` (`slot_of`, `leaf_of`, `root`, `path`, `q_genesis_at`); `poseidon2_w24.rs::hash_two_n12`.
- Prior material consulted: `runs/sub-properties/state-coinbase-ring-execroot-parents.md`, and the issues `block-air-matured-insert-position-unconstrained-exec-root-off-p5.md` and `block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row.md`.

## Argument summary

Common assumptions (siblings, not argued here):
- (H1) The in-circuit `c_perm24` (first 12 lanes of the width-24 permutation) and the native `hash_two_n12` / `h2` are the same function, and the AIR `emit_perm` sites compute it.
- (H2) The coinbase commitment and salt functions agree (`CoinbaseCommitment` / `commitment_of_12` + `coinbase_salt_12`).
- (H3) The authenticated height agrees (fold `new_height = condition·inner_height + 1` vs `parent->nHeight + 1`).
- (H4) `ring_depth` in the fold and VK equals `nRingDepth`, and `nCoinbaseMaturity = 2^nRingDepth`.

Adversary: any block producer or prover. They pick the body, the witness bundle and the trace. They cannot forge proofs or invert Poseidon2.

### A: Ring slot and pop/replace agreement

Claim (strongest reading): for every height `h ≥ 1`:
1. (i) The node derives `Q'_node` = root of the parent ring with slot `h mod N` overwritten by block `h`'s coinbase commitments in output order. It accepts only if the header `ringRoot` equals `Q'_node`.
2. (ii) Every valid fold step at `h` attests that header `ringRoot` = (entering Q with slot `h mod 2^d` overwritten by `ring_leaf(ccb, ccb1)`), where the entering Q is the previous step's `q_latest`.
3. (iii) For every node-accepted block, an honest prover can satisfy (ii).

1. **Native slot and replace.**
   - `ComputeRingTransition` (`node_context.cpp:3192-3246`) builds `CoinbaseMaturityRing(N)`. It pushes each ancestor `k ∈ [max(0,h-N+1), h-1]` at `slot_of(k)`.
   - It diverts `k = h-N` into `matured_out` instead of pushing it, then executes `ring.push(ring.slot_of(height), this_cb)`. `push` assigns (`data[i] = coins`), so the slot contents are replaced, not appended.
   - `slot_of(h) = h % data.size()`, with `data.size() = N` asserted to be a power of two.
   - The root is the h2 Merkle over N leaves (`coinbase_ring.hpp:70-82`).
   - `DeriveV9Transition` returns it. `DeriveCheckedEffects` (`:3864`), `VerifyBlockRootsForAdmission` (`:3926`) and `SubmitBlock` (`:2904-2939`) reject `ringRoot != index.ringRoot`.
2. **Circuit slot.**
   - `ring.statement()[4·RW]` is split into `ring_depth` bits (`canonicity.rs:850`), which fixes the slot below 2^d.
   - It is connected to `le_sum(hcanon_bits[0..ring_depth])` (`:1106-1111`).
   - `hcanon_bits = c_canonical_msg_word(new_height)` is a 31-bit decomposition. `c_assert_lt_p_band` forces `bits[24..31] all 1 ⇒ bits[0..24] = 0`, i.e. value ≤ p-1, so the decomposition is unique. The slot is therefore `h mod 2^d` exactly.
   - The same bits feed the block AIR's `PI_HEIGHT` limbs (`c_bind_height_limbs`), so the slot height is the salt and emission height.
3. **Circuit replace.**
   - The old and new leaves are folded up the same `siblings` with the same `bits` (`:857-868`), so Q and Q' differ in exactly that one slot.
   - The selected order is `bit=1 ⇒ input = (sibling, node)`, the same as the native `level[2j], level[2j+1]` with the leaf index LSB-first.
   - `leaf_new` is welded to `h2(ccb, has2·ccb1)` (`:877-887`), and `ccb`/`ccb1` are the block AIR's coinbase commitments (`block_tx24.rs:3752-3760`).
4. **Circuit anchoring of Q and Q'.**
   - Q is anchored to the authoritative chain value. `q_in = condition ? inner.q_latest : q_initial` must equal `ring_q` (`:1047-1053`). `q_initial` is copied from the inner proof and asserted equal to the constant `q_genesis_at(ring_depth)` (`:973-980`), so at every depth of the recursion the initial Q is the empty ring.
   - Q' is anchored twice: it is welded to the header limbs `pow_words[PW_OFF_RINGROOT..]` (`:913`) and to `q_latest` (`:983`). The header limbs are hashed canonically into the block id (`c_pow_hash_combiner` applies `c_canonical_msg_word` to the root limbs), so the bound header bytes are unique.
5. **Equality of the two rings (induction).**
   - Circuit: after step `h`, slot `s` holds the last write `k ≤ h` with `k ≡ s (mod N)`, `k ≥ 1`, or is empty if there was none.
   - Native: after `ComputeRingTransition` at `h`, slot `s` holds block `k` for the unique `k ∈ (h-N, h]` with `k ≡ s`. It is empty if `k = 0` (genesis body is empty, see D) or if `k < 0` (never written).
   - These are the same function of the chain. Base case: `h = 1` with empty Q on both sides. So `Q_entering(circuit) = Q_parent(node)`, and by 1-4, `Q'_circuit = Q'_node` whenever the coinbase lists agree (B and the sibling presence-bit child).
6. **Completeness.**
   - `GetConfirmedRingWitnessByHash` (`:3493-3546`) rebuilds the *parent* ring. It also pushes `k = h-N` into its slot and opens `slot_of(height)` with the leaf and siblings (`witness_emitter.cpp:207-217`, the same bottom-up `path()`).
   - `fold_core::fold` computes Q from that opening. `precheck_header_canonicity` checks it against the previous `q_latest` (`fold_core.rs:82-88`). `ring_statement_from_slot` computes Q' from the coinbase leaf and requires `q_new == header ringRoot` (`:871-878`).
   - For an honest node block every check holds, because the node ring equals the circuit ring (step 5).

The argument closes. One test would settle the remaining doubt cheaply: a regtest chain (N = 8) of 17 blocks with alternating 1 and 2 coinbase outputs, comparing `ComputeRingTransition` roots with `FoldProver` / `q_latest` at every height. A fault injection that confirms slot sensitivity: change `slot_of` to `(h+1) % N` in a copy of `coinbase_ring.hpp` and confirm `bundle_chain_conformance` fails at h = 1.

### B: Ring-leaf encoding agreement

Claim: for every slot list `L` with `|L| ≤ 2`, the node's `leaf_of(L)` equals the circuit's leaf for the same list. Distinct lists that either side can produce give distinct leaves.

1. **Native.** `CoinbaseMaturityRing::leaf_of` (`coinbase_ring.hpp:52-58`) and `specie_core::CoinbaseRing::leaf_of` (`ring.hpp:34-40`, used for the witness) both compute `h2(L[0] or 0, L[1] or 0)`. Both fail closed (`SPECIE_ENSURE` abort) on `|L| > 2`. `RING_SLOT_LANES == MAXCB == 2` is static-asserted. The Rust `ring_w24::leaf_of` is identical (panics above MAXCB).
2. **Circuit, new leaf (push).** `h2(ccb, has2·ccb1)`.
   - `ccb` is segment 0's commitment. Segment 0 is always the coinbase: `scb` is preprocessed and must be an insert.
   - `ccb1` is the commitment of the `scb2` row and is zero unless `has2` (`block_tx24.rs:3755-3760`).
   - `scb2` is only on segment 1 and equals `has2` there (`:3340-3345`). So the lanes are `(c0, c1)` for two coinbase outputs and `(c0, 0)` for one, which matches the native leaf.
   - `has2` booleanity rests only on segment 1's `sc0` row. That is already filed as Info (`block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row`) and not re-filed.
3. **Circuit, old leaf (pop).** `h2(matured_leaf, has2mat·mcb1)`.
   - `matured_leaf` is the first MAT segment's `o`, or 0 when there is none (`:3443-3446`, `:3761-3765`).
   - `mcb1` is the second MAT segment's `o`, and is 0 unless `has2mat` (`:3766-3769`). `has2mat` is explicitly boolean (`:3442`).
   - This is the same encoding as the native `leaf_of(popped)`.
4. **EMPTY padding.** `EMPTY = W12ZERO` / `ZERO12` on all sides. The empty slot is `h2(0,0)`, and the genesis root is `z_{d+1}` on all three implementations (`RingGenesisRoot`, `q_genesis_at` in C++ and Rust).
5. **Non-collision.** `[c0]` and `[c0, 0]` would collide, but no side can produce a 0 commitment: commitments are Poseidon2 permutation outputs (`oo` at the sc1 perm site, native `CoinbaseCommitment`). The spec's "every present commitment MUST differ from EMPTY" is therefore met by preimage resistance on both sides, not by an explicit check. Both sides are identical, so there is no disagreement. `[]` and `[0, 0]` likewise.

The argument closes (conditional on H1 and preimage resistance). Test: a `ring_w24` vs `coinbase_ring.hpp` KAT over `[]`, `[c0]`, `[c0,c1]` at depths 3 and 7 (the `conformance/` ring KAT, if present, plus `ring_statement_from_slot_matches_the_held_ring`).

### C: Matured-coin insertion agreement

Claim: for every height `h`, the set inserted into S is the same on both sides. The node inserts exactly the popped list `M = cb(h-N)` (or `[]`), in ring-pop order, at the body's `matured_slots`, and requires `n_mat = |M|`. A valid proof inserts exactly `M`, in that order, at slots that equal the body's (via the attested executionRoot), with count `|M|`.

1. **Native.**
   - `matured_out` comes from `ComputeRingTransition` as block `h-N`'s commitments in output order `j = 0,1`.
   - `BuildBlockOps` (`block_transition.cpp:89-101`) requires `bb.matured_slots.size() == matured_cb.size() ≤ MAXCB` (the count check; a mismatch makes `DeriveV9Transition` false, so connect gives Mismatch and admission gives LIE). It then emits `OP_COINBASE_INSERT(matured_cb[j], tx 0, matured_slots[j])` first.
   - At connect, `BlockCommit::Connect` (`block_commit.cpp:198-232`) recovers `n_matured` from the node-derived effects, re-checks `bb.matured_slots.size()`, and rebuilds the ops. `BuildPlacedBlock` puts them into `coinbase_matured` in op order. `ApplyPlaced` creates them first, each at its slot.
2. **Circuit: membership and order are forced by the popped leaf (the ring-leaf weld).** `leaf_old` is authenticated against the entering Q (A), so it equals the node's `h2(m0|0, m1|0)`.
   - `|M| = 0`: `matured_leaf = 0` and `has2mat·mcb1 = 0`. A MAT segment would set `matured_leaf = o ≠ 0` (H1), so there is no MAT.
   - `|M| = 1`: `matured_leaf = m0`, so `t1_last = 1`, i.e. at least one MAT, and the first has `o = m0`. A second MAT would need `has2mat = 1` (`MAT2ACC` counts every later MAT; a third gives 2, which is not boolean) and then `mcb1 = 0`, which is impossible.
   - `|M| = 2`: `has2mat·mcb1 = m1 ≠ 0`, so `has2mat = 1`: exactly two MATs, the first `o = m0` and the second `o = m1`. Ring-pop order is therefore trace order among the MATs.
   - Each MAT row inserts its `o` into S: `NNODE = (sicm1 - scbc1 - scb2c1 + matc1)·ia·o` (`:3503-3507`). `smat ⇒ ia` (`:3360`), so a MAT is never inactive.
3. **Circuit: slots.**
   - The MAT path bits accumulate to `IDXLO/IDXHI`, which are copied to `IDXLO_W/IDXHI_W` (`sopw = ia·(1 - scb - scb2 - slock - sreg)` includes MAT, `:3448-3456`).
   - These go into the exec leaf `[2, TXIDX, idx_lo, idx_hi, 0…] ‖ o`. The fold welds the op digest to header `executionRoot` (`canonicity.rs:914`).
   - The node recomputes executionRoot from `bb.matured_slots[j]`. For any node-accepted header, the circuit's MAT slots are therefore the body's matured slots, in the same order.
   - Slot range: 30 path levels give `< 2^30 = CAPACITY`, and the body parse checks `< LEDGER_CAPACITY`.
   - Emptiness (P3) is a sibling property: the RP path includes `smat` (`:3533`), and natively `create_at_placed` puts the slot in `created`.
4. **Completeness.**
   - The node supplies the preimages of block `h-N` (amount, owner, `CoinbaseSalt(h-N, j)`) in `j` order (`GetConfirmedRingWitnessByHash`).
   - `prove.rs::parse_block_body` (`:289-297`) requires `matured_slots.len() == matured.len()`, then places the MAT segments immediately after the coinbase segment(s) at the body's slots. `fold_core` checks that each bundle S-path index equals the recorded slot (`:802-816`).
   - The honest PI builder exposes `mcb0`, `mcb1` and `nmat ≥ 2` (`block_tx24.rs:3076-3104`).
   - Matured amounts are below 2^32 (A_MAX) and pass the `g_amt` 16-bit limb checks.
5. **Gap (already filed).** Nothing ties MAT segments to "before any delete or release" or to `TXIDX = 0`. A prover can place them after the transactions or releases. The ring weld, the count and the slots are unaffected, but the attested executionRoot is one no node computes for any body. Filed as `block-air-matured-insert-position-unconstrained-exec-root-off-p5` (Low). The count, order and slot parts of C are unaffected; only the "P5 position" facet fails. Not re-filed.

The argument closes for C as worded (exactly the popped entries, in ring-pop order, at the body's slots, count checked), with the P5 position gap recorded against the existing issue. Fault injection: in a copy, drop the `t1_last` constraint (`block_tx24.rs:3443-3446`) and confirm that a trace with one MAT against an empty pop is then accepted. Also confirm that `bundle_entry_negatives` / `derive_bundle_gate` catch a swapped `matured` preimage order (the ring weld should fail).

### D: Maturity boundary agreement

Claim: for `1 ≤ h ≤ N = 2^d` both sides pop the empty list (`n_mat = 0` is required). For `h > N` both pop `cb(h-N)`. A coinbase created at `h` is first spendable at `h+N+1` on both sides.

1. **Native, `h < N`.** The loop runs `k = h-1 … 0`. After genesis `a = nullptr`, and `k = h-N < 0` is never reached, so `matured_out = []`.
2. **Native, `h = N`.** `k = 0` is genesis. `GetBlockBody(genesis)`:
   - `m_blockindex` holds only bodies indexed at connect (`IndexConfirmedBlock` callers at `:2113`, `:2387`, `:5141`, none for height 0);
   - genesis never gets `BLOCK_HAVE_DATA` (only connect `coin_state_commit_sink_graft.cpp:308` and `SubmitBlock :2956` set it, and genesis cannot be connected or accepted: `BlockManager::Initialize` only, `genesis-via-accept`);
   - a pending body needs `AcceptBlockHeader` to succeed first;
   - so the height-0 fallback returns an empty body, and `matured_out = []`.
   
   This is consistent with the spec ("Genesis has … no coinbase … no serialized producer body").
3. **Native, `h > N`.** `k = h-N ≥ 1`, so `matured_out = cb(h-N)`. A missing body there is an `io_error` (fatal or DEFER), never a silent empty pop.
4. **Circuit.** By A step 5, the entering slot `h mod 2^d` is empty iff it was not written in `(h-N, h)`. For `h ≤ N` the only candidate writer would be block 0, which never writes (the circuit has no genesis step; `q_initial` is the empty ring). So `leaf_old = h2(0,0)`, and by C step 2 there are zero MATs. For `h > N` the slot holds `cb(h-N)`.
5. **The boundary is the same.** Both use `≤ N` (not `< N`), because the genesis slot (slot 0) is empty on both. Heights are equal by H3. `N = 2^d` by H4.
6. **First-spendable height.**
   - A coin matured at `h+N` is in S after block `h+N`.
   - Natively, `spend_at_placed` rejects a slot in `created` (same block) and requires parent presence. In-circuit, a DEL requires `rpo = r_old` with `RPNODE` starting at the commitment, i.e. presence in the parent root.
   - So the earliest spend is at `h+N+1` on both sides, as the spec states.

The argument closes. Scenario test: regtest (N = 8). At `h = 1` use 2 coinbase outputs; at h = 7, 8, 9 expect matured counts 0, 0, 2 natively (`DeriveV9Transition` with `matured_slots` of size 0/0/2). Prove the same blocks with the bundle path. Negatives: a body with `n_mat = 1` at `h = 8` (native LIE; the fold `parse_block_body` gives `MaturedCountMismatch`, and a forged trace fails the ring weld), and an attempted spend of the matured coin at `h = 9` (both reject) vs `h = 10` (both accept).

## Issues filed
- None new. Related, already on file and not re-filed:
  - `issues/plausible/block-air-matured-insert-position-unconstrained-exec-root-off-p5.md`: the P5 position facet of C.
  - `issues/plausible/block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row.md`: the `has2` mask used by the B push leaf.

## Unanchored findings
- None.

## Out-of-batch findings / out-of-scope observations
- **Liveness, out of scope (`node-liveness`), not traced to reachability.** `CoinbaseMaturityRing::push` and `leaf_of` use `SPECIE_ENSURE`, which calls `std::abort()`, when given more than 2 commitments. Body parsing allows 1..32 coinbase outputs, and the per-block MAXCB check happens only in the block's own `DeriveV9Transition` / `ComputeRingTransition` (`this_cb.size() > MAXCB` returns false). If a descendant's ring were ever derived (admission, `GetConfirmedRingWitnessByHash`) while a not-yet-rejected ancestor in the window had 3 or more coinbase outputs, the node would abort rather than reject. I did not trace whether such an ancestor can be in a child's window before it is marked failed. Noted for the liveness audit.
- `ComputeRingTransition` and `GetConfirmedRingWitnessByHash` silently skip an ancestor coinbase output whose `CoinbaseCommitment` fails, instead of failing the derivation. This is unreachable for parsed bodies (owner canonicity and A_MAX are checked at parse), but it makes the ring's correctness depend on that parse invariant.
- Known, recorded once: the checked-in fold verifying keys, `docs/spec/verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62). A rebake is pending. No effort spent.

## Items to add to enumeration lists
- **To `security-properties.md`** (child of "Coinbase ring and maturity agreement"): `Ring-state reconstruction agreement — the node's sliding-window ring rebuilt from the last N ancestor bodies (genesis body empty, no commitment silently skipped) equals the circuit's chained ring root carried from the pinned empty genesis.`
- **To `failure-modes.md`** (under Coinbase ring and maturity disagreement): `Natively rebuilt ring diverges from the circuit's accumulated ring because an ancestor body in the window is read differently from what was committed (a stored or staged genesis body, a coinbase output skipped when its commitment fails, an ancestor body from another branch).`
- **To `failure-modes.md`**: `Ring slot index taken from a non-canonical bit decomposition of the height (h + p), shifting the slot by one mod 2^d, because p ≡ 1 mod 2^24.`
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp::GetBlockBody()` lines 3155-3190: height-0 empty-body fallback that the maturity boundary relies on.
  - `prover/fold/specie-fold/src/canonicity.rs` lines 851-887: ring inline update and the `leaf_old`/`leaf_new` welds to the matured and coinbase PIs.
  - `canonicity.rs` lines 973-983: `q_initial` pinned to `q_genesis_at`, `q_latest` = Q'.
  - `prover/fold/specie-fold/src/gadgets.rs::c_canonical_msg_word` / `c_assert_lt_p_band`: canonical height bits used for the ring slot.
  - `prover/validity/src/air/block_tx24.rs` lines 3761-3769: `matc1_first`/`matc1_second` PI welds.
- **To `spec-statements.md`**: none (def:ring, bodygrammar matured slots, genesis and blockproof equalities 1/2/4 are already extracted).

## Missing from targets
- None (only the toolchain to run the suggested tests, which is already recorded in `missing.md`).

## Ambiguities / uncertainties
- C's "in ring-pop order" is read as "order among the matured inserts". Position relative to transactions is P5 and is covered by the existing issue.
- The arguments rest on H1–H4, which are sibling properties: the hash-site equivalence and ring-depth agreement were not re-verified in this run. If ring depth differed between the node and the VK on some network, A and D would fail there. That is the unassigned "Ring-depth agreement" child.
