# Sub-property Audit Run: prover pre-checks, height range, fork activation, state capacity

**Batch**: `security-properties.md#soundness-circuit-acceptance-implies-node-acceptance/prover-side-pre-checks` (A) and three children of `#agreement-over-the-full-parameter-domain` (B, C, D).

**Items audited**:
- A (Prover-side pre-checks are neither sole enforcement nor stricter than the node): the argument closes for the production fold path (`OP_PROVE_BUNDLE` → `specie_fold_prove_bundle` → `FoldCore::fold`).
  - Every rule-bearing pre-check has an AIR or fold counterpart, so it is not sole enforcement.
  - Every pre-check is implied by a node connect rule on the same values, so it is not stricter.
  - The producer-only template path (`build_block_from_body`, `try_build_block_with_batch_witnesses`) was read only at outline depth. It does not decide verdicts on other nodes' blocks.
  - No issue filed.
- B (Height-range agreement): the argument closes for 1 <= h <= `HIST_MAX_HEIGHT` = 2^24 - 2.
  - Every in-circuit height-dependent schedule is at least as wide as 2^24: emission and security-fee eras (27 one-hot eras plus a limb-wise terminal), fork table (29 bits), release ramp (29 bits), expiry (32-bit limb-wise), coinbase salt (field element < p), ring slot (low canonical bits).
  - Above the cap, the only gap is the already-filed `node-has-no-native-cap-at-hist-max-height-aggregate-does`. Not re-filed.
- C (Fork-activation agreement): the argument closes for the activation mechanism.
  - C++ `fork_id_at_in`, Rust `fork_id_at_in` and the AIR interval constraints have the same semantics ("last entry with activation <= h").
  - The C++ and Rust schedule tables are checked equal entry by entry by `ci/prover_checks/test_source_guards.py`.
  - The only fork-keyed rule on either side is the signing domain: transaction digest, release batch domain and bridge-block domain.
  - Production schedules hold only fork 0, so non-zero activation is exercised only through the test schedule.
  - No issue filed.
- D (State-capacity premise): the agreement argument closes, and the numeric premise holds.
  - Agreement: `CAPACITY` = 2^30 and depth 30 on both sides. P1 and P3 are checked natively. P4 imposes no allocator policy in-circuit. So a node-valid block always names slots the circuit can open as empty, and a full tree makes both sides fail in the same way.
  - Premise: it holds at `HIST_MAX_HEIGHT` under my own bound. The documented derivation, however, omits sub-FLOOR lineages. This is recorded as an out-of-scope observation because it is liveness only, not a disagreement.

**Items deferred**:
- None of A-D. One partial deferral is inside A: the producer template path's release pre-screen was not compared line by line against the node (see Sub-leaves, A6).

**Items skipped with reason**:
- None.

**Sub-leaves identified**:
- Inside A, `A1 header pre-checks are implied by native header rules and carried in-circuit`: closes.
  - Checks: canonical `stateRoot`/`ringRoot`/pow words, `target_from_nbits`, `meets_target`, `hashPrev == prev id_latest`, ring `Q_old == prev Q_latest`.
- Inside A, `A2 body rule screens in parse_block_body equal the node's rules over the same records`: closes.
  - Screens: ramp release, matured count, signatures, capacity class, coinbase count, bridge-op ceiling.
- Inside A, `A3 sequential bridge-witness replay (precheck_sequential_bridge_witness) checks only node rules and bundle consistency`: closes.
- Inside A, `A4 fold release screen (accept_batch_release_self_cert) is the node's screen minus registry pins, and every check it makes has an in-circuit counterpart`: closes.
- Inside A, `A5 prove_step bindings (network row, parent triple, class index) are bundle/aggregate-consistency checks, not rules`: closes. The mainnet-genesis exclusion is an existing issue.
- Inside A, `A6 producer template pre-screens are not stricter than the node`: only partially argued (outline). It affects which blocks this node builds, not verdicts on received blocks.
- Inside D, `D1 state-tree slot domain and placement predicates are identical (CAPACITY, P1, P3, no in-circuit allocator)`: closes.
- Inside D, `D2 live-occupancy bound at HIST_MAX_HEIGHT stays below CAPACITY`: holds numerically, but the spec's derivation is incomplete (see below).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`.
- Lists:
  - `security-properties.md` (property paragraph and lines 125-160)
  - `failure-modes.md` (enforcement-channel, height, fork, completeness, rarely-reached-predicate sections)
  - `spec-statements.md` (placement P1-P5, `#secprop-inv-state-capacity`, line 833 occupancy bound, bridgeimt capacity)
  - `code-locations.md` (fold pre-check and screen entries)
- Research only: prior run `domain-completeness-soundness-paramdomain-parents.md`, `txauth-expiry-fee-conservation.md` (expiry argument), and the two related plausible issues (HIST_MAX cap, sec-fee era mod p).
- Code, prover:
  - `prover/fold/specie-fold/src/fold_core.rs` (60-91, 179-185, 516-915, 964-1116)
  - `prove.rs` (225-405)
  - `screen.rs` (whole)
  - `abi.rs` (`specie_fold_prove_bundle`)
  - `canonicity.rs` (1076-1125)
  - `gadgets.rs` (209-233, 380-437)
  - `prover/validity/src/signing_domain.rs`
  - `air/fork_domain_model.rs::production_pairs`
  - `air/block_tx24.rs` (1285-1320, 2210-2230, 3695-3740, 3915-3934, 4036-4180, 4355-4404)
  - `air/bridge_block24.rs` (1226-1250, 1440-1475, 2060-2115)
  - `state_machine.rs` (emission, sec-fee, `check_release_amount`)
  - `tx_wire.rs::dig`
- Code, node:
  - `node/consensus/signing_domain.hpp`
  - `node/consensus/ledger.hpp` (constants, emission, sec-fee, release fee, `validate_inner` floor rule)
  - `node/consensus/indexed_tree.hpp`, `node/consensus/indexed_ledger.hpp` (allocator, `spend_at`/`create_at`)
  - `node/consensus/poseidon2_w24.hpp::coinbase_salt_12`
  - `node/src/ledger/ledger_abi.cpp` (value-keyed validation tree)
  - `node/src/chainstate/chainparams.cpp` (network expiry disabled)
- Other: `ci/prover_checks/test_source_guards.py`, `docs/security/SECURITY-PROPERTIES.md` (INV-STATE-CAPACITY), spec tex lines 1360-1395.

## Argument summary

### A: Prover-side pre-checks are neither sole enforcement nor stricter than the node

**Claim (strongest reading).** Let P be any native check the prover runs before or around proving a block.

- **Soundness half.** If P encodes a consensus rule, the AIR or fold circuit (or the VK-fixed shape) enforces the same rule. A prover that skips P cannot then obtain a valid proof for a block violating it.
- **Completeness half.** For every block the C++ node accepts, with the node-supplied bundle, parent aggregate and load class, P passes.

The adversary is any prover (soundness) and any block producer (completeness).

**Which path is production.** The node folds only through `OP_PROVE_BUNDLE` (`node/src/consensus/fold/prover_client.hpp:32,57`), which reaches `specie_fold_prove_bundle` (`abi.rs:603`). That function calls `decode_bundle`, then `fold_stateless`, then `FoldCore::fold` (`fold_core.rs:668`). `OP_PROVE` / `specie_fold_prove` is the retired stateful path (`server.rs:223` message). The pre-checks in order:

1. **Header encoding.**
   - Checks (`fold_core.rs:710-712`):
     - `word_from_bytes_checked_12(state_root/ring_root)`
     - `hdr.pow_words()`
   - Completeness: the node rejects non-canonical header roots before PoW (ticked sibling "Canonical Word encoding of header roots").
   - Soundness: the in-circuit pow words go through `c_canonical_msg_word`/band checks.
   - Result: not stricter, not sole.
2. **`precheck_header_canonicity`** (`fold_core.rs:60-91`).
   - Checks:
     - `target_from_nbits`, `meets_target`
     - `hashPrev == prev id_latest`
     - `root_from_path(ring_slot) == prev Q_latest`
   - Completeness:
     - PoW and nBits decoding equal the node's (ticked PoW sibling).
     - `hashPrev` linkage holds because the node supplies its own parent's aggregate.
     - The ring check is a consistency check of the node's own bundle against its own parent aggregate. It is no consensus rule.
   - Soundness:
     - In-circuit `c_pow_hash_combiner` and the nBits band check PoW.
     - The `hashPrev`/id weld holds linkage.
     - The ring wrap is welded to `Q_latest`.
   - The comment at `fold_core.rs:58-59` says these checks exist only because plonky2 `prove` does not re-check welds. They are honest-prover hygiene, not enforcement.
3. **Load class** (`fold_core.rs:717-720`).
   - Check: `load_class ∈ SIG_CLASSES`.
   - The class is node-supplied and the node picks it from {128,256,512}.
   - In-circuit, the one-hot `class_sel` selects among the three class wrappers.
4. **`parse_block_body`** (`prove.rs:260-405`).
   - Wire decode (`deserialize_producer_body_batch_v2`).
     - The node serializes this framing itself from its parsed body. Prior sibling runs showed the Rust bounds are no tighter than the node's.
     - Emission is taken from `emission(h)`, not the wire.
   - Ramp (`h <= AGG_LAG` with releases or batches, `:279`).
     - The node rejects in `PrescreenBody`/`SubmitBlock`.
     - In-circuit, `srel · (h - (AGG_LAG+1) - d) = 0` with d 29-bit (`block_tx24.rs:4042-4051`).
     - A body with batches but no releases is not grammatical on the node side (`n_batches` exists only if releases are present).
   - Matured count.
     - The check equates two node-produced counts (body `matured_slots` and bundle preimages).
     - In-circuit, the ring weld ties matured inserts to the popped ring leaf.
   - `dig` never fails. `tx_wire.rs:889-905` returns `Ok` on every path, so `TxDigestFailed` is unreachable.
   - Signatures.
     - The check is `xmss_sig::deserialize` + `verify` under `trace_signing_domain()`, which `TraceDomainGuard::set(net, entering_height)` sets at `fold_core.rs:685`. That equals `domain_limbs(network, h)`, the same pair the node uses in `VerifyBlockBodySignatures` (ticked signing-domain and wire-decode siblings).
     - In-circuit, WOTS+ and XMSS are verified inline, with the digest domain limbs pinned to `PI_NETWORK` and the fork table (`block_tx24.rs:4120-4177`).
   - Capacity class.
     - The check is `n_real > load_class || n_real_segs > 8·load_class-1` (`:368`). It is the same predicate as `L_cap <= c` over the same terms. The node selects the smallest fitting c, so it passes.
     - In-circuit, the class wrapper's fixed segment and signature counts enforce it.
5. **Coinbase count 1..=MAXCB** (`fold_core.rs:732`).
   - The node rejects outside 1..=MAXCB at connect.
   - In-circuit, segment 0 is always the coinbase, and SCB2/PI_HAS2 bound it to at most 2 (ticked coinbase sibling).
6. **Bridge-op ceiling and witness shape** (`:738-768`).
   - `within_bridge_op_ceiling` equals the node's `BridgeOpsWithinCeiling` (<= 32).
   - In-circuit, `MAX_OPS` rows in the bridge block.
   - The bundle-op-kind/order checks are consistency checks of the node's bundle.
7. **`precheck_sequential_bridge_witness`** (`fold_core.rs:964-1116`).
   - Lock.
     - The registry path must open the running root, and the balance is credited with `checked_add`.
     - The node rejects a lock to an unregistered chain.
     - A u64 credit overflow would need more than 1.8·10^19 units against a terminal supply of about 2.1·10^13, so it is unreachable.
   - Register.
     - Strict IMT ordering (`low < chain_id < next` or `next = 0`), new slot empty, previous slot occupied.
     - Natively, duplicate registration and the IMT insert are rejected in the same order.
     - The next-index rule is forced in-circuit by `ALLOC_IDX` (`bridge_block24.rs:1488`).
   - Release.
     - `release_net(height, gross)` agrees with C++ `release_net` (`ledger.hpp:179-190`): A_MAX = u32::MAX, `MAX_RELEASE_AMOUNT`, `max(F_FEE, ⌊2·bps·a/10^4⌋)`, net >= FLOOR.
     - In-block `nf_key` uniqueness and the nullifier IMT splice match native running-root nullifier insertion.
     - `balance - gross >= 0` matches the native reserve-underflow reject.
   - Operation order is all locks and registrations in tx order, then releases. This is P5 order and the node's order.
   - Soundness: every one of these is carried by the bridge-block AIR. A prior ticked sibling ("sequential register/lock") argued the per-operation root chaining.
8. **Release screen `accept_batch_release_self_cert`** (`fold_core.rs:773-800`, `screen.rs:88-186`).
   - Completeness. It is the same function as the node's `accept_batch_release_stateless` with `reg_pins = None`, so it is weaker, over the same records (re-parsed from the same producer body) and the same anchor (the running registry entry of the batch's chain). The node's screen already returned `Foldable`, so this one does too.
   - Soundness. Each check has a circuit counterpart:
     - Count 1..=32 and `b_cnt`: batch PI count and `BSEL`.
     - `check_release_amount`, range below 2^32: 16-bit amount limbs.
     - Cap: `cap_l` rows, `bridge_block24.rs:2060-2072`.
     - Floor on the net: the `g_floor` term includes `sc0·srel`, `block_tx24.rs:3701-3711`.
     - Single chain per batch: `CHAIN_ID == sel_cid`, `bridge_block24.rs:1444-1464`.
     - `cfg[0] = 1`, `cfg[2..] = 0`: `cmp_en = s_reg + s_rel`, `:1348`, `:1467-1472`.
     - `chain_id_12(param_words) == chain_id`: in-circuit chain-id fold on `cmp_en` rows.
     - Proof and VK verify: the in-fold batch wrap verification bound to `VK_COMMIT`/`BURN_CONTRACT` of the registered chain (`:1458-1463`).
   - The registry pins that only the node screen checks (`reg_vk_commit`, `reg_burn_contract`) are carried in-circuit by the `W_PARAM`/registry binding. That is why the fold may skip them.
9. **Slot-index match, `witnesses_from_bundle`, ring `q_new == header ringRoot`, bridge root** (`:802-901`).
   - Each compares node-supplied bundle data against the node's own header.
   - An honest bundle for a node-valid block passes: the header roots are the node's own recomputed roots, which are the ones the circuit computes (ticked "Header roots bound to computed post-state").
   - In-circuit, the state-tree segment walk, ring weld and bridge-root weld enforce them.
10. **`prove_step`** (`:516-664`).
    - Checks: genesis/network row, block network PI == prover network, parent triple == prev aggregate latest triple.
    - These are consistency checks between the block proof the prover just built and its own parent aggregate. The fold enforces them (`c_pin_network_from_genesis`, `PI_NETWORK` weld, parent-triple weld).
    - Mainnet is excluded by `UnpinnedGenesis`, which is the existing issue `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table`.
11. **`check_trace` and the wrap `OodMismatch` check.** These check the honest prover's own trace against the AIR it is about to prove. By construction they are neither stricter nor sole.

**Gaps.** None that remain open.

- Ramp, coinbase count, op ceiling and release amount are checked three times (node, fold pre-check, circuit) with identical constants. The one-home `state_machine` constants back the Rust side. C++ has separate literals (`ledger.hpp`) with equal values, which I checked.
- To confirm: run `parse_block_body` and `FoldCore::fold` on node-produced boundary blocks:
  - h = AGG_LAG+1 with a release
  - S_real = 8c-1 with matured = 2
  - a 32-op bridge block with 4 batches
  - a release with gross = `MAX_RELEASE_AMOUNT` and with net exactly FLOOR at the terminal era

  Expect no `RuleScreenDisagreement`. Fault-inject: delete each pre-check and confirm the circuit (`check_trace` or wrap) still rejects the corresponding invalid body.

### B: Height-range agreement

**Claim.** For every height the node admits, each in-circuit height-dependent schedule computes the node's value.

**Native domain.** `nHeight` is `int32`, there is no native cap (existing issue), and network expiry is disabled (`nNetworkExpirationInterval = 0` on all networks, `chainparams.cpp:170,185,211`).

**Circuit height.**
- The fold counter `new_height = condition·inner_height + 1` (`canonicity.rs:1084`) goes through `c_hist_height_bits` (31-bit canonical split with `c_assert_lt_p_band`, bits 24..30 zero; `gadgets.rs:405-422`) and `c_hist_append` (no carry-out). So 1 <= h <= 2^24 - 2.
- `hcanon_bits` feeds both the ring slot (low `ring_depth` bits) and `c_bind_height_limbs`, which binds the block AIR's 16-bit `PI_HEIGHT` limbs (`canonicity.rs:1106-1120`, `gadgets.rs:425-437`).
- So within the AIR, the limb value and the field value of the height are the authenticated integer h < 2^24.

**Per schedule.**
- **Emission.**
  - Native: `era = h / 210000`, `EMISSION_INITIAL >> era`, 0 for era >= 64 (`ledger.hpp:36-39`). `50,000,000 >> 26 = 0`, so emission is 0 from era 26.
  - AIR: a one-hot over eras 0..26 with `EMISSION_INITIAL >> k` (era 26 contributes 0), plus the terminal flag contributing 0 (`block_tx24.rs:3922-3933`).
  - The era is constrained by `height = 210000·k + rem` with `rem + remd = 209999` (18-bit each), or by the terminal branch `h >= 27·210000` limb-wise with exact borrows (`:4380-4396`).
  - 27·210000 = 5,670,000 < 2^24, so every era including the terminal is inside the circuit range. They agree.
- **Security-fee era.** Native `k >= 11 → 20`, else the table (`ledger.hpp:153-160`). The AIR's eras 11..26 use `SEC_FEE_BPS_MAX`, and the terminal uses 20 (`:4365-4376`). The tables are equal. They agree.
- **Fork schedule.** The AIR constrains `FD_HB` to a 29-bit recomposition equal to the height on every row (`:4150-4153`), and the bridge block does the same (`bridge_block24.rs:2102-2106`). 2^29 > 2^24. See C for semantics.
- **Release ramp.** `h - 7` is 29-bit nonnegative on release rows. Native rejects `h <= 6`. They agree.
- **Expiry.** The 32-bit `EXPB` borrow is limb-wise against canonical `PI_HEIGHT` limbs. Native: `1 <= expiry <= A_MAX`, `h <= expiry`. They agree (consistent with the prior run's argument).
- **Coinbase salt.** Native `(uint32)height % p` (`poseidon2_w24.hpp:153-158`). In-circuit, `height_f` is the field recomposition of the canonical limbs. Equal for h < 2^24.
- **History bound.** The circuit caps at 2^24 - 2 and the node does not. This is already filed, and I am not re-filing it.

**Result.** The argument closes below `HIST_MAX_HEIGHT`. The only gap is the filed one, and it is not reachable for about 319 years.

### C: Fork-activation agreement

**Claim.** Once any (network, fork) entry with a non-zero `fork_id` or a future activation height is added, node and circuit select the same fork at every height and bind it to the same consumers.

1. **Tables.** C++ `FORK_SCHEDULE_{MAINNET,TESTNET,REGTEST} = {{0,0}}` (`signing_domain.hpp:24-26`) and Rust `fork_schedule()` = `&[(0,0)]` per network (`signing_domain.rs`). Equality is checked entry by entry by the CI regex test `test_cpp_and_rust_fork_schedules_match_entry_by_entry` (`ci/prover_checks/test_source_guards.py:239-262`, run by `negative_controls.sh:79`). Both sides check well-formedness at compile or test time: start at 0, strictly ascending, below 2^29, distinct ids.
2. **Lookup semantics.** C++ `fork_id_at_in` and Rust `fork_id_at_in` both pick the last entry with activation <= h. The AIR selects one `(net, h_i, f_i, next)` row of `production_pairs()` (built from the Rust schedule) and constrains `hb - h_i = e`, `next - 1 - hb = g`, with e and g 29-bit. With every magnitude below 2^30 < p, this forces `h_i <= h <= next-1`, so it is the same entry. `FD_D = Σ sel·f_i` and `PI_NETWORK = Σ sel·n_i` (`block_tx24.rs:4120-4177`). The bridge block repeats the same fragment (`bridge_block24.rs:2075-2115`).
3. **Consumers.** The only fork-keyed rule is the signing domain. I grepped `node/src` and `node/consensus` for fork, activation and expiry keys; nothing else is keyed on `fork_id` or an activation height.
   - Node: tx digest via `domain_limbs(network_id, height)` in C++, and the release batch domain via Rust `Network::domain_limbs(height)` through the release-screen ABI.
   - Circuit: digest Word0 limbs (block AIR), batch seed (bridge block, bound to block network and height by `c_bind_bridge_domain`, gated on a non-zero bridge digest), and the fold's self-cert screen at `h` (`fold_core.rs:787-795`).
   - The trace domain thread-local is set from the same Rust schedule at the entering height (`fold_core.rs:685`). The AIR pins it, so a wrong value is unprovable, not unsound.
4. **What activation would require.** A new fork changes the signing preimage and `FD_PAIRS` (a column count), and therefore every VK. It is a consensus-breaking release by design (`signing_domain.rs` module doc). The node and circuit then agree if the two literal tables are edited in lockstep, which the CI regex test enforces.

**Residual (not filed).**
- The CI guard is a regex over source text, not a compile-time link between the tables.
- Activation semantics are exercised only on `TEST_SCHEDULE_WITH_ACTIVATION` (C++ `check_signing_domain.cpp`, Rust unit tests, the `test-fixtures` `FORGE_FORK_PAIRS` seam).
- C++ `fork_schedule_of` maps unknown ids to regtest, while Rust rejects them. This is unreachable because every caller passes `SigningNetworkId`.
- To confirm: a block-AIR mock-prover run under `forge_fork_pairs_for_test` with a non-zero fork at h = 999/1000/1001, and the C++ `domain_limbs` digest for the same transaction, compared byte for byte.

### D: State-capacity premise

**Claim.** No node-valid block is unprovable for lack of an empty leaf. That is:
- (D1) the slot domain and placement predicates are identical, and
- (D2) the occupancy premise holds over the node's height range.

**D1 (agreement).**
- `LEDGER_CAPACITY = 2^30` and `TREE_DEPTH = 30` natively (`indexed_tree.hpp:17-19`, `consensus_constants.h:26`). The circuit and bundle use `STATE_DEPTH = 30` (`DecodeWitnessBundle` requires state depth 30).
- Wire slots are rejected at `>= LEDGER_CAPACITY` for inputs, outputs, matured slots and releases (`transaction.cpp:296,312,648,706`), and in the Rust decoders.
- Native P2 and P3 checks: `spend_at`/`create_at` (`indexed_ledger.hpp:505-548`) check range, same-block consumed, created, and parent-empty.
- P4 lets the producer choose any eligible slot. The circuit has no allocator constraint for S; the next-index allocation rule exists only for the registry and nullifier IMTs.
- So for any node-valid block, each insert slot named in the body is empty in `S_prev` and `S_run`. The bundle opens it as `EMPTY` and the AIR's NonMem step succeeds.
- If the tree were full, the node would reject every block that needs an insert (P3, "an insertion with no eligible slot is invalid"). Matured inserts are mandatory, so the chain would halt identically on both sides. That is a liveness outcome, not a disagreement.
- The native allocator bookkeeping (`alloc.place_at` `SPECIE_ENSURE`s) runs after the P3 reject checks. It only tracks producer-policy state.

**D2 (premise).**
- The spec bound (`SECURITY-PROPERTIES.md` INV-STATE-CAPACITY; spec-statements line 833) is ⌊U/FLOOR⌋ + MAXCB·HIST_MAX_HEIGHT = 1,033,551,927 < 2^30, a margin of 40,189,897.
- Its derivation assumes every non-coinbase lineage holds at least FLOOR. That is not an invariant. One-output transactions are floor-exempt (`ledger.hpp:364-367`; spec rule:validtx(3)) and can carry a FLOOR-qualified lineage below FLOOR without ending it.
- A correct potential argument:
  - N_nonCB · FLOOR <= Σx + Φ, where Φ is the total sub-FLOOR deficit.
  - Base-fee burns and registration burns raise Φ exactly as much as they lower Σx, so they are neutral.
  - Security fees raise Φ but return to Σx through the coinbase, so they are the only net source.
  - This gives N <= (U + S_sec)/FLOOR + MAXCB·H.
- Bounding S_sec:
  - At most 512 one-output transactions per block, over 2^24 blocks.
  - Each adds at most 20 bps × about FLOOR, roughly 42 units.
  - High-fee transactions add at most 0.002·U in total.
  - So S_sec/FLOOR <= about 1.9·10^7, which is below the 4.0·10^7 margin.
- Conclusion: the premise holds, but with roughly half the stated margin in the worst case, and the documented proof is incomplete.
- The registry and nullifier IMTs grow by at most 32 entries per block, so at most 5.4·10^8 < 2^30 − 1 by `HIST_MAX_HEIGHT`.
- No disagreement arises from any of this, so it is not filed (see Out-of-scope).

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-scope observations (not filed)
- **INV-STATE-CAPACITY derivation gap (liveness only).**
  - The stated budget treats every non-coinbase live coin as FLOOR-backed. Floor-exempt one-output transactions break that assumption.
  - The true bound adds about S_sec/FLOOR <= 1.9·10^7 lineages. That is still under the margin, but the spec's "Hence" does not follow as written, and the artifact generator's margin check uses the incomplete formula.
  - A full tree halts node and circuit alike, so this is outside this audit (`node-liveness`).
- **Producer-path pre-screen (A6) not compared in depth.**
  - `try_build_block_with_batch_witnesses` (`prove.rs:1014-1128`) and `build_block_from_body` (`:812-877`) were not compared line by line against the node.
  - A stricter producer screen affects only blocks this node assembles.
- Network-expiry machinery (`IsNetworkExpired`) exists but is disabled (interval 0) on every network. If it were enabled, it would be a native-only height rule.
- Known, recorded once and not re-litigated: the pending rebake of the fold VKs, `verifier-profile.json` and fixtures.

## Items to add to enumeration lists (proposals)
- **To `security-properties.md`**:
  - Under "State-capacity premise": `Occupancy bound accounts for floor-exempt lineages — the live-coin bound used for INV-STATE-CAPACITY covers lineages drained below FLOOR by one-output transactions (security-fee recycling), not only FLOOR-backed coins.`
  - Under "Fork-activation agreement": `Fork tables are linked, not only text-compared — the C++ and Rust fork schedules are generated from, or compile-checked against, one source.`
- **To `failure-modes.md`**:
  - `Capacity or occupancy argument assumes a per-coin minimum value that a floor-exempt path (one-output transaction, coinbase, change) can violate.`
  - `Consistency guard between parallel literal tables implemented as a source-text regex test that a reformatting or a new network silently bypasses.`
- **To `code-locations.md`**:
  - `prover/fold/specie-fold/src/abi.rs: specie_fold_prove_bundle()` — the production fold entry the node reaches through OP_PROVE_BUNDLE.
  - `node/consensus/indexed_ledger.hpp: placed_detail::spend_at()/create_at()` — native P1-P3 rejects ahead of allocator ENSUREs.
  - `ci/prover_checks/test_source_guards.py: test_cpp_and_rust_fork_schedules_match_entry_by_entry` — the only C++/Rust fork-table drift guard.
  - `node/consensus/ledger.hpp: validate_inner() floor_exempt_single_output`.
- **To `spec-statements.md`**:
  - spec tex rule:validtx(3): "If there are at least two outputs, or if txVersion=2, each amount is at least FLOOR" (the one-output floor exemption the capacity argument depends on).
  - `SECURITY-PROPERTIES.md` INV-STATE-CAPACITY lineage sentence ("a one-output transaction cannot increase the live coin count").

## Missing from targets
- None.

## Ambiguities / uncertainties
- D as worded mixes an agreement property (D1) with a liveness premise (D2). I scored D1 as the in-scope content. If the operator wants D2 treated as in scope, the derivation gap above should go to a design-auditor pass. My numeric bound is a hand estimate. It should be re-derived by the artifact generator with an exact S_sec term.
- A's soundness half relies on prior ticked siblings for the detailed in-circuit counterparts: release amount and VK binding, sequential bridge chaining, coinbase count, signing domain. I re-read the key constraint sites (`bridge_block24.rs:1348,1444-1472,2060-2072`; `block_tx24.rs:3701-3711,4042-4051,4120-4177`) but did not re-prove each sibling.
