# Sub-property Audit Run: coinbase and emission children

**Batch**: `security-properties.md` lines 81-84, the four children of "Coinbase and emission agreement". Each child is argued positively on its own terms. No argument is made by composition from the parent, and the parent-level run log was read only as research material.

**Items audited**:
- A (Emission schedule agreement — `emis(h)` (initial emission, halving interval, zero era) is identical on both sides at the authenticated height): the argument closes. Native `specie_core::emission` (`node/consensus/ledger.hpp:36-39`) and the producer `tx::Emission` (`node/src/tx/transaction.cpp:511-515`) are pinned to the same constants by static_assert. The AIR's `ERA2` one-hot / terminal decomposition (`block_tx24.rs:4361-4395`) and `em = Σ e_k·(5e7>>k)` (`block_tx24.rs:3922-3933`, gated `economics && derive_emission`, both true at `prove.rs:1134` and `fold_core.rs:831`) agree for every height below p. The fold's canonical height binding plus the history gate restrict heights to `h < 2^24`. No new issue; the existing mod-p fragility is already filed.
- B (Coinbase total equation agreement — the coinbase output sum equals emission plus security fees plus release fees on both sides, including totals above A_max up to MAXCB·A_max and the circuit's signed-carry limb arithmetic): the argument closes. Native `validate_block` (`ledger.hpp:608-614`), with `TotalReleaseFees` (`block_prescreen.hpp:53-60`), is checked against the AIR equation (`block_tx24.rs:3902-3917`). The carry `kc ∈ [-2048, 2047]` makes the field equation integer-exact for every adversarial trace (class ≤ 4095 segments). Every node-admitted total (n_tx ≤ 512, n_rel ≤ 32, total ≤ 2·A_MAX) needs `kc ∈ [-546, 1]`. The `> MAXCB·A_MAX` branch is mirrored by the 32-bit amount range checks. No issue.
- C (Coinbase count and salt agreement — `1 <= n_cb <= MAXCB` and the prescribed salt derivation from height and output index are enforced identically): the argument closes. Native count checks are at `DeserializeBlockBody` (`transaction.cpp:627-628`), `validate_block:516`, and `DeriveV9Transition:3280`. In-circuit, the preprocessed `SCB` is on segment 0 only, with `scb·(1-sins)=0`. `scb2` is allowed only on segment 1 and equals `has2` there. The salt is derived on both sides: native `tx::CoinbaseSalt` / `coinbase_salt_12`; in-circuit `SALTPERM`/`SALTPERM1` on `[h_lo+2^16·h_hi, 0^11] ‖ [j, 0^11]`, welded to the commitment's right half (`block_tx24.rs:3726-3749`). No issue.
- D (Coinbase public-input and presence-bit agreement — the coinbase commitments and presence bits exposed by the block AIR describe exactly the actual coinbase list the node applies): the argument closes for the production class set. `ccb = oo@seg0.sc1` and `ccb1 = oo@seg1.sc1` when `scb2`, otherwise 0 (`block_tx24.rs:3752-3760`). The fold ring leaf is `h2(ccb, has2·ccb1)` and is welded to header `ringRoot` (`canonicity.rs:877-887, 913`). The node recomputes `ringRoot` from the body's coinbase via `DeriveV9Transition` → `ComputeRingTransition`. One gap: `has2` booleanity is implicit. Filed as Info `block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row`.

**Items deferred**:
- None.

**Items skipped with reason**:
- None.

**Sub-leaves identified**:
- Inside A: `Era decomposition uniqueness at the authenticated height`. For `h < p` with canonical 16-bit limbs, exactly one of {non-terminal era k ≤ 26 with `rem ≤ 209999`, terminal `h ≥ 27·210000`} is satisfiable, and it matches `floor(h/210000)`. The argument closes, given the fold's `c_bind_height_limbs` and the history gate.
- Inside A: `Zero-era agreement`. Native `5e7 >> k` is 0 for k ≥ 26 (5e7 < 2^26). In-circuit `em_26 = 0` and terminal = 0. Native returns 0 for era ≥ 64. Equal for every era. The argument closes.
- Inside B: `Term-wise agreement`. Emission is item A. Σsec uses the per-tx SEC at each tx's `stxe` row, with SEC = floor(bps·Σin/1e4) (Fee-agreement sibling, relied on). Σrel uses RELF = floor(2·bps·gross/1e4) at each `srel` segment, which equals native `max(F_FEE, ·)` on every release either side admits (net ≥ FLOOR ⇒ gross ≥ 21000 ⇒ ad valorem ≥ 16 > 2; compile-time guard at `block_tx24.rs:293-309`). Release fees are post-ramp only on both sides. The argument closes.
- Inside B: `Limb equation integer exactness (soundness)`. The argument closes (see the argument summary).
- Inside B: `Carry-range completeness`. The argument closes with a margin of about 4x.
- Inside B: `Upper bound MAXCB·A_max agreement`. The argument closes.
- Inside C: `Salt input layout and height reduction`. Native `(uint32)h % p` in lane 0 of the left word and `j` in lane 0 of the right word. In-circuit, `height_f` in lane 0 and `1` in lane 12 for index 1. Equal for `h < p`. The argument closes.
- Inside D: `Presence-bit booleanity`. It holds only because every class has a segment 1. Filed (Info).
- Inside D: `Absent second commitment is zero`. `(1-has2)·ccb1 = 0`. The argument closes.
- Inside D: `has2 consistency with the occupancy term`. `(1+has2)·56` in `B(h)` (`block_tx24.rs:3660`) matches native `56·n_cb`. The argument closes given booleanity.

**Context loaded**:
- `security-properties.md` header and the coinbase/ring subtree. `failure-modes.md` lines 1-45 (enforcement-channel, height derivation), 78-92 (body interpretation) and 164-170 (coinbase section). `spec-statements.md` `#rule-coinbase-value`, `#rule-coinbase-emission-bounds`, `#rule-cbsalt`, `#blockproof-air-pi-layout`, `#blockproof-presence-bits`, `#blockproof-eq3-fee-split`, `#blockproof-eq4-5-ring-slot-salt`, `#bodygrammar-coinbase-total`, `#def-release-fee`, `#rule-secfee`. `code-locations.md` entries for `ledger.hpp`, `block_prescreen.hpp`, `transaction.cpp`, `ledger_block_view.cpp`, `node_context.cpp`, `fee_assembly.hpp`, `tx_wire.rs`.
- Native code read: `node/consensus/ledger.hpp` (emission, sec/release fee, `validate_block`); `node/consensus/poseidon2_w24.hpp` (`hash_two_n12`, `commitment_12`, `coinbase_salt_12`); `node/src/ledger/ledger_abi.cpp` (`ValidateAssembled`, `specie_ledger_check_block_view`, `specie_emission`); `node/src/tx/transaction.cpp` (`CoinbaseSalt`, `Emission`, `DeserializeBlockBody` coinbase section); `node/src/chainstate/block_commit.cpp` (`Connect` 66-150); `block_prescreen.hpp`; `ledger_block_view.cpp`; `node_context.cpp` (`ComputeRingTransition`, `DeriveV9Transition` and its callers).
- Circuit code read: `prover/validity/src/air/block_tx24.rs`: preprocessed trace 3237-3270; eval preamble 3294-3420; commitment inputs 3477-3510; buckets 3540-3565; amount/floor/salt/PIs 3692-3770; coinbase equation and emission 3902-3933; era, sec fee and release fee 4336-4495; trace-builder era/kc fill 2216-2230 and 2417-2424; PI builder 3009-3020; release-fee const assert 293-309. Also `state_machine.rs` (emission, constants), `hash.rs:coinbase_salt_12`, `poseidon2_w24.rs:hash_two_n12`, `tx_wire.rs:deserialize_producer_body_batch_v2`, `fold/specie-fold/src/canonicity.rs` 676-920, `prove.rs` 270-305 and 1125-1150, `fold_core.rs` 240-262 and 825-835, `sample_cache.rs:fresh`, `pipeline.rs` 1488-1510.

## Argument summary

### A: Emission schedule agreement

**Claim (strongest reading).** For every block at authenticated height h that either side can consider:
- native `emission(h) = h/210000 ≥ 64 ? 0 : 5e7 >> (h/210000)` equals the value the block AIR forces into PI [24,26);
- that PI value is the one used in the coinbase equation;
- production does not let the prover choose it.

Adversary: any prover choosing trace and PIs.

1. **Native.** All paths use one formula.
   - `specie_core::emission` (`ledger.hpp:36-39`) is used by `validate_block:612`, which is the only coinbase gate at connect (`block_commit.cpp:126` → `ledger_abi.cpp:94`). `BlockCommit::Connect` is the single connect path (`coin_state_commit_sink_graft.cpp:325`).
   - The producer uses `tx::Emission` (`transaction.cpp:511-515`), which is static_asserted to the same constants (`transaction.cpp:505-508`) with identical logic.
   - The prover's honest witness uses `state_machine::emission` (`state_machine.rs:42-45`), which is the same formula.
2. **Circuit: emission is derived, not chosen.** With `economics && derive_emission` (both hard-coded `true` in both production `BlockAir` constructions, `prove.rs:1134` and `fold_core.rs:831`), `sfin·(em_lo − Σ_k e_k·lo(5e7>>k)) = 0` and the same for hi (`block_tx24.rs:3922-3933`). `em_lo`/`em_hi` are PIs 24/25, read at `block_tx24.rs:3315-3316` and used in the coinbase equation at 3915-3916.
3. **Circuit: the era is forced by the height.**
   - `ERA2[0..27]` and `term` are boolean with sum 1 on every row (`4365-4377`).
   - Non-terminal: `rem + remd = 209999` with both 18-bit, so `rem ∈ [0, 209999]`, and `height = 210000·k + rem` over F (`4381-4384`).
   - Terminal: limb-wise `h − 5,670,000 ≥ 0` via 16-bit `dlo`/`dhi` and borrows `tb1`, `tb2 = 0` (`4385-4395`).
   - For `h < p` with canonical 16-bit limbs, the non-terminal equation is an integer equation (`era_h + rem ≤ 5,669,999 < p`). So the two branches are mutually exclusive and the satisfying branch has `k = floor(h/210000)`.
4. **The canonical-limb premise holds in production.** The classed fold binds `PI_HEIGHT` limbs to the canonical bits of the aggregate height (`c_bind_height_limbs`), and the history gate gives `h < 2^24`. This is recorded in the existing issue `block-air-sec-fee-era-reduces-height-mod-p-relies-on-fold-canonical-limbs.md`, which already names emission as sharing the alias. I do not re-file it.
5. **Values agree for every era.**
   - k ≤ 25: both sides give `5e7 >> k`, encoded as `(lo, hi)` of a value below 2^26.
   - k = 26: 5e7 < 2^26, so 0 on both sides.
   - k ≥ 27: terminal, so 0 in-circuit; natively `5e7 >> k = 0` for 27 ≤ k < 64 and 0 for k ≥ 64.
   - Halving boundary `h = 210000k`: rem = 0, era k on both sides. `h = 210000k − 1`: era k−1 on both sides.
6. **Honest completeness.** The trace builder fills `ERA2`, `ERA2REM`, `ERA2REMD`, `ERATS` and `ERATB` on every row from `block_height` (`block_tx24.rs:2216-2230, 2324, 2382`). Production passes `h`.

**Gaps.** None new. Heights above `HIST_MAX_HEIGHT` are node-only; this is already filed (`node-has-no-native-cap-at-hist-max-height-aggregate-does.md`).

**Settle by.** Run a `check_trace` sweep over h ∈ {209999, 210000, 5,459,999, 5,460,000 (era 26), 5,669,999, 5,670,000, 2^24−2} comparing PI emission to `specie_core::emission`. Also inject a fault by flipping `ERA2` to a neighbouring era and expect a failure at 4384.

### B: Coinbase total equation agreement

**Claim.** The node accepts the coinbase amounts iff `Σcb = emis(h) + Σ_tx sec_fee + Σ_rel release_fee` exactly and `required ≤ 2·A_MAX`. The circuit accepts exactly the same amount vectors (soundness), and every node-accepted vector has a satisfying carry (completeness).

1. **Native.** `cbsum` and `required` are computed in `__int128` and rejected unless `required ≤ MAXCB·A_MAX` and `cbsum == required` (`ledger.hpp:608-614`).
   - Each amount is ≤ A_MAX (`ledger.hpp:497-503`, parse `transaction.cpp:632`).
   - `sec_fees` sums `sec_fee_of` over every tx version (`ledger.hpp:601`).
   - `total_release_fees = Σ release_fee(h, gross)` for `h > AGG_LAG`, else 0 (`block_prescreen.hpp:53-60`). `PrescreenBody` rejects releases at `h ≤ AGG_LAG` beforehand. There are at most 32 releases with fee ≤ 4e6, so the uint64 sum cannot overflow.
2. **Circuit.** `ACB` accumulates the 16-bit amount limbs of the `scb`/`scb2` segments only: initialised at `sgen` and accumulated at each next-row `sc0` (`block_tx24.rs:3551-3562`). There are at most 2 such segments (item C). The amount limbs are 16-bit range-checked at every non-register `sc0` (`g_amt`, 3693-3697). At `sfin` (the last row of the last real segment, which is a `smlast` row):
   - `ACB_lo − em_lo − (ASEC_lo + stxe·SEC_LO) − (AREL_lo + RELF_LO) = kc·2^16`
   - `ACB_hi − em_hi − (ASEC_hi + stxe·SEC_HI) − (AREL_hi + RELF_HI) = −kc`
   - with `kc = Σ_{b<12} bit_b·2^b − 2048` (`3902-3917`).
   - `ASEC` adds `stxe·SEC` at every `smlast` transition and `AREL` adds `RELF` there (4419-4426, 4471-4476). The `sfin` row adds the last segment's own term. So the sums cover every tx end and every release segment exactly once.
3. **Integer exactness (soundness).**
   - Adversarial traces have at most 4095 segments. So `|X_lo| ≤ (1 + 2·4095)·65535 < 5.4e8`, `|kc·2^16| ≤ 1.35e8`, and the difference is below p ≈ 2.13e9. The lo equation therefore holds over the integers.
   - The hi equation likewise (`|X_hi| < 2^29`, `|kc| ≤ 2048`).
   - Adding them: `X_lo + 2^16·X_hi = 0`, i.e. `ACB = em + Σsec + Σrel` over the integers.
4. **Range agreement.**
   - In-circuit `ACB ≤ 2·(2^32−1) = MAXCB·A_MAX`, so a required total above that is unsatisfiable. The node rejects it too.
   - With n_cb = 1, both sides need `required ≤ A_MAX` implicitly.
   - Totals in `(A_MAX, 2·A_MAX]` need n_cb = 2 on both sides. Example: `A_MAX + 1` = (A_MAX, 1) gives `ACB_lo = 0x10000` and `ACB_hi = 0xFFFF`, which the bucket sums represent without wrap.
5. **Carry completeness.**
   - For an honest trace `X_lo = −2^16·X_hi`. Then `kc = X_lo/2^16 ∈ [−(1 + n_tx + n_rel), 1]`, since `ACB_lo ≤ 131070` and each subtracted lo limb is ≤ 65535.
   - The node bounds `n_tx ≤ 512` (one input per tx, sig class ≤ 512 via `BlockCapacityClass ≠ 0` in `DeriveV9Transition`) and `n_rel ≤ MAX_BRIDGE_PROOFS = 32` (`transaction.cpp:698`).
   - So `kc ≥ −545`, well inside [−2048, 2047]. The builder computes `kc = k_lo >> 16` and `CBK2 = kc + 2048` (`2417-2424`). The clamp is never active on admitted blocks.
   - The 5-bit `KC` column is filled with a clamp but appears in no constraint (dead), so it creates no completeness gap.
6. **Term equality.**
   - Emission: item A.
   - SEC: relied on from the Fee-agreement sibling (`txauth-expiry-fee-conservation.md`). I spot-checked the limb identity and the cc range (`4401-4411`): cc ∈ [−10000, 640] needed, [−16384, 16383] allowed.
   - RELF: floor(2·bps·gross/1e4) with `r_rem ∈ [0, 9999]` and `r_cc` in range ([−10000, 40] needed). On non-release `sc0` rows everything is forced to 0. Native `max(F_FEE, ·)` equals it on the common domain (see sub-leaf), and the release gross is ≤ 1e9 on both sides.
   - Same era: the same `bps` expression drives SEC and RELF on every row (item A).
7. **No native path skips the equation.** The single connect path is `BlockCommit::Connect` → `specie_ledger_check_block_view` → `validate_block`. Admission and template paths derive roots through `DeriveV9Transition` and then connect through the same commit. The fold has no native coinbase pre-check that could be stricter (grep of `specie-fold/src` beyond `prove.rs:274-277` finds none). The prover parser additionally requires the body `emission` field to equal Σ amounts (`tx_wire.rs:847`), and the producer writes exactly that (`SerializeProducerBody`).

**Gaps.** None.

**Settle by.**
- Full-block differential with n_cb = 2 and totals {A_MAX, A_MAX+1, 2·A_MAX}.
- A 512-tx block with SEC_LO near 65535 plus 32 releases (expect kc ≈ −545 to prove).
- A fault-injection run with CBK2 forced to 0 (kc = −2048), which must fail.

### C: Coinbase count and salt agreement

**Claim.** The node and the circuit accept the same n_cb ∈ [1, 2]. The salt of output j at height h is `h2([(h mod 2^32) mod p, 0^11], [j, 0^11])` on both sides, and neither side lets the producer choose it.

1. **Count, native.** Parse `1 ≤ cbn ≤ MAXCB` (`transaction.cpp:627-628`), `validate_block:516-517`, `DeriveV9Transition:3280`, and `ComputeRingTransition` (> MAXCB fails).
2. **Count, circuit.**
   - `SCB` is preprocessed and set only on segment 0 for every production class (production maps later `CoinbaseInsert` to `OutputInsert` at `prove.rs:1131-1132` and `fold_core.rs:828-829`; class schedules start with `CoinbaseInsert`, `pipeline.rs:1505`). The preprocessed commitment is pinned (`canonicity.rs:837-846`).
   - `scb·(1−sins) = 0` makes segment 0 an active insert, so n_cb ≥ 1.
   - `scb2` is boolean, constant per segment, implies `sins`, is allowed only where `is_seg1`, and excludes the other ops. So n_cb ≤ 2, and a second coinbase can only be segment 1.
   - The honest builder sets `scb2` exactly for an active `CoinbaseInsert` at si ≥ 1 (`block_tx24.rs:2285`). With n_cb = 2 that is segment 1, because `build_block_from_body` pushes all coinbase segments first (`prove.rs:286-294`).
3. **Salt, native.** The body carries no salt.
   - `BuildLedgerBlockView` derives `tx::CoinbaseSalt(height, j)` (`ledger_block_view.cpp:31-32`), and `validate_block` re-derives `coinbase_salt_12(height, idx)` and compares (`ledger.hpp:521-527`). Both are `(uint32)h % p` in lane 0 and `j % p` in lane 0 of the right word.
   - The ring uses the same `tx::CoinbaseCommitment(height, j, …)` (`node_context.cpp:3283-3287, 3219-3225`).
   - So the `CoinbaseBadSalt` reject is unreachable natively (tautological), and the salt is always the prescribed one.
4. **Salt, circuit.**
   - `salt_in = [height_f, 0^11 | 0^12]` and `salt_in1 = [height_f, 0^11 | 1, 0^11]`, with `height_f = PI_lo + 2^16·PI_hi` (`block_tx24.rs:3726-3746`).
   - The right half of the `sc1` commitment input must equal it for `scb·sc1` and `scb2c1` (`economics`, which is true).
   - The left half of the `sc1` input equals `ONODE`, which is the `sc0` output `h2([lo, hi, 0^10], owner)` (`3482-3488, 3502`). So `C = h2(h2(amount_word, owner), salt)`, which equals native `commitment_12`.
   - `height_f = h` for `h < 2^24 < p` (canonical limbs, item A step 4). Natively `(uint32)h % p = h` in the same range.

**Gaps.** None. The salt check depends on `economics`. It is hard-coded true in production and would otherwise be a mode-flag gap (failure mode line 12). Noted, not filed.

**Settle by.** Run the `coinbase_salt_12` KAT across C++ and Rust at h ∈ {0, 1, 2^24−2}. Also inject a fault by overwriting the seg-1 salt with the index-0 salt, which must fail at 3748.

### D: Coinbase public-input and presence-bit agreement

**Claim.** PI [26,38) is the commitment of the node's coinbase output 0. PI [132,144) is that of output 1 when n_cb = 2, and zero otherwise. PI 144 (`has2`) is a boolean equal to [n_cb = 2]. The aggregate consumes exactly these to form the ring leaf the node computes.

1. **Exposure.**
   - `scb·sc1·(oo − ccb) = 0` (`3752-3754`). Segment 0's `sc1` row always exists, so `ccb` is the first coinbase's commitment.
   - `scb2c1·(oo − ccb1) = 0` and `(1 − has2)·ccb1 = 0` (`3755-3760`).
   - `is_seg1·sc0·(has2 − scb2) = 0` (3345), so `has2 = scb2 ∈ {0,1}` whenever segment 1 exists.
2. **Consumption.** The classed fold selects `ccb`, `ccb1` and `has2` from the chosen class proof (`canonicity.rs:762-784`), forms `leaf_new = h2(ccb, has2·ccb1)` (877-887), places it at slot `h mod 2^d` (ring sibling property), and welds `Q'` to header `ringRoot` (913). Only this lane consumes the coinbase PIs; grep finds no other consumer of `PI_CCB1`/`PI_HAS2` in `specie-fold/src`.
3. **Native check.** `DeriveV9Transition` builds `this_cb` from the body with derived salts, and `ComputeRingTransition` computes the ring root with `leaf = h2(c0, c1 or 0)`. Connect/admission compares it with header `ringRoot` (prior run, `DeriveCheckedEffects` / `VerifyBlockRootsForAdmission`). Under Poseidon2 collision resistance, `(ccb, has2·ccb1)` equals the node's `(c0, c1 or 0)`, and a real `c1 ≠ 0`. So `has2 = [n_cb = 2]`, and the commitments, and hence the amounts and owners, are the node's.
4. **Nonzero-present rule.** The node rejects commitment `== 0` (`ledger.hpp:528-533`). The circuit has no explicit check, but a zero Poseidon2 output is a preimage problem, out of scope.
5. **Other uses of has2.** `B(h)` framing `(1 + has2)·56` (3660) equals native `56·n_cb` when `has2` is boolean.

**Gap (filed Info).**
- Step 1's booleanity of `has2` depends on segment 1 existing. The block AIR has no `has2·(has2−1)` constraint, unlike its sibling `has2mat` (3442), and the fold uses `has2` as a raw multiplier.
- With no segment 1, `has2 = 1` and a free `ccb1` satisfy the AIR, which would plant a fake second ring coin.
- All production classes have ≥ 1023 segments and pinned preprocessed commitments, so this is not live.
- Issue: `block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row`.

**Settle by.** A `check_trace` on `segs = 1` with `has2 = 1` and an arbitrary `ccb1` (expected to pass, which demonstrates the fragility). A `segs ≥ 2` control with `has2 = 1` and no second coinbase (expected to fail at 3345).

**Issues filed**:
- `block-air-coinbase-presence-bit-has2-booleanity-only-via-segment1-row` (Info).

**Unanchored findings**:
- None.

**Out-of-scope observations**:
- The 5-bit `KC` column (`block_tx24.rs:36`, filled at 2423) is written by the trace builder but appears in no constraint. It is a dead witness column left over from an earlier carry design and has no agreement impact.
- Native `validate_block`'s `CoinbaseBadSalt` check compares two derivations of the same salt (`BuildLedgerBlockView` passes `tx::CoinbaseSalt`), so it can never fire. Harmless.
- The node's relayed body codec has no `emission` wire field (`DeserializeBlockBody` starts at `n_cb`), while `def:bodygrammar` places a `u64 emission` before the coinbase. The producer body carries it as Σ amounts, and the prover checks equality with Σ amounts, not with `emis(h)+fees`. This belongs to body-interpretation agreement (failure mode line 87), not to this batch. Both sides still enforce the prescribed total via `validate_block` / the AIR equation.
- Known, recorded once: the checked-in fold VKs, `verifier-profile.json` and derived fixtures predate the recursion-profile raise (23/59/62). A rebake is pending.

**Items to add to enumeration lists** (proposals only; not applied):
- **To `security-properties.md`** (children of the coinbase PI child): `Presence-bit booleanity is enforced inside the block AIR for both coinbase (has2) and matured (has2mat) bits, independent of class shape.`
- **To `failure-modes.md`** (under coinbase): `A presence bit consumed by the fold as a field multiplier is boolean only through a constraint that fires on a structural row (segment 1) that some class may lack; with the row absent the bit and its masked commitment float.`
- **To `failure-modes.md`**: `A witness column filled by the trace builder (e.g. a legacy carry column) is believed to be range-constrained but appears in no constraint.` (This is a variant of §9; harmless here.)
- **To `code-locations.md`**: under `prover/validity/src/air/block_tx24.rs`, add sub-items for the coinbase equation with signed carry `CBK2` (3902-3917), emission from `ERA2` (3922-3933), the coinbase salt sites `SALTPERM`/`SALTPERM1` (3726-3749), the coinbase PI exposure and `has2` (3340-3346, 3752-3760), and the trace-builder carry fill (2417-2424). Under `node/src/chainstate/ledger_block_view.cpp`, the coinbase salt derivation (31-32).
- **To `spec-statements.md`**: none missing; the cited statements were all present.

**Missing from targets**:
- None.

**Ambiguities / uncertainties**:
- B relies on the Fee-agreement sibling for per-tx SEC equality and on the ring-slot sibling for slot placement in D. Both were audited by other runs and were not re-argued here beyond spot checks.
- "Heights near the field modulus" (dispatch prior) is settled only through the fold's canonical height binding plus the history gate (`h < 2^24`). The block AIR alone does not guarantee it. This is already filed and not re-filed.
- Hash-site equivalence (`emit_perm` output = `hash_two_n12` = fold `c_perm24`) is assumed. If it failed, no block would prove, which tests would catch. It is listed by the parent run as an open differential check.
