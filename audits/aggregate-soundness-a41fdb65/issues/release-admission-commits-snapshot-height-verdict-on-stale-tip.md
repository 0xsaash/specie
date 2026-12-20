# Release admission keeps a proof verdict computed at the snapshot height after the tip has moved

**Severity**: Info
**Impact**: Today none. The release-verify worker admits a batch to the release pool using a proof verdict computed at the snapshot tip's next height, even when the tip changed during verification. The only proof input that depends on the height and is not re-checked natively is the signing domain (`fork_id` at that height). Every network's fork schedule has one entry, so that input cannot differ yet. After the first scheduled `fork_id` activation, a batch verified just before the boundary would be pooled, relayed and put into templates as verified under the wrong domain. Connect-time re-verification would still reject it.
**Validation Status**: Plausible
**Location**: `node/src/mempool/release_admission.cpp` `ReleaseAdmission::ProcessJob` (l.756-927, esp. 783-808 and 819-905); `ReleaseAdmission::RunPhaseB` (l.418-437); `node/src/mempool/release_mempool.cpp` `ReleaseMempool::RevalidateAgainstTip` (l.146-200); `prover/fold/specie-fold/src/screen.rs` `accept_batch_release_inner` (l.112, 161); `prover/validity/src/signing_domain.rs` `fork_schedule`/`domain_limbs` (l.33-52)
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-input-handling-and-node-acceptance/check-use-identity-across-copies/concurrent-access-consistency (grandchild Verify-to-commit re-check)
**Violates security property:** `security-properties.md#concurrent-access-consistency/verify-to-commit-re-check`
**In scope of audit?** Yes. The soundness of the verification that release batches go through is in scope. This finding may overlap the bridge-release audit, which this audit cannot read. If that audit already filed it, treat this one as a duplicate.

## Description

The release-verify worker runs in three phases:
- **Phase A** runs under the tip lock. It records `snap_tip_hash`, `snap_tip_height`, the registration words and the live anchor.
- **Phase B** runs off-lock. It verifies the batch proof at `snap_tip_height + 1` (`RunPhaseB(..., job.snap_tip_height + 1, ...)`, l.756-757).
- **Phase C** runs under the tip lock again and commits to the pool.

Phase C computes `stale_tip = (cur_tip_hash != job.snap_tip_hash)` (l.787). It uses that value only when `rc > 0`, so that a stale reject is not cached (l.791-799). When `rc == 0`, Phase C never looks at `stale_tip`. It re-checks these at the current tip:
- ramp height;
- registration;
- registration words (`cur_rw == job.reg_words`);
- anchor (with one re-verify);
- nullifiers;
- the native `CheckRelease(tmp, next_h)`, which covers amount range, amount limit and fee floor at `next_h = cur_tip_height + 1`;
- reserve balance.

It then inserts the batch with `admission_tip_hash = cur_tip_hash` (l.902).

The proof verdict takes two height-dependent inputs inside `accept_batch_release_inner`:
1. `check_release_amount(height, gross)` (screen.rs l.112). Phase C re-checks this natively at `next_h`.
2. `network.domain_limbs(height)` (screen.rs l.161). This is the signing domain `[network_id, fork_id_at(height)]` that the statement digest commits to. Phase C does **not** re-check it, and no native check covers it.

So the pool commits a verdict for the domain at `snap_tip_height + 1` against the tip at `cur_tip_height`. This is the pattern in the failure mode "Verify-to-commit re-check after asynchronous verification compares only some verification inputs (tip hash, anchor) and not others (next height, signing domain ...), or re-runs cheap checks at the live tip while keeping a proof verdict computed at the snapshot height". It also contradicts the grandchild's requirement that the worker re-check "that the tip and every verification input it was computed against are unchanged".

`ReleaseMempool::RevalidateAgainstTip`, run on every tip change from `UpdateForReorg`, has the same shape. It re-checks registration, words, anchor, balance, nullifiers and `CheckRelease` at the new height. It never re-runs the proof or compares the domain, so a pooled verdict also survives a tip change across a domain boundary.

The gap is closed by accident today. `Network::fork_schedule()` is `&[(0, 0)]` for mainnet, testnet and regtest (signing_domain.rs l.33-39), so `domain_limbs(h)` is the same for every `h`. The module comment says a new `fork_id` "is a consensus-breaking release" that adds a schedule entry. The first such release makes the gap live, unless this re-check is added at the same time.

## Attack Scenario and Steps

This is latent. It needs a future schedule with a second entry `(H_f, f1)`.
1. With the tip at `H_f - 2`, an attacker submits a batch whose proof binds the pre-fork domain `(n, f0)`. Phase A snapshots `snap_tip_height = H_f - 2`, and Phase B verifies at `H_f - 1`, which is pre-fork, so `rc = 0`.
2. During Phase B the tip advances to `H_f - 1`, so the next block is at `H_f` and post-fork.
3. Phase C sees `rc == 0`. All native re-checks pass at `next_h = H_f`, and the batch is admitted and relayed (`on_admitted`).
4. Honest peers re-verify and reject it. The local node's block template includes it, and connect-time `BridgeState::ApplyBlock` (bridge_state.cpp ~l.683) re-verifies at `H_f` and rejects the block. That costs the local miner a block.

**Attack Requirements and Assumptions:**
- A second fork-schedule entry has to exist. None does today.
- The attacker needs a valid batch proof for the old domain, plus control over submission timing relative to the boundary.
- Aggregate soundness is not broken. Connect re-verifies, and the fold verifies every included batch in-circuit at the authenticated height. The effect is a verified-status label in the pool and on relay that does not hold at the current height.

## Impact on Users

Under current parameters there is none. After a fork-id activation, the local node would relay and template-include release batches that are invalid at the current height. That causes peer-side rejections (with possible penalties against the relaying node, depending on the peer's rc classification) and failed self-mined blocks around the activation boundary. No false aggregate or false block is accepted.

## Technical Details / Code Analysis

`node/src/mempool/release_admission.cpp` l.756-808 (Phase B verdict at the snapshot height; staleness consulted only for rejects):
```cpp
  int32_t rc =
      RunPhaseB(*verifier, m_env.network_id, job.snap_tip_height + 1, job.batch, job.reg_words, job.live_anchor);
  ...
    const bool lock_ok = m_env.with_tip_lock && m_env.with_tip_lock([&](const uint256& cur_tip_hash,
                                                                        uint64_t cur_tip_height, ...) {
      const bool stale_tip = (cur_tip_hash != job.snap_tip_hash);
      res.tip_hash = cur_tip_hash;
      res.height = cur_tip_height + 1;

      if (rc > 0) {
        ...
        if (stale_tip) {      // only the reject path consults staleness
          ...
          return;
        }
        ...
      }
      // rc == 0 from here on: no stale_tip / height comparison
      const uint64_t next_h = cur_tip_height + 1;
      ...  // ramp, registration, reg words, anchor, nullifier, CheckRelease(tmp, next_h), balance
      entry.admission_tip_hash = cur_tip_hash;
      const auto ins = pool.InsertAtomic(std::move(entry), min_fee);
```

`prover/fold/specie-fold/src/screen.rs` l.150-165 (the domain is a proof input derived from `height`):
```rust
    match crate::vk::verify_batch_burn_wrap(
        c, canonical_common,
        &witness.param_words[..RELEASE_VK_COMMIT], &witness.param_words[..BURN_CONTRACT],
        reg_anchor, &chain_id, &items,
        network.domain_limbs(height),
        &witness.vk_bytes, &proof,
    ) {
```

`prover/validity/src/signing_domain.rs` l.33-39 (why this is safe today):
```rust
    pub const fn fork_schedule(self) -> &'static [(u64, u32)] {
        match self {
            Network::Mainnet => &[(0, 0)],
            Network::Testnet => &[(0, 0)],
            Network::Regtest => &[(0, 0)],
        }
    }
```

`node/src/mempool/release_mempool.cpp` l.146-200 `RevalidateAgainstTip` re-checks every native input at `next_height`, but neither re-runs the proof nor compares `fork_id_at(next_height)` with the domain the entry was verified under. The entry does not record that height.

## Reproduction

None. There is no toolchain in this container. Confirming test (C++ unit test with a mock `ReleaseVerifier` that records the `next_height` it was called with and returns 0):
1. Run Phase A at tip height `t`.
2. Block the mock in Phase B, advance the tip to `t+1` through the `with_tip_lock` environment, then release the mock.
3. Expect, today: the batch is admitted, the mock saw height `t+1`, and the pool entry's `admission_tip_hash` is the `t+1` tip. Correct behaviour after a fix: re-verify at `t+2`, or at least compare `fork_id_at(t+1)` with `fork_id_at(t+2)`.
A second test calls `RevalidateAgainstTip` across a height where a test-only schedule changes `fork_id`. The test-only schedule `fork_id_at_in` with a second entry already exists in signing_domain.rs. Expect the entry to be retained today.

## Recommendations

When `rc == 0`, Phase C should require one of these:
- `stale_tip == false`;
- or `fork_id_at(snap_tip_height + 1) == fork_id_at(cur_tip_height + 1)` (more generally, equality of every height-derived proof input);
- or else take the existing `need_anchor_reverify` route and re-verify at `next_h`.

Record the verified height (or domain) in `ReleaseMempoolEntry`, and have `RevalidateAgainstTip` evict or re-verify entries whose domain changes. Add the two tests above so the gap cannot reopen silently when a second schedule entry is added.

## Validation Information
