# Sub-property Audit Run: banded-partition children (A, B) and first two Band-3 evacuation children (C, D)

**Batch**: `security-properties.md` — children of "Banded leaf partition is fixed and enforced" and of "Disaster-recovery evacuation never reuses a leaf"

**Items audited**:
- A (Band boundaries are constant and consistent): the argument holds. There is one constexpr definition (`leaf_cursor.h:27-33`). It agrees with the wallet spec (`#ws-band-boundaries-ranges`, wr:cursor, wr:exhaust, Tier-2 clamp text), the paper (`#bx-instantiation-bands`), the design doc, the whitepaper, `file-formats.md`, `restore-trust-model.md` and the Python model constant. The TLA+ model is an abstract 6-leaf instance with the same band order. Nothing is configurable at runtime. The "distinct domain tag on change" clause is a process obligation with no code guard (noted, not filed).
- B (Purpose-tag enforcement at signing): the argument holds. Both fresh-binding entry points apply `require_spend_leaf` to the leaf that is then bound and signed. `XmssTree::sign_at` plus `verify_signed_leaf` ensure the signed leaf index equals the checked leaf, so there is no gap between the requested leaf and a skipped or floored one. Reserve-band use requires `sweep_change_index`, which only `SpendKind::OwnerSweep` sets. Band 3 is reachable from the ordinary signer only by exact regeneration of an already-bound (authenticated, imported) digest. No issue filed.
- C (Recovery-only mode is latched before evacuation): the latch-before-draw half holds. The latch-before-scan half does not hold as worded: `prepare_at_tip` scans the chain and mempool before writing `RecoveryOnly`. Filed Info `recovery-scan-runs-before-recovery-only-latch`. Ordinary and end-of-life signing are disabled in the signer and at registration.
- D (Band-3 leaf allocation excludes every possibly-used leaf): the leaf-reuse argument holds. The exclusion set is the union of journal, import, chain and mempool observations, and blocks on node read failure. The draw is uniform (`randombytes_uniform` over unset bits) and without replacement. The reservation is committed through the recovery journal before signing. Exhaustion fails closed. The ordinary cursor is untouched. No subtree cache exists, so the cache-verification grandchild holds vacuously. Gap filed: the exclusion inputs are unauthenticated and their adoption is durable, so a lying node can exhaust or downgrade the disaster band. Filed as `node-reported-mempool-band3-leaves-permanently-consume-disaster-band` (Low). This is fail-safe for reuse but strands funds.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Signed leaf equals checked leaf` (the leaf the band check accepts is exactly the leaf index inside the released signature, after any skip, floor or fence). Argument closes: `binding_sign.cpp:83-86,141-150`, `xmss_tree.cpp:174-198`, `signer.cpp:14-25`.
- Inside B: `Ordinary regeneration of adopted Band-3 bindings` (an ordinary installation can re-emit, through `regenerate_` or `resign`, a Band-3 signature whose binding it imported from an authenticated vault). Argument: this regenerates only the bound digest, and deterministic signing gives a byte-identical signature, so no new message is signed. It holds conditional on the deterministic-signing child, which is unticked elsewhere.
- Inside C: `Latch precedes the first scan` — gap (Info issue). `Latch precedes the first draw` — holds. `Latch is OS-account-wide and refuses ordinary opens of the seed` — holds (`active_network_record` throws for a `RecoveryOnly` record or a recovery ticket).
- Inside D: `Exclusion-set inputs are authenticated before durable adoption` — gap (Low issue).
- Inside D: `Disaster-band subtree cache verified before use` — holds vacuously. No cache exists, and recovery always regenerates the full tree (`native_recovery_signature` → `sign_wire`; or `XmssTree(seed)`) and verifies against the owner.

**Context loaded**:
- Lists: `security-properties.md` (main paragraph and lines 18-70); `spec-statements.md` (`#ws-band-boundaries-ranges`, `#ws-wr-cursor-monotonic`, `#ws-wr-cursor-recovery-band-allocation`, `#ws-wr-cursor-verified-resumption`, `#ws-wr-multidevice`, `#ws-wr-exhaust`, `#bx-def-partition`, `#bx-band-sizes-domain-tag`, `#bx-durable-state-components`, `#bx-sign-monotonic`, `#bx-sign-evac`, `#bx-replay`, `#bx-evac-leaf-selection`, `#bx-instantiation-bands`, `#bx-band3-subtree-cache-verify`, `#dt-banded-partition-handoff`, `#wp-banded-xmss-overview`, operator-guide recovery passages at lines 1251-1255). Failure modes were not loaded wholesale; earlier runs 1336 and 1400 list the banded-partition and Band-3 sections and served as the checklist, along with the coordinator's named priors.
- Code: `wallet/core/include/specie/wallet/leaf_cursor.h`; `wallet/core/src/{binding_sign,binding,binding_store (persist_records/load),recovery_sign,xmss_tree,signer,tx_sign,coin_tracker (observed_recovery_leaves)}.cpp`; `wallet/core/include/specie/wallet/recovery_scan.h`; `wallet/walletd/src/{wallet_disaster_restore,installation_recovery,installation (register_wallet_device, ExclusiveSource::retire),installation_storage (network_record, active_network_record),installation_directory,wallet_unlock,wallet_signer_setup (build_bind_signer, adopt_tracker_observations),wallet_scan,wallet_rpc_recovery_preview,wallet_rpc_recovery_review,wallet_spend (PreparedSpend::recovery),wallet_rpc_sweeps,wallet_vault_store (import_vault),wallet_recovery_native,real_chain_client (mempool/block parsing)}.cpp`; `wallet/model/vault_state_model.py` (constants); `formal/banded-xmss/BandedXMSS.tla` (band definitions).
- Docs: grep over `docs/spec/specie-wallet-spec.tex`, `wallet/docs/*.md`, `docs/design-tradeoffs.md`, `README.md` for band numbers.

## Argument summary

### A — Band boundaries are constant and consistent
Claim (strongest reading): every place that encodes a band boundary uses N = 65536, β1 = 48128, β2 = 49152. No runtime input (flag, env, RPC, file) can change these values. The code ties any change to a new derivation domain tag.

1. **Single code definition.** `LEAF_TREE_HEIGHT = 16`, `LEAF_CAPACITY = 1<<16`, `DISASTER_LEAF_BEGIN = LEAF_CAPACITY - 16384 = 49152`, `SWEEP_LEAF_BEGIN = DISASTER_LEAF_BEGIN - 1024 = 48128` (`leaf_cursor.h:27-33`), all `inline constexpr`. A grep over `wallet/`, `node/consensus`, `node/src/ledger` and the formal and UI trees finds no other numeric definition. Every use goes through these names: `binding_sign.cpp:27-30`, `recovery_sign.cpp:47,56,92,200`, `binding.cpp:203,267`, `recovery_leaves.cpp:9-10`, `recovery_leaves.h:12` (bitset size 16384), `coin_tracker.cpp:361-366`, `recovery.cpp:127-129`, `recovery_scan.h:150`, `wallet_scan.cpp:182`, `wallet_rpc_recovery_preview.cpp:94-98`, `handoff_activation.cpp:101`, `wallet_recovery_native.cpp:13`, `wallet_recovery_console.cpp:171`, `key_manager.cpp:119,123,199`, `leaf_cursor.cpp:73,85`.
2. **Agreement with documents.** Wallet spec `[0,48128)`, `[48128,49152)`, `[49152,65536)` (tex:597-598, 806, 810, 972). The Tier-2 clamp text (tex:886: +1024 clamped at 48128; +64 inside the reserve keeping at least 16 sweep leaves) matches `tier2_restore_leaf_fence` (`leaf_cursor.h:43-53`: cap at `SWEEP_LEAF_BEGIN`, then at `DISASTER_LEAF_BEGIN - 16`). The paper's `#bx-instantiation-bands` (R_eol = 1024, R_rec = 16384) and `#dt-banded-partition-handoff`, `#wp-banded-xmss-overview`, `file-formats.md:51` and `restore-trust-model.md:69` all agree.
3. **Models.** `vault_state_model.py:22` `NORMAL_LEAF_COUNT_REAL = 48128` agrees but is unused (the model works in abstract 64-leaf units). TLA+ uses `Bnorm={0,1}, Beol={2}, Brec={3,4,5}`, `Beta2 = 3`, the same contiguous ascending structure at N = 6. That abstraction is legitimate. No model contradicts the code.
4. **Not configurable.** `main.cpp` and `wallet_cli.cpp` have no band options. The constants are compile-time, and `LeafRange` records cannot widen Band access: purpose checks use the constants, not the ranges, and `carve_range` clips grants at `DISASTER_LEAF_BEGIN` (`leaf_cursor.cpp:85`).
5. **"Any change requires a distinct derivation domain tag"** (`#bx-band-sizes-domain-tag`). Nothing in code binds the band constants to a derivation version: no `static_assert` against a tag, and no band parameters in any persisted record, so a future release with different constants would not be detected by an older one sharing the seed. The wallet's `LEAF_TREE_HEIGHT = 16` and the consensus `specie_xmss::H = 16` (`xmss_w24.hpp:43`) are also duplicated without a compile-time tie. Both agree today. Per `AVOIDING-FALSE-POSITIVES.md` §1 this is a "what if it changes" observation, so it is not filed. A failure-mode addition is proposed below.

**Gap**: none in shipped behavior.

### B — Purpose-tag enforcement at signing
Claim: (i) a fresh ordinary payment signs only at leaf < 48128; (ii) a leaf in [48128,49152) signs only within an owner sweep whose outputs all pay the sweep's change target; (iii) no ordinary-signer path produces a signature at leaf ≥ 49152 over any digest not already bound by a recovery installation. All three apply to the leaf actually signed.

1. **Fresh-binding entry points.**
   - `bind_and_sign` (`binding_sign.cpp:33-54`) refuses when `recovery_destination_` is set. For an unbound path it requires `p.leaf == next_leaf_for(...)` and calls `require_spend_leaf(leaf, false)`, which throws `DisasterLeafReserved` at ≥ 49152 and `AddressSweepOnly` at ≥ 48128. There is no production caller (grep), only the ABI and tests.
   - `bind_inputs` (`:56-126`) is the only production fresh path, via `sign_tx` (`tx_sign.cpp:74`). For each distinct address it computes `leaf = next_leaf_for(...)`, calls `require_spend_leaf(leaf, sweeping_out)`, and stores that same `leaf` in `paths`. `reserve(batch)` persists exactly these paths, and `sign_reserved(path)` signs `path.leaf`.
2. **Signed leaf equals checked leaf.** `XmssTree::sign_at(leaf, …)` (`xmss_tree.cpp:174-198`):
   - It refuses `leaf < cursor` and skips the handle to `leaf`.
   - It calls `specie_xmss_sign`, which signs at the handle's cursor.
   - It persists.
   - It calls `verify_signed_leaf(owner, msg, leaf, sig)`, which decodes the leaf index from the signature bytes (`signer.cpp:21-24`) and throws unless it equals `leaf`.

   A signature at any other leaf therefore never leaves `sign_at`. Floors and fences enter only through `next_leaf_for` (`binding.cpp:152-187`, `max(range lo, highest bound+1, max(tree cursor, floor))`), before the band check. A floor that lands in Band 3 therefore produces a refusal, not a Band-3 signature. No path re-computes the leaf after the check (the coordinator's prior is ruled out).
3. **Reserve band only for sweeps.**
   - `sweep_change_index` is set only when `sign_tx(..., allow_reserve=true)` is called (`tx_sign.cpp:60-66`, target must be branch 1). Only `PreparedSpend::sign(..., SpendKind::OwnerSweep)` passes `allow_reserve` (`wallet_spend.cpp:146`). Its callers are `sweep_selected`, which is called by `sweepowner` and the automatic `sweep_ready_twins`.
   - In `bind_inputs`, every output must pay `expected_owner({1, sweep_change_index})`, or the call throws (`binding_sign.cpp:72-80`). The target address itself is not granted reserve leaves (`:85`).
   - Delegated credentials are refused for `allow_reserve` (`tx_sign.cpp:68`).
   - Consolidation is `SpendKind::Consolidation`, so normal band only.
4. **Disaster band from the ordinary signer.**
   - Fresh: impossible (step 1).
   - Regeneration: `resign`/`regenerate_` (`binding.cpp:225-251`) signs only `map_[p].dig` at `p.leaf`. An ordinary `map_` can hold Band-3 paths only through `adopt_bindings` from an authenticated vault or handoff package, so the digest is the recovery installation's own bound digest and the result is byte-identical (deterministic signing).
   - Stateless and library entry points (`specie_sig_sign`, in-memory mode) were filed earlier (`signer-library-exposes-stateless-leaf0-and-in-memory-modes`) and are not re-audited.
5. **Recovery installation.** `bind_and_sign`, `bind_inputs` and `next_leaf_for` all throw `RECOVERY_ONLY` (`binding_sign.cpp:35,62`; `binding.cpp:154-155`). `regenerate_` routes to `sign_bound_recovery`, which requires `permits_replay` (Band 3, all outputs to the destination) and the evidence bit.

**Gap**: none.

### C — Recovery-only mode is latched before evacuation
Claim: before a recovery installation scans for exclusions or draws any Band-3 leaf, a durable `rec_only` state exists that disables ordinary and end-of-life signing for that seed on that installation, and nothing can unset it.

1. **Latch write.** `prepare_disaster_recovery` (`installation_recovery.cpp:95-145`), under `DirectoryLock`:
   - It sets the OS-account record `Unclaimed` → `RecoveryOnly` with the destination, only if `fresh && !ticket`. Any other state is refused via `destination_of`.
   - It initializes the recovery head and calls `record.save` (`atomic_write`).
   - It then writes the recovery ticket.
   - The caller writes the `'R'` seed blob after the latch (`wallet_disaster_restore.cpp:86-92`).
2. **Latch before draw.**
   - A Band-3 draw happens only in `sign_recovery_leaf`, which requires `recovery_destination_`.
   - That field is set once, in the constructor (`binding.cpp:17`), from `installation_device->recovery_destination`. That value is produced only by `open_disaster_recovery`, which requires the on-disk record to be `RecoveryOnly` plus a matching recovery ticket (`installation_recovery.cpp:147-171`), or by the `ActivatedRecovery` receiver branch (`installation.cpp:226-235`).
   - So every draw is preceded by a durable latch read from disk. Holds.
3. **Ordinary and end-of-life signing disabled for the seed on this OS account.**
   - `active_network_record` throws `RECOVERY_ONLY` for a recovery ticket or a `RecoveryOnly` record (`installation_storage.cpp:131-145`). Every ordinary unlock goes through `register_wallet_device` because `installation_directory()` is never empty (`installation_directory.cpp:9-14`).
   - `ActivatedRecovery` refuses non-receiver opens.
   - In the signer, see B.5.
   - Nothing transitions `RecoveryOnly` back to an ordinary state, except `Retired` via recovery handoff.
4. **Latch before scan — does not hold as worded.** `prepare_at_tip` builds `ScanRecoveryView` (full chain and mempool) and runs `recover()` before `prepare_disaster_recovery` (`wallet_disaster_restore.cpp:66-85`). The pre-latch observations are adopted after the latch (`:99`).
   - Safety still follows: the directory has no signer before the latch; the record re-check under the lock refuses if an ordinary claim appeared; and the quote re-scans the tip and mempool before drawing.
   - The residual is a window in which a concurrent ordinary restore of the same seed on the same OS account is not refused.
   - Filed Info `recovery-scan-runs-before-recovery-only-latch`.
   - The confirming test is described in the issue.

**Gap**: ordering divergence (Info).

### D — Band-3 leaf allocation excludes every possibly-used leaf
Claim: a freshly drawn Band-3 leaf ℓ for address a satisfies the following. ℓ ∉ (this installation's reservations ∪ imported authenticated records ∪ chain-observed ∪ mempool-observed Band-3 leaves of a). ℓ is drawn uniformly from the complement. ℓ is durably reserved together with digest, slots and intent before signing. The draw fails if the complement is empty. The ordinary cursor is unaffected. Leaves used by unobserved concurrent recovery installations are outside what code can exclude; this is the paper's documented human attestation (`First`/`REPEAT`).

1. **Exclusion-set completeness.**
   - Journal: `load()` re-derives bits from every Band-3 binding (`binding_store.cpp:392-394`). `sign_recovery_leaf` also refuses if the drawn path is in `map_` (`recovery_sign.cpp:200-202`).
   - Imports: `vaultimport` works in recovery mode and adopts bindings and recovery leaves (`wallet_vault_store.cpp:246-283`), including on `VaultReplayConflict` (`:122-127`).
   - Chain: at prepare (`wallet_scan.cpp:179-191`) and at every sync tick (`:250-254`, `collect_observed_leaves`).
   - Mempool: at quote time (`wallet_rpc_recovery_preview.cpp:87-105`).
   - Blocking on read failure:
     - `recovery_mempool` throws `MEMPOOL_UNAVAILABLE`;
     - an input without a leaf index sets `missing_index`, which throws `RESTORE_UNFENCED`;
     - the quote requires `tracker->last_scanned() == tip` and a matching tip hash;
     - the scan throws on unlinked blocks.
   - The quote is recomputed under the wallet lock after operator confirmation (`wallet_rpc_recovery_review.cpp:95`), and its id covers `bits`.
   - Holds for leaf reuse.
2. **Draw.**
   - `sample_recovery_leaf` (`recovery_sign.cpp:37-48`): `randombytes_uniform(count)` over the unset indices, which is uniform; it throws when `count == 0`.
   - Within a batch there is one leaf per address, and the bit is set in `next_leaves` before the next address is drawn.
   - Across batches, `recovery_leaves_` is swapped in only after commit.
   - Isolation from the ordinary cursor:
     - the draw never calls `tree_for_` or `persist_state_`;
     - the native backend is stateless (`wallet_recovery_native.cpp`);
     - `collect_observed_leaves` skips `HighWater::raise` in recovery mode;
     - `leaf_fence` is zeroed (`wallet_scan.cpp:161-165`).
   - Holds.
3. **Commit before sign.** `persist_records(next_bindings, next_leaves, coverage, blind_repeat)` goes through `RecoveryJournal::commit` with `storage_failed_` latched (`recovery_sign.cpp:205-212`). `sign_bound_recovery` verifies the journal before and after signing (`:100-117`). Earlier runs argued the crash-safety. Holds.
4. **Exhaustion.** `RECOVERY_BAND_EXHAUSTED` is thrown before any commit, and the quote offers no batch when `bits.all()`. Holds (fails closed).
5. **Subtree cache.** No cache is implemented (grep finds no subtree or sibling cache in `wallet/` or `node/src/ledger`). Signing regenerates from the seed and the result is verified against `expected_owner`. Holds vacuously.
6. **Gap.** The observations in (1) are taken from node data that is not verified (the mempool `leaf_index` is a JSON field; block leaf indices come from unverified signatures in depth-0 blocks). Adoption is durable and only ever adds bits. This is fail-safe for reuse, but a lying node can permanently exhaust an address's disaster band, or flip `Resume` to `BlindRepeat`. Filed Low `node-reported-mempool-band3-leaves-permanently-consume-disaster-band`. The confirming test is described in the issue.

**Issues filed**:
- `/workspace/audits/wallet-onetime-key/issues/plausible/node-reported-mempool-band3-leaves-permanently-consume-disaster-band.md` (Low)
- `/workspace/audits/wallet-onetime-key/issues/plausible/recovery-scan-runs-before-recovery-only-latch.md` (Info)

**Unanchored findings**: none.

**Out-of-batch findings** (in scope of the main property, belonging to other parents; not filed here):
- `tier2_restore_leaf_fence` returns `chain_floor` unchanged (no stride) once `chain_floor ≥ 49136` (`leaf_cursor.h:48-52`). An address whose observed floor is in the last 16 reserve leaves gets no safety stride against unbroadcast signatures just above the floor. This is spec-consistent ("preserving at least 16 sweep leaves"), but the protection disappears at that point. For the restore/Tier-2 parent.
- `sweep_ready_twins` (`wallet_rpc_sweeps.cpp:100-125`) automatically signs an `OwnerSweep` when third parties plant equal-commitment twins. It can therefore consume end-of-life reserve leaves without a holder decision. This belongs to the "unsolicited third-party outputs cannot force leaf use" parent (related issue already filed: `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation`).
- The latch is per OS account. Restoring the same seed as an ordinary wallet under another OS account or host after evacuation begins is not prevented by code. This belongs to the single-signer parent and is documented as operator responsibility.

**Out-of-scope observations**: none.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under "Band-3 exclusion set is complete"): `Band-3 exclusion observations are authenticated before durable adoption — disaster-band leaf indices from blocks or mempool are adopted durably only when backed by a verified signature or confirmation, so node-fabricated indices cannot exhaust the band or revoke verified-resumption status.`
- **To `security-properties.md`** (under "Purpose-tag enforcement at signing"): `Signed leaf equals band-checked leaf — the leaf index embedded in every released signature is the one the band check accepted.`
- **To `failure-modes.md`**: `Duplicated protocol constants without a compile-time tie — wallet LEAF_TREE_HEIGHT vs consensus xmss H, and band sizes vs derivation domain tag; a change to one is not detected by the other or by older releases sharing the seed.`
- **To `failure-modes.md`**: `Fail-safe evidence poisoning — monotone union sets (used bitmaps, floors) fed by unauthenticated node data can be saturated to strand funds even though they never cause reuse.`
- **To `code-locations.md`**: `wallet/walletd/src/real_chain_client.cpp: parse_tx_obj / read_mempool (mempool leaf_index taken from a JSON field, not a signature)`; `wallet/walletd/src/wallet_rpc_recovery_preview.cpp: current_recovery_quote (mempool Band-3 adoption)`; `wallet/walletd/src/wallet_disaster_restore.cpp: prepare_at_tip (scan/latch ordering)`.
- **To `spec-statements.md`**: none new (`#bx-evac-leaf-selection` already carries the latch-then-scan order).

**Missing from targets**: none needed. No build toolchain, so no PoC was executed.

**Ambiguities / uncertainties**:
- C's "before scanning" is taken from the paper (informative). The normative wallet spec requires only that ordinary and end-of-life signing be "kept disabled" in a recovery-only installation. If the coordinator reads C as latch-before-draw only, C holds outright, and the Info issue is a divergence note.
- B's treatment of ordinary-mode regeneration of adopted Band-3 bindings depends on the unticked "Deterministic signing makes replay safe" child.
