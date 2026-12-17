# Bridge-in relayer, release mempool and template policy

**Scope:** release-batch relay between peers, release-mempool admission and anti-DoS policy, the node's
connect and witness-emitter boundaries, mempool ranking, miner template assembly, the RPC surface, and the
permissionless relayer daemon (`relayer/`). This document is normative for those parts.

**Consensus boundary:** protocol validity, block-body wire encodings, fee formulas and proof bindings are
defined in [the consensus specification](../../docs/spec/specie-data-structures-spec.tex). The witness
bundle's `bridge_flag` (0, 1 or 2) and the emitter's intermediate-root paths are defined in
[FOLD-PRODUCER-STATE-MACHINE.md](FOLD-PRODUCER-STATE-MACHINE.md) §7c–§7d. Where this document and the
consensus specification disagree on a validity rule, the consensus specification wins.

---

## 1. Scope and roles

1. **Bridge-IN only.** Bridge-OUT (`txVersion = 2` `BRIDGE_LOCK` + destination claim) is user-driven and out of scope for the relayer subsystem. `BRIDGE_REGISTER` (`txVersion = 3`) is an ordinary signed transaction relayed through the standard transaction mempool.
2. **Three separate roles:**
   - **Miners (`specied -mine`, C++):** PoW, template assembly, and fast (`~50 ms`) native verification of `Π_meta` batch proofs via `specie_accept_batch_release_stateless`. **Zero ZK proving.**
   - **Bridge-IN Relayers (`relayer/` → `specie-relayer`, Rust, off-chain, permissionless):** Watch finalized burns on a registered spend layer, invoke that chain's `ChainProofBackend` to prove a position-independent 57-PI `Π_meta` batch proof (`1 ≤ b_cnt ≤ 32`) under the chain's registered translator VK, and broadcast an unplaced `ReleaseBatch` via `sendreleasebatch`. Relayer compensation is settled off-protocol on the source spend layer.
   - **Chain-Aggregate Provers (`specie-proverd`, Rust):** Fold mined blocks in-process using the batched bridge-block `CircuitData` cached at startup (§9); blocks without bridge operations need no bridge proving.

---

## 2. Unplaced `ReleaseBatch` Relay Object and Canonical Identifier

Because `Π_meta` binds no Specie state/bridge roots, transaction indices, or state-tree slots (`idx`), a `ReleaseBatch` is relayed in **unplaced form**. The proof itself remains cryptographically valid across competing blocks, mempool reordering, and reorganizations; however, **inclusion eligibility MUST always be re-checked against the current parent tip** because a reorg can remove a spend layer's registration, undo locks that funded its reserve, or spend one of its nullifiers on the winning branch.

### 2.1 Wire layout (`encode_unplaced(ReleaseBatch)`)

All integers are little-endian. A `Word` is 48 bytes: 12 canonical KoalaBear limbs (`< P = 0x7F000001`), each encoded as a little-endian `u32`.

```text
ReleaseBatch (unplaced P2P / RPC wire form):
  u32      b_cnt                       // 1 <= b_cnt <= MAX_BRIDGE_PROOFS (32)
  for j in 0..b_cnt:                   // 152 bytes per item (RELEASE_VBYTES)
    Word   chain_id                    // 48 B; MUST be identical across all j
    u64    gross_amount                // 8 B; carried verbatim into block release record
    Word   dest_owner                  // 48 B
    Word   nf                          // 48 B
  u32      proof_len                   // 1 <= proof_len <= MAX_RELEASE_PROOF_BYTES (2,097,152)
  u8[proof_len]  proof_bytes           // 57-PI Π_meta ProofWithPublicInputs
  u32      vk_len                      // 1 <= vk_len <= MAX_RELEASE_VK_BYTES (262,144)
  u8[vk_len]     vk_bytes              // VerifierOnlyCircuitData for release wrapper
  Word[5]  param_words                 // 240 B; P_0..P_4 in def:register order
```

- **Hard pre-parse size ceiling:**
  ```text
  MAX_RELEASE_BATCH_WIRE_BYTES
    = 4 + 32 * 152 + 4 + MAX_RELEASE_PROOF_BYTES + 4 + MAX_RELEASE_VK_BYTES + 240
    = 2,364,412 bytes
  ```
  Decoders MUST reject any input exceeding `MAX_RELEASE_BATCH_WIRE_BYTES` **before** allocating parse buffers, MUST validate every `Word` limb `< P`, and MUST reject trailing bytes.
- **Canonical relay identifier (`batch_id`):**
  ```text
  batch_id = SHA256(encode_unplaced(ReleaseBatch))   // 32-byte uint256
  ```
  All P2P `INV` / `GETDATA` / `NOTFOUND` messages, release-mempool keys, recent-reject caches, and RPC responses MUST use this exact `batch_id`.
- **Unplaced-to-C-ABI adapter (`encode_abi_releases`):**
  The frozen verifier-profile entry point `specie_accept_batch_release_stateless` ([abi.rs](../../prover/fold/specie-fold/src/abi.rs)) parses a placed-record slice of exact length `4 + 156 * b_cnt` bytes:
  ```text
  abi_releases_bytes:
    u32 b_cnt
    for j in 0..b_cnt:                 // 156 bytes per item
      Word chain_id | u64 gross_amount | Word dest_owner | Word nf | u32 idx
  ```
  For unplaced admission and `verifyreleasebatch`, the node MUST construct `abi_releases_bytes` by appending the canonical placeholder **`idx = 0u32`** (`00 00 00 00` LE) to each 152-byte unplaced record. **Verdict independence of `idx`:** `accept_batch_release_stateless` ([screen.rs](../../prover/fold/specie-fold/src/screen.rs)) projects each record onto `BurnItem { gross_amount, dest_owner, nf }` and never reads `idx`; therefore, for any placement vector `[idx_0, …, idx_{b_cnt-1}]`, the C-ABI verdict with placeholder `idx = 0` is bit-identical to the verdict at block connect after `AssignPlacement` assigns real slots.
- **Inclusion-time materialization into block body (`def:relayedextra`, `def:releaseleaf`):**
  When packing an admitted `ReleaseBatch` into a block template at height `h`, the miner:
  1. Preserves every item's `(chain_id, gross_amount, dest_owner, nf)` and internal order `0..b_cnt` atomically (all `b_cnt` items or none — partial consumption is consensus-invalid);
  2. Derives `release_fee(gross_j, h) = max(F_FEE, ⌊2 · r_bps[era(h)] · gross_j / 10^4⌋)` and `net_j = gross_j - release_fee(gross_j, h)` for coin commitment `C_rel = C(net_j, dest_owner_j, bridge_salt(nf_j))` and coinbase reward;
  3. Assigns each item's destination state-tree slot `idx_j` via `AssignPlacement` (producing the 156-byte placed release record `chain_id | gross_amount | dest_owner | nf | idx`);
  4. Emits one `WireBatchWitness` (`u32 b_cnt | u32 proof_len | proof | u32 vk_len | vk | Word[5] param_words`) into the release-witness section;
  5. Commits each release in `payloadRoot` (`def:releaseleaf`) using `SHA256(encode(WireBatchWitness))` for the batch covering that release.

---

## 3. P2P Protocol Framing, Paced Download and Solicitation

### 3.1 Protocol identifiers (`node/src/bitcoin_shell/protocol.h`)

- **Service capability bit (`ServiceFlags`):**
  ```cpp
  NODE_RELEASE_RELAY = (1 << 24),   // Peer has an active release verifier and participates in RELBATCH relay
  ```
- **Inventory type (`GetDataMsg`):**
  ```cpp
  MSG_RELEASE_BATCH = 7,   // Unplaced Π_meta ReleaseBatch, keyed by batch_id = SHA256(encode_unplaced)
  ```
- **Network message command (`NetMsgType`):**
  ```cpp
  inline constexpr const char* RELBATCH{"relbatch"};
  ```
  Payload of `RELBATCH` is the raw `encode_unplaced(ReleaseBatch)` byte sequence (no outer length prefix beyond the P2P message header).

### 3.2 Announcement tracking, paced `GETDATA` and solicitation rules

1. **Participating-node gate & handshake discovery:**
   - A node with an active release verifier (`m_release_verifier != nullptr`) MUST advertise `NODE_RELEASE_RELAY` in its `VERSION` `nServices` flags.
   - A node without an active release verifier (`!m_release_verifier`, for example a build without the verifier) MUST NOT set `NODE_RELEASE_RELAY`, MUST NOT send `INV(MSG_RELEASE_BATCH)`, `GETDATA(MSG_RELEASE_BATCH)`, or `RELBATCH`, MUST ignore incoming `INV(MSG_RELEASE_BATCH)` without requesting or penalizing, and MUST answer `GETDATA(MSG_RELEASE_BATCH)` with `NOTFOUND`.
2. **Announcement (`INV`) & bounded advertiser tracking:**
   - When a `ReleaseBatch` is admitted to the release mempool (via `sendreleasebatch` RPC or verified peer `RELBATCH`), queue `INV(MSG_RELEASE_BATCH, batch_id)` **only** to connected peers advertising `NODE_RELEASE_RELAY` (respecting per-peer known-inventory filters to avoid echo loops).
   - Upon receiving `INV(MSG_RELEASE_BATCH, batch_id)` from peer `p`:
     - Ignore if peer `p` did not advertise `NODE_RELEASE_RELAY`, or if `batch_id` is already in the release mempool, in `pending_verify` (queued or currently verifying), or in `permanent_reject_cache` / `tip_reject_cache`.
     - Otherwise record `p` in a bounded **announced-batch map** (`MAX_ANNOUNCED_RELEASE_BATCHES = 256` distinct `batch_id`s globally with FIFO eviction, and at most **`MAX_ANNOUNCED_PER_PEER = 32`** entries per peer so one flooding peer cannot evict all global slots; up to **`4` advertising peers** remembered per `batch_id` — a 5th advertiser for an already-tracked `batch_id` is ignored).
3. **Paced `GETDATA` scheduler (prevents overload stranding and wasted downloads):**
   - Run a lightweight download scheduler on `INV` arrival, on verification completion, on `NOTFOUND`/timeout, and on a `1 s` timer.
   - Maintain a dedicated release-batch solicitation table (separate from `GETAGGTIP`) bounded by:
     - **`MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER = 4`**,
     - **`MAX_INFLIGHT_RELEASE_BATCHES_GLOBAL = 32`**,
     - per-request deadline **`30 s`**.
   - **Backpressure, queue reservation & token reservation BEFORE `GETDATA`:** Issue `GETDATA(MSG_RELEASE_BATCH, batch_id)` to a remembered advertiser `p` ONLY when:
     1. `batch_id` is not already in-flight, in `pending_verify`, in the pool, or in either reject cache;
     2. `in_flight_global + p2p_verify_queue.size() < MAX_P2P_VERIFY_QUEUE (32)` — this **bindingly reserves** 1 P2P queue slot for `(p, batch_id)` (local RPC `sendreleasebatch` uses a separate 4-slot RPC queue, so RPC traffic cannot take a reserved P2P slot);
     3. peer `p` has an available per-peer in-flight slot (`< 4`) AND `>= 1` available unreserved FRI verification token (§4.1).
   - **Token reservation:** Immediately upon issuing `GETDATA(MSG_RELEASE_BATCH, batch_id)` to peer `p`, **reserve 1 token** from `p`'s FRI bucket (decrementing available tokens at `GETDATA` time so concurrent/rapid request waves can never exceed the burst cap of `10`). The reservation is **consumed** when the delivered batch is enqueued into Phase B (or rejected in Phase A), and **released** (refunded, clamped to burst `10`) on `NOTFOUND`, `30 s` timeout, or peer disconnect.
   - Because `GETDATA` is deferred while capacity/tokens are full, **provided `batch_id` remains in the bounded `announced` map** (`≤ 256` distinct batches globally, `≤ 32` per peer), honest announcements are automatically fetched as soon as a slot/token opens without requiring a fresh `INV`. (Under a multi-peer flood exceeding `256` distinct `batch_id`s, FIFO eviction may drop older un-fetched entries, which then require a subsequent `INV` or relayer rebroadcast.)
4. **Timeout, `NOTFOUND`, late-reply grace, and retry from backup advertisers:**
   - **Timeout (`30 s`):** Remove `(p, batch_id)` from the active solicitation table (releasing its per-peer/global in-flight slot, its P2P queue reservation, and **its reserved FRI token**), insert `(p, batch_id, grace_deadline = now + 60 s)` into a bounded **late-reply grace table** (cap `256`, FIFO eviction — note that if more than `256` distinct solicitations time out within `60 s`, FIFO eviction may expire an older grace entry early so a very late reply falls through to the `+20` unsolicited path), remove `p` from `announced[batch_id]`, and immediately schedule a retry from any remaining remembered advertiser in `announced[batch_id]` (or drop `announced[batch_id]` if no advertisers remain).
   - **`NOTFOUND(MSG_RELEASE_BATCH, batch_id)` from peer `p`:** Immediately remove `(p, batch_id)` from the active solicitation table (releasing its in-flight slot, P2P queue reservation, and **reserved FRI token**, without adding a grace entry), remove `p` from `announced[batch_id]`, and immediately schedule a retry from any remaining remembered advertiser.
   - **Peer disconnect:** Remove every active solicitation `(p, batch_id)` for peer `p` — **releasing each entry's per-peer/global in-flight slot, its binding P2P queue reservation, and its reserved FRI token** — remove `p` from all `announced` entries (discarding `p`'s token bucket), and immediately schedule retries for any affected `batch_id` from remaining advertisers.
5. **Delivery (`RELBATCH`), late replies & unsolicited rejection:**
   - Upon receiving `RELBATCH` from peer `p`, reject immediately if `payload.size() > MAX_RELEASE_BATCH_WIRE_BYTES`, then compute `batch_id = SHA256(payload)`.
   - If `(p, batch_id)` is in the active solicitation table: remove the solicitation entry and run Phase A pre-verify screening (§4.2). If Phase A passes, transfer its **pre-reserved P2P queue slot** directly into `p2p_verify_queue` (never full, because RPC uses its separate 4-slot queue), insert `batch_id` into `pending_verify`, and erase `announced[batch_id]`. (On any Phase A failure, release the P2P queue slot and erase `announced[batch_id]`.)
   - Else if `(p, batch_id)` is in the **late-reply grace table** (unexpired): consume the grace entry and **drop the payload before FRI verification WITHOUT penalizing the peer** (`+0` misbehavior).
   - Else (never requested from `p`, or arrived after the `60 s` grace window expired): **drop immediately without running FRI verification** and apply peer misbehavior penalty (`+20`, discouragement threshold `100`).
6. **Serving (`GETDATA`):** Upon receiving `GETDATA(MSG_RELEASE_BATCH, batch_id)`:
   - If `batch_id` is in the release mempool, reply with `RELBATCH(raw_bytes)`.
   - Otherwise reply with `NOTFOUND(MSG_RELEASE_BATCH, batch_id)`.

---

## 4. Ordered Admission Pipeline, Single-Worker Serialization, C-ABI Polarity and Anti-DoS

Native FRI verification of `Π_meta` takes `~25–50 ms`. Full nodes MUST run every cheap structural and tip-state check **before** invoking the FRI verifier, and MUST guard the async verification→commit transition with tip-identity and atomic pool re-checks.

### 4.1 Anti-DoS guardrails

1. **Per-peer FRI token bucket:** Each peer gets a token bucket for FRI verifications: **refill `5` verifies/sec, burst `10`**. One token is **reserved** atomically when issuing `GETDATA` (§3.2.3), **consumed** upon enqueueing Phase B, and **released** (clamped to burst `10`) on `NOTFOUND` or `30 s` timeout.
2. **Single dedicated FRI verification worker thread + segregated bounded queues (`MAX_P2P_VERIFY_QUEUE = 32`, `MAX_RPC_VERIFY_QUEUE = 4`):**
   - Offload Phase B FRI verification to **one dedicated worker thread** servicing a `32`-slot P2P queue (bindingly reserved at `GETDATA` time so a delivered solicited batch never overflows) and a separate `4`-slot local RPC queue (so `sendreleasebatch` bursts cannot evict or starve reserved P2P slots), both deduplicated by `batch_id` via `pending_verify`.
   - One worker thread keeps P2P I/O and block validation completely unblocked, sustains `~20–40` batch verifies/sec (far above block capacity of `M = 4` batches / 10 min), and eliminates worker-vs-worker commit races.
3. **Configurable minimum fee floor:** Nodes support `-minreleasebatchfee=<units>` (default `100` base units on `main`/`test`, `0` on `regtest`; operators may override explicitly, e.g. `-minreleasebatchfee=0` to disable) requiring `Σ release_fee(gross_j, tip_height + 1) >= min_release_batch_fee` for public mempool admission and P2P relay.
4. **Two separate reject caches:**
   - **`permanent_reject_cache`** (bounded LRU, default `1024` `batch_id`s): holds tip-independent structural/cryptographic failures (`Malformed = 1`, `ProofOrVkRejected = 4`, `AmountRange = 6`, `AmountLimitExceeded = 9`, and self-cert/`P_4` `ParamMismatch`). Never cleared on tip change.
   - **`tip_reject_cache`** (bounded LRU, default `1024` `batch_id`s): holds tip-dependent failures (`NotRegistered`, `BelowFloor = 7`, `PiUnbound = 5` — which includes live-anchor mismatch against a peer on a different tip — registration-record `ParamMismatch = 3`, spent nullifier, reserve shortfall, `height <= AGG_LAG`, `FeeTooLow`, `ConflictLowerFee`). Cleared completely on every `BlockConnected` and `BlockDisconnected`.

### 4.2 Ordered admission pipeline (Phase A Pre-verify → Phase B Worker FRI → Phase C Atomic Commit)

#### Phase A — Pre-verify screening (under tip + pool read snapshot)

1. **Size cap & exact decode:** Reject `bytes.size() > MAX_RELEASE_BATCH_WIRE_BYTES`; decode exact `ReleaseBatch` (`1 <= b_cnt <= 32`, canonical Words `< P`, `1 <= proof_len <= MAX_RELEASE_PROOF_BYTES`, `1 <= vk_len <= MAX_RELEASE_VK_BYTES`, zero trailing bytes; gross range/cap is NOT collapsed into decode so Step 4 below emits distinct `AmountRange (6)` vs `AmountLimitExceeded (9)` verdicts). Failure ⇒ `permanent_reject_cache` + peer penalty (`+20`).
2. **Duplicate, `pending_verify` & reject-cache check:**
   - If `batch_id` is already in the release mempool: for P2P drop silently; for `sendreleasebatch` RPC return **idempotent success** (`already_in_pool: true`, §7).
   - If `batch_id` is already in `pending_verify`: for P2P drop silently; for `sendreleasebatch` RPC await the in-flight verification result (bounded by a `5 s` RPC timeout; on timeout return transient RPC busy error without mutating state).
   - If `batch_id` is in `permanent_reject_cache` / `tip_reject_cache`: drop silently for P2P; for `sendreleasebatch` RPC return the cached structured reject error.
3. **Snapshot tip identity & mandatory registration record:**
   - Capture `(snap_tip_hash, snap_tip_height)` together with the tip `BridgeState` entry for `chain_id`.
   - Require `snap_tip_height + 1 > AGG_LAG (6)` (else `tip_reject_cache`, no penalty).
   - Require all `b_cnt` items carry the identical `chain_id` (else `permanent_reject_cache` + peer penalty `+20`).
   - Require `chain_id` is registered in tip `BridgeState` (else `tip_reject_cache`, no penalty).
   - **Mandatory independent registration words:** Look up `reg_words = BridgeState::RegWordsFor(chain_id)` (persisted in `bridge.dat` for every `BRIDGE_REGISTER` op, [bridge_state.cpp](../src/chainstate/bridge_state.cpp)) and `live_anchor = BridgeState::AnchorFor(chain_id)`. Both lookups are **mandatory** — if either is unexpectedly absent for a registered chain (local state corruption), fail closed as a local state/verifier fault (`rc < 0` semantics: do NOT pass `ZERO12`, do NOT fall back to witness-supplied words, do NOT penalize the peer).
   - Verify `fold(DOM_CHAIN_ID; P_0..P_4) == chain_id`, `P_4[0] == ENVELOPE_VERSION_V1 (1)`, `P_4[2..12] == 0` (failure ⇒ `permanent_reject_cache` + `+20`), and `P_0 == reg_words.burn_contract`, `P_3 == reg_words.vk_commit` (failure ⇒ `tip_reject_cache`, no penalty).
   - **Anchor rule:** Do **NOT** compare `P_1` (`anchor_genesis`) against live `live_anchor`. Pass `live_anchor` directly into Phase B so `Π_meta`'s `BATCH_PI_ANCHOR` is pinned to the live anchor.
4. **Canonical amount, reserve, and nullifier pre-screen:**
   - For each `j in 0..b_cnt`:
     - Require `gross_j <= u32::MAX` and `gross_j <= MAX_RELEASE_AMOUNT (1_000_000_000)` (else `permanent_reject_cache` + peer penalty `+20`).
     - Require `gross_j - release_fee(gross_j, snap_tip_height + 1) >= FLOOR (21_000)` (else `tip_reject_cache`, **NO** peer penalty).
   - Require all `b_cnt` nullifiers `nf_j` are pairwise distinct within the batch (else `permanent_reject_cache` + peer penalty `+20`).
   - Require no `(chain_id, nf_j)` is present in tip `BridgeState`'s nullifier tree (else `tip_reject_cache`, no penalty).
   - Require `Σ gross_j <= registered_leaf.balance` in `u128` (else `tip_reject_cache`, no penalty).
5. **Fee policy & preliminary replacement/headroom check:**
   - Compute `total_fee = Σ release_fee(gross_j, snap_tip_height + 1)`.
   - Require `total_fee >= min_release_batch_fee`, pool capacity headroom (`< 64` or `total_fee > min_entry.total_fee`), and replacement headroom (§5.2: if any `(chain_id, nf_j)` conflicts with existing pooled batch(es), `total_fee` MUST strictly exceed the sum of those conflicting batches' `total_fee`s) before spending FRI CPU (else `tip_reject_cache`, no penalty).

#### Phase B — Dedicated FRI verification worker thread

6. **Native FRI verify & 57-PI binding (`specie_accept_batch_release_stateless`):**
   - Consume the peer's FRI token reservation established at `GETDATA` time (§3.2.3; local RPC `sendreleasebatch` bypasses peer buckets).
   - Build `abi_releases_bytes` (`4 + 156 * b_cnt` bytes) using the §2.1 placeholder adapter (`idx = 0u32`).
   - Call `specie_accept_batch_release_stateless(snap_tip_height + 1, abi_releases_bytes, proof_bytes, vk_bytes, param_words, reg_words.vk_commit, reg_words.burn_contract, live_anchor)`.
   - Deliver `(batch_id, decoded_batch, raw_bytes, peer_id, snap_tip_hash, snap_tip_height, reg_words, live_anchor, rc)` to Phase C and remove `batch_id` from `pending_verify` atomically on commit completion.

#### Phase C — Atomic commit (under exclusive tip + release-mempool lock)

7. **Tip-identity check & atomic insertion:**
   - Acquire the tip + release-mempool lock. Compare current `(cur_tip_hash, cur_tip_height)` with `(snap_tip_hash, snap_tip_height)`:
   - **If `rc < 0` (local verifier/ABI fault):** discard without caching in either reject cache and without peer penalty.
   - **If `cur_tip_hash != snap_tip_hash` (stale tip — tip moved during async FRI verify):**
     - **If `rc > 0`:** **MUST NOT** add to `permanent_reject_cache` and **MUST NOT** penalize the sending peer. Drop cleanly.
     - **If `rc == 0`:** Re-check current tip state under the lock:
       - `cur_tip_height + 1 > AGG_LAG`, `chain_id` still registered, `RegWordsFor(chain_id) == reg_words`, `AnchorFor(chain_id) == live_anchor` (if anchor changed, re-run Phase B once against the new anchor),
       - `release_net(cur_tip_height + 1, gross_j)` valid for all `j`, all `(chain_id, nf_j)` still unspent, `Σ gross_j <= cur_balance[chain_id]`.
       - Recompute `total_fee = Σ release_fee(gross_j, cur_tip_height + 1)`.
   - **If `cur_tip_hash == snap_tip_hash` and `rc > 0`:** apply §4.3 relay polarity (`BelowFloor = 7`, `PiUnbound = 5`, registration-record `ParamMismatch = 3` ⇒ `tip_reject_cache`, **NO** permanent blacklist and **NO** peer penalty; tip-independent `rc ∈ {1, 4, 6, 9}` ⇒ `permanent_reject_cache` + peer penalty).
   - **If `rc == 0` and all current-tip checks pass:** atomically re-check duplicate `batch_id`, `total_fee >= min_release_batch_fee`, nullifier-conflict replacement (§5.2), and pool capacity (`64`, §5.1) under the lock — evicting lower-fee conflicting/tail entries atomically if strictly higher fee, else rejecting into `tip_reject_cache` without peer penalty. Only after insertion succeeds, queue `INV(MSG_RELEASE_BATCH, batch_id)` to peers.

### 4.3 C-ABI return-code polarity (Relay policy vs. Block connect)

| C-ABI `rc` | Meaning | Relay / mempool policy (Phase C) | Block connect (`BridgeState::ApplyBlock`, against authenticated parent + same-block txs) |
|---|---|---|---|
| `0` (`Foldable`) | Valid proof, VK commit, 57 PIs, `D_release`, and bounds | Proceed to Phase C tip + replacement + capacity commit | Pass release proof check |
| `5` (`PiUnbound`) | PI mismatch (includes live-anchor mismatch when an honest peer is on a different tip) | **Tip-dependent reject** (`tip_reject_cache`, **NO** permanent blacklist, **NO** peer penalty) | **Condemn block as consensus-invalid** (anchor is fixed for that block) |
| `7` (`BelowFloor`) | Height/era-dependent dust floor (`gross - release_fee(h) < FLOOR`) | **Tip-dependent reject** (`tip_reject_cache`, **NO** permanent blacklist, **NO** peer penalty) | **Condemn block as consensus-invalid** (height `h` is fixed for that block) |
| `3` (`ParamMismatch`) | Param-word / `chain_id` / registered-record mismatch | Self-cert/`P_4` failure caught in Phase A (`permanent_reject_cache` + `+20`); registration-record disagreement ⇒ `tip_reject_cache`, **NO** penalty | **Condemn block as consensus-invalid** |
| `1, 4, 6, 9` | Tip-independent structural / cryptographic fault (`Malformed`, `ProofOrVkRejected`, `AmountRange`, `AmountLimitExceeded`) | If `cur_tip_hash == snap_tip_hash`: `permanent_reject_cache` + peer penalty (`+50` for `4`, `+20` for `1, 6, 9`). If stale tip: drop without blacklist or penalty | **Condemn block as consensus-invalid** |
| `< 0` (`-1`, `-2`, `-3` caught panic, `-100` `RELEASE_VERIFIER_UNAVAILABLE`) | **Local verifier / ABI fault** (our bug or missing/unavailable verifier) | Reject locally **without** peer penalty and **without** caching | Return **`CommitResult::RELEASE_VERIFY_UNAVAILABLE`** — MUST NOT condemn block as consensus-invalid |

---

## 5. Release Mempool State Machine, Replacement and Reorgs

1. **Capacity, entry schema & eviction:**
   - Bounded volatile RAM pool: **`MAX_RELEASE_MEMPOOL_BATCHES = 64`** (`~18 MiB` typical footprint at `~280 KiB` per `Π_meta` batch; **`~144.3 MiB` worst-case raw payload** at `64 × 2,364,412 B` before index and queue overhead).
   - Each pool entry persists: **`(batch_id, raw_bytes, decoded_batch, total_fee, reg_words, anchor, admission_tip_hash, admission_time)`** (so §5.3 revalidation can compare live `RegWordsFor`/`AnchorFor` against the exact values verified at admission).
   - Indexed by `batch_id` (primary), secondary 1-to-1 map `(chain_id, nf) -> batch_id`, ordered by descending `total_fee` (FIFO on ties).
   - When inserting a 65th batch with `total_fee > min_entry.total_fee` (checked atomically under the pool lock), evict the lowest-fee batch (`min_entry`) and remove its nullifier keys.
2. **Nullifier overlap policy (`MAX_CONFLICTS_PER_NF = 1`, strictly higher-fee replacement):**
   - Every `(chain_id, nf)` in the pool maps to **at most one `batch_id`**. Consequently, all admitted batches in the pool are pairwise nullifier-disjoint.
   - If a candidate batch shares one or more `(chain_id, nf)` with an existing set `S` of conflicting pooled batches: admit ONLY if `candidate.total_fee > Σ_{b ∈ S} b.total_fee` (strict inequality in `u128`), atomically evicting all batches in `S` upon insertion. Otherwise reject into `tip_reject_cache` as `ConflictLowerFee` (no peer penalty).
3. **Symmetric tip-change revalidation helper (`RevalidatePoolAgainstTip(cur_tip_height, cur_bridge_state)`):**
   Called atomically under the tip + pool lock on **BOTH** `BlockConnected` and `BlockDisconnected`:
   - Clear `tip_reject_cache`.
   - **Evict an existing pooled batch if ANY of the following holds against the new tip:**
     1. `cur_tip_height + 1 <= AGG_LAG`;
     2. `chain_id` is no longer registered, or `RegWordsFor(chain_id)` / `AnchorFor(chain_id)` changed from the values verified at admission;
     3. any `(chain_id, nf_j)` in the batch is now spent in tip `Nullifier`;
     4. `Σ gross_j > cur_balance[chain_id]`;
     5. any item fails `release_net(cur_tip_height + 1, gross_j)` (e.g., across a halving era fee-rate boundary).
   - Retain all other pooled batches untouched, recomputing `total_fee = Σ release_fee(gross_j, cur_tip_height + 1)` for surviving batches if the halving era changed.
4. **On `BlockConnected(B)`:** run `RevalidatePoolAgainstTip(new_tip_height, new_bridge_state)`.
5. **On `BlockDisconnected(B)` (reorg):**
   - First run `RevalidatePoolAgainstTip(parent_tip_height, parent_bridge_state)` (evicting any already-pooled batch whose funding lock or registration was undone by disconnecting `B`).
   - Then extract each `(WireBatchWitness, slice of b_cnt releases)` from `B` back into unplaced `ReleaseBatch` form and submit to the §4.2 admission pipeline against the new parent tip.
6. **Durability:** The release mempool is volatile RAM state (matching the transaction mempool) and adds no store writes to [DURABLE-WRITE-ORDERING.md](DURABLE-WRITE-ORDERING.md).

---

## 6. C++ Node Consensus Connect, Witness Storage and Miner Template Policy

### 6.1 Consensus connect and witness emitter

1. **Constants:** `MAX_BRIDGE_PROOFS = 32`, `MAX_RELEASE_BATCHES = 4`, `MIN_LOCK_AMOUNT = 21_084`, `REGISTRATION_FEE = 210_000`, `MAX_RELEASE_AMOUNT = 1_000_000_000`. `node/src/consensus/fold/fold_vk.hpp` is generated by `cmake/gen_fold_vk.py`.
2. **Sequential connect pipeline in `BlockCommit::Commit` (`block_commit.cpp` + `ledger.hpp` + `bridge_state.cpp`):**
   Under the single whole-block `BridgeUnwindGuard`, which calls `m_bridge->RevertTo(bridge_mark)` on any return that does not commit:
   - **Step A — Structure, bridge-op ceiling, expiry, suffix, ramp, and v3 envelope pre-screen:** `DeserializeBlockBody` (`Σ b_cnt == n_releases <= 32`, `m <= 4`), combined bridge-op cap `CountBridgeOps(bb) <= MAX_BRIDGE_PROOFS (32)` (`n_v2 + n_v3 + n_rel <= 32`), `NoTxAfterBridgeOp` (`rule:bridgeposition`), expiry check, `height <= AGG_LAG` release reject, and `CheckRegistrationEnvelope` on every v3 tx.
   - **Step B — Sequential ledger value gate (`specie_core::validate_block` in `node/consensus/ledger.hpp`):**
     - Pass each v3 tx's derived `RegParamsChainId(t.reg_params)` in `SpecieTxView::chain_id` alongside v2 locks, plus `Σ release_fee(gross_j, height)` for the coinbase reward check.
     - As `validate_block` iterates `txs` strictly in block order, maintain a local `block_registered` set: valid v3 txs add `tx.chain_id` (rejecting duplicates against parent `registry` or `block_registered`), and v2 locks check `parent_registry.contains(tx.chain_id) || block_registered.count(tx.chain_id)`.
     - Result: `[REGISTER(C), LOCK(C)]` passes, while `[LOCK(C), REGISTER(C)]` fails `BridgeLockUnregisteredChain` (ordinal 26).
   - **Step C — Unified sequential bridge connect (`BridgeState::ApplyBlock(bb, fee_burned, height, verifier, require_verify)`):**
     - Release verification runs inside `ApplyBlock`: there is no separate verification pass and no pre-block snapshot.
     - Executes strictly in canonical block order under one checkpoint:
       1. For each `tx` in `bb.txs`:
          - v3 `BRIDGE_REGISTER`: `CheckRegistration` → `RegisterChain(cid, anchor_genesis)` and `m_reg_words[cid] = t.reg_params` (making `RegWordsFor(cid)` and `AnchorFor(cid)` immediately available to subsequent ops in the same block).
          - v2 `BRIDGE_LOCK`: `CreditReserve(t.chain_id, t.a_lock)` (rejects `NotRegistered` if `t.chain_id` is not registered yet).
       2. For each batch witness `r in 0..bb.batch_witnesses.size()` covering its contiguous slice of `b_cnt_r` placed 156-byte release records (at `height > AGG_LAG`):
          - Validate all `b_cnt_r` releases share `cid`.
          - **Distinguish unregistered chain vs. missing local registration metadata:** check `IsRegistered(cid)` FIRST. If `!IsRegistered(cid)` ⇒ genuine consensus reject `ApplyError::NotRegistered` (`VALUE_FAIL`). If `IsRegistered(cid)` is `true`, look up live `RegWordsFor(cid)` and `AnchorFor(cid)` on `this` (seeing both prior-block and same-block registrations); if either is missing despite `IsRegistered(cid) == true`, return **`ApplyError::LocalStateMissing` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE`** (a local state fault, which never condemns a valid block).
          - **`BridgeState::ProjectionScratch()` MUST copy `m_reg_words`** alongside `m_registry` and `m_nullifier` so template projection calling `ApplyBlock` on a scratch state has full access to prior-block registrations' `(vk_commit, burn_contract)`.
          - If `verifier` is installed: call `specie_accept_batch_release_stateless` on the actual placed 156-byte records (`rc < 0` ⇒ `ApplyError::VerifierUnavailable` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE` on required-verify net; `rc > 0` ⇒ consensus reject `BadReleaseProof`). If `!verifier && require_verify` ⇒ `VerifierUnavailable`.
          - Validate each release's `CheckRelease(height, gross)`, debit `m_registry` sequentially (`balance[cid] >= gross`), and insert `(cid, nf)` into `m_nullifier` sequentially (enforcing intra-block nullifier uniqueness).
       3. Compute `m_bridge->BridgeRoot(bd)` and require equality with `expected_bridge_root48`.
     - On ANY failure in Step C or later in `Commit` (e.g., `stateRoot`/`ringRoot` mismatch, DB write error), `BridgeUnwindGuard` rolls back the entire block's `REGISTER`, `LOCK`, and `RELEASE` mutations atomically. `DisconnectBlock` rewinds all `K` sequential updates in exact reverse order.
3. **Fee and wire rules:**
   - A `BRIDGE_LOCK` (`txVersion = 2`) requires `change >= FLOOR (21_000)`.
   - Releases: the wire release record carries `u64 gross <= MAX_RELEASE_AMOUNT`; derive `release_fee(gross, h)` and `net = gross - release_fee(gross, h) >= FLOOR`; op-4 execution leaf (`exec_root.hpp`) carries `[4, tx_index, idx_lo, idx_hi, gross_lo, gross_hi, 0^6]`; coinbase total `emission(h) + Σ sec_fee + Σ release_fee` supports up to `MAXCB * A_MAX` split across `1..=MAXCB` outputs.
   - Body format: `DeserializeBlockBody` (`transaction.cpp`) parses `1..=MAX_RELEASE_BATCHES (4)` `WireBatchWitness` records whose `Σ b_cnt == n_releases` (`<= 32`); `ComputePayloadRoot` (`payload_root.cpp`) hashes `encode(WireBatchWitness)` for each release covered by that batch (see [BLOCK-BODY-WIRE-FORMAT.md](BLOCK-BODY-WIRE-FORMAT.md)).
   - `block_load` counts `n_releases`, as `state_machine.rs` does.
4. **Sequential witness emitter (`witness_emitter.cpp`):**
   - Emit canonical `bridge_flag = 0` (`K = 0`), `bridge_flag = 1` (`K = 1`), or `bridge_flag = 2` (`count(u8) ∈ 2..=32` followed by `count` sequential `op_tag ‖ bridge_witness` entries), stepping a working `BridgeState` copy after each op so witness `i` authenticates against entering intermediate roots `(R_i, N_i)` ([FOLD-PRODUCER-STATE-MACHINE.md](FOLD-PRODUCER-STATE-MACHINE.md) §7c–§7d).

### 6.2 Batch-witness storage

- **Witnesses are not pruned:** full block bodies — including the complete `WireBatchWitness` section (`~1.1 MB` typical for `M = 4` at `~280 KB`/witness; `~9.0 MiB` worst-case at `4 × 2,359,544 B`) — MUST be retained on disk alongside ordinary transactions.
- Because `specied` has no bounded reorg-depth cap yet, keeping full bodies intact guarantees that any arbitrarily deep reorg can disconnect and later reconnect a release-bearing block (and re-run native `specie_accept_batch_release_stateless` + `specie-proverd` folding) without needing a witness re-fetch protocol.
- Because `payloadRoot` (`def:releaseleaf`) already commits to `SHA256(encode(WireBatchWitness))`, batch witnesses remain **structurally prunable** in a later storage change once anchored finality / a reorg-depth cap is specified, with zero consensus or wire changes.

### 6.3 Mempool ranking and miner template assembly

1. **Ordinary transaction mempool:**
   - Rank v1 spend, v2 lock, and v3 register transactions in descending order of **`sec_fee / tx_load`** using exact integer cross-multiplication (`sec_fee_a * tx_load_b > sec_fee_b * tx_load_a` in `u128`), breaking ties FIFO.
   - `tx_load = max(n_inputs, ceil((n_inputs + n_outputs + is_bridge_tx) / SEG_PER_SIG_EQUIV))` (`≥ 1`).
2. **Template assembly (`node_context.cpp`):**
   - Select ordinary v1 transactions and v2/v3 bridge transactions under `MAX_PAYLOAD`, `TOP_SIG_CLASS (512)`, and `n_v2 + n_v3 <= MAX_BRIDGE_PROOFS (32)`.
   - Order all selected v1 transactions BEFORE all selected v2/v3 transactions so `NoTxAfterBridgeOp` (`rule:bridgeposition`) holds. Within the v2/v3 suffix, order all v3 `BRIDGE_REGISTER` transactions before v2 `BRIDGE_LOCK` transactions (`v1 → v3 → v2 → releases`) so a same-block registration always precedes any lock targeting that chain.
   - Clone tip `BridgeState` and step through the ordered v3/v2 suffix sequentially, dropping any v3 registration that duplicates an already-registered chain or any v2 lock whose `chain_id` is not registered in the running working `BridgeState` (so template assembly can never mint a connect-invalid block).
   - If `h > AGG_LAG`, iterate candidate `ReleaseBatch`es from the release mempool (all pairwise nullifier-disjoint per §5.2) in descending order of `total_fee` (computed at template height `h`) and greedily pack up to **`M = MAX_RELEASE_BATCHES (4)`** batches (tracking `n_rel = Σ b_cnt`, the total number of release records already packed across previously accepted batches) such that:
     1. `n_v2 + n_v3 + n_rel + batch.b_cnt <= MAX_BRIDGE_PROOFS (32)`;
     2. every item passes `release_net(h, gross_j)`;
     3. no `(chain_id, nf_j)` is spent in running `BridgeState`;
     4. `Σ gross_j <= running_balance[chain_id]`;
     5. serialized body size with the batch's release records and `WireBatchWitness` stays `<= MAX_PAYLOAD` and `block_capacity_load <= TOP_SIG_CLASS (512)`.
   - Commit each accepted batch's debits and nullifiers into the working `BridgeState`, assign `idx_j` via `AssignPlacement`, and assemble `1..=MAXCB` coinbase outputs totaling `emission(h) + Σ sec_fee + Σ release_fee`.

---

## 7. JSON-RPC Interface (`node/src/rpc/node_rpc.cpp`)

| RPC | Networks | Mutates? | Specification |
|---|---|---|---|
| `getbridgeeligibility <chain_id> [nf_array]` | **All (incl. mainnet)** | Read-only | Atomic tip-identified eligibility query (optional `nf_array` of up to `256` 96-hex nullifiers; `O(1)` hash lookup per `nf`). Returns `{ "chain", "tip_hash", "tip_height", "finality_floor", "next_height", "release_height_eligible", "registered", "vk_commit", "burn_contract", "anchor", "balance", "release_fee_bps", "nullifiers_spent": [bool, ...] }`, where `"chain"` is `"main" | "test" | "regtest"`, `finality_floor` is the Bitcoin-anchored finality floor height (`0` when unanchored), `release_height_eligible = (next_height > AGG_LAG)` (i.e., `tip_height + 1 > 6`, per `rule:releaseheight`), and `release_fee_bps = 2 * sec_fee_bps(next_height)` (`8..=40` bps matching `state_machine::release_fee_bps`). Single source of truth for `specie-relayer` on mainnet, testnet, and regtest. |
| `sendreleasebatch <hex>` | **All (incl. mainnet)** | Yes | **Idempotent:** if `batch_id` is already in the release mempool, returns `{ "batch_id", "b_cnt", "chain_id", "total_gross", "total_fee", "already_in_pool": true }` without error. If `batch_id` is already in `pending_verify`, awaits the in-flight result (up to `5 s`, else throws transient `busy` error). If the dedicated `4`-slot RPC verify queue is full (`rpc_verify_queue.size() >= 4`), immediately throws a transient structured RPC error (`stage: "queue_full"`, retryable) without blocking. Otherwise runs §4.2 (bypassing peer FRI buckets), admits to pool, announces `INV(MSG_RELEASE_BATCH, batch_id)` to `NODE_RELEASE_RELAY` peers, and returns `{ ..., "already_in_pool": false }`. Throws structured RPC error (`stage`, `abi_rc`, `tip_hash`) on reject. |
| `verifyreleasebatch <hex>` | **All (incl. mainnet)** | Read-only | Dry-runs §4.2 (including §2.1 `idx = 0` ABI adapter) against current tip without mutating pool or relaying. Returns `{ "valid", "stage", "abi_rc", "verdict", "batch_id", "chain_id", "tip_hash", "height", "total_gross", "total_fee", "items": [{ "gross", "fee", "net", "dest", "nf" }] }`. |
| `getreleasemempool` | **All (incl. mainnet)** | Read-only | Returns `{ "tip_hash", "size", "max_size", "bytes", "batches": [{ "batch_id", "chain_id", "b_cnt", "total_gross", "total_fee", "time" }] }`. |
| `getbridgemembership <blockhash>` | **All (incl. mainnet)** | Read-only | Returns all `0..=32` bridge leaves in canonical block order (with full `bridgeRoot` self-check); op-4 entries include `chain_id`, `gross`, `release_fee`, `net`, `dest_owner`, `nf`, `slot`, and the op-4 execution leaf (limbs 4–5 = `gross`). |
| `getbridgeregistration <chain_id>` | **All (incl. mainnet)** | Read-only | Enabled on all networks; returns `{ "tip_hash", "tip_height", "registered", "vk_commit", "burn_contract", "anchor", "balance" }`. |
| `stagerelease` / `clearstagedreleases` / `verifyrelease` | Non-mainnet | — | Single-release test helpers, refused on mainnet. Clients and `specie-relayer` use `sendreleasebatch`, `verifyreleasebatch` and `getbridgeeligibility`. |

---

## 8. Permissionless Bridge-IN Relayer Daemon (`relayer/`)

The relayer is **level-triggered and chain-history-stateless** with respect to Specie: it maintains NO Specie block cursor, NO block-hash locator, and NO fork-reconciliation logic. On every tick it asks `specied` one question — *"which of my active burns are currently unspent on the active tip?"* — via `getbridgeeligibility`.

1. **Workspace placement & isolation:**
   - Lives in a standalone top-level Rust crate **`relayer/`** (`relayer/Cargo.toml` + `relayer/Cargo.lock`, binary `specie-relayer`), sibling to `node/`, `wallet/`, and `prover/`.
   - Depends on `../prover/fold/specie-fold` and `../prover/validity` as read-only path dependencies (mirroring `prover/fold/Cargo.toml`'s `[patch."https://github.com/telosnetwork/Plonky3.git"]` table with one explicit path entry per vendored Plonky3 crate under `../prover/validity/vendor/plonky3/`) while leaving the `verifier-profile.json`-pinned `prover/` tree completely untouched.
   - Communicates with one or more `specied` full nodes using **only three mainnet-available JSON-RPCs**: `getbridgeeligibility`, `getreleasemempool`, and `sendreleasebatch` (plus optional `verifyreleasebatch` for diagnostics).
2. **Per-chain `ChainProofBackend` trait & source-chain adapter seam:**
   - The relayer core is **prover-agnostic**: every registered spend layer plugs in a `ChainProofBackend`:
     ```rust
     pub struct BurnRecord {
         pub chain_id: Word12,
         pub burn_id: Word12,               // derives nf = h2(chain_id, burn_id)
         pub gross: u64,
         pub dest_owner: Word12,
         pub source_proof_witness: Vec<u8>, // opaque chain-specific inclusion proof against anchor
     }
     pub enum BackendError {
         /// One or more submitted burns have permanently invalid `source_proof_witness`
         /// evidence against `anchor`. `bad_nfs` MUST be non-empty and MUST be a subset
         /// of the submitted batch's derived nullifiers.
         InvalidBurnWitness { bad_nfs: Vec<Word12>, reason: String },
         /// Transient prover / I/O / configuration failure; do NOT drop any burn.
         Transient(String),
     }
     pub trait ChainProofBackend {
         fn chain_id(&self) -> Word12;
         /// Verify every `b.chain_id == self.chain_id()` and verify `source_proof_witness`
         /// for every burn against `(anchor, burn_contract)`, prove the chain's registered
         /// translator circuit (in-process or external prover), and return a 57-PI
         /// envelope-conformant `ProvedBatch { proof_bytes, vk_bytes, param_words }` with
         /// `vk_commit(vk_bytes) == *reg_vk_commit` and `param_words[0] == *burn_contract`.
         /// If any burn has a mismatched `chain_id` or permanently invalid source evidence,
         /// MUST return `Err(BackendError::InvalidBurnWitness { bad_nfs, reason })` naming
         /// every offending nullifier so unrelated valid burns are not blocked.
         fn prove_batch(
             &self,
             anchor: &Word12,
             burn_contract: &Word12,
             reg_vk_commit: &Word12,
             burns: &[BurnRecord],
         ) -> Result<ProvedBatch, BackendError>;
     }
     ```
   - **Production external chains** supply a real `ChainProofBackend` verifying source-chain consensus/receipt inclusion against `(anchor, burn_contract)` under their registered translator VK (`P_3`).
   - **`MockChainBackend` (test/regtest ONLY):** wraps `wrap_real_batch_burn_cached` (`BatchBurnAttestAir`) strictly for regtest/automated e2e testing. `specie-relayer` takes an explicit `--network=<main|test|regtest>` flag (default `main`) and cross-checks `getbridgeeligibility.chain`; `MockChainBackend` MUST refuse to initialize if `--network=main` OR if `getbridgeeligibility.chain == "main"`, OR if `reg_vk_commit` does not match the mock translator VK. It MUST validate a structured mock-inclusion witness (`source_proof_witness` authenticating `(chain_id, anchor, burn_contract, burn_id, gross, dest_owner)`) for every burn before invoking `wrap_real_batch_burn_cached`, returning `BackendError::InvalidBurnWitness { bad_nfs, .. }` naming every burn with fabricated/tampered evidence (including a mismatched `burn_contract`).
   - Pluggable burn-ingestion seam accepts `BurnRecord`s via a watched JSONL/directory spool or local ingest endpoint.
3. **Minimal crash-safe persistent journal:**
   - Atomic JSON/journal file storing ONLY two maps (zero Specie block hashes or cursors):
     - **`burns: Map<(chain_id, nf), JournalBurn>`** where `JournalBurn = { record: BurnRecord, ingested_unix: u64, first_seen_spent_unix: Option<u64>, first_seen_spent_height: Option<i64> }`. Retains the original `BurnRecord` (including `source_proof_witness`) until both (a) `first_seen_spent_unix` has stayed continuously `Some(t)` for `>= --retention-secs` (default `86_400 s` = 24 h), guarded against pre-epoch clocks and forward wall-clock jumps via a monotonic process clock, and (b) either `finality_floor > 0 && first_seen_spent_height <= finality_floor` (anchored-final) or `tip_height - first_seen_spent_height >= --retention-blocks` (default `144`), at which point the burn is logged and garbage-collected. **`--retention-secs` and `--retention-blocks` bound operational automatic reorg recovery**: automatic recovery holds while the `BurnRecord` is retained; recovery from a deeper unanchored reorg after deletion requires re-ingesting the burn from the source-chain adapter. On ingest of `(chain_id, nf)`: insert if absent; if already present with `first_seen_spent_unix == None`, `first_seen_spent_height == None`, not a member of `cached_batch[chain_id]`, and different `BurnRecord` contents (e.g., corrected `source_proof_witness`), replace `record` in place while preserving `ingested_unix`; otherwise deduplicate as a no-op.
     - **`cached_batch: Map<chain_id, CachedBatch>`** (at most one cached proved batch per chain) where `CachedBatch = { batch_id, raw_batch_bytes, proved_anchor, member_nfs, last_broadcast_unix }`.
4. **Level-triggered reconciliation loop (runs on startup and every `--poll-interval-ms`, default `2000 ms`):**
   For each configured `chain_id` with non-empty `burns`:
   1. **Query live tip eligibility:** Call `getbridgeeligibility(chain_id, all_active_nfs)` (if `all_active_nfs.len() > 256`, chunk in slices of `256` and require identical `tip_hash` across chunks; on any RPC error or chunk `tip_hash` mismatch, abort this tick without mutating the journal and retry on the next tick).
   2. **Update spent timestamps & partition:** For each burn `j`:
      - If `nullifiers_spent[j] == true`: record `first_seen_spent_height` (if unset) and `first_seen_spent_unix` (when wall clock is non-zero and sane; forward wall-clock jumps relative to the monotonic clock shift spent timestamps forward). Garbage-collect and log once `now - t >= --retention-secs` AND (`(finality_floor > 0 && first_seen_spent_height <= finality_floor)` OR `tip_height - first_seen_spent_height >= --retention-blocks`).
      - If `nullifiers_spent[j] == false`: reset `first_seen_spent_unix = None` and `first_seen_spent_height = None` (automatically recovers from any reorg within the operational retention period — including shorter heavier chains, partial rival-block disconnects, and RPC failover to a replacement node) and add burn `j` to `unspent`.
   3. **Fast-path rebroadcast of still-valid cached batch (zero re-proving):**
      - If `cached_batch[chain_id]` exists AND **all** of its `member_nfs` are in `unspent` AND `registered && release_height_eligible && anchor == proved_anchor && Σ gross <= balance` AND every member passes `release_net(next_height, gross)`:
        - Call `getreleasemempool`. If `batch_id` is absent (e.g., node restart or pool eviction) and either this is startup or `now - last_broadcast_unix >= --rebroadcast-interval-secs` (default `60 s`): re-submit the identical `raw_batch_bytes` via idempotent `sendreleasebatch` and update `last_broadcast_unix`.
        - **End this tick for `chain_id`.** With one `cached_batch` entry per chain, any additional unbatched `unspent` burns (e.g., a 33rd burn arriving while 32 burns are already proved and cached) wait until `cached_batch[chain_id]` is mined or invalidated, guaranteeing an already-proved eligible batch is never re-proved on subsequent polls.
      - Else if `cached_batch[chain_id]` exists and **at least one** of its `member_nfs` is now `spent` (either fully mined or partially mined by a rival) OR `anchor != proved_anchor`:
        - Clear `cached_batch[chain_id]` (noting `partial_rival_remainder = true` if some `member_nfs` remain in `unspent`).
   4. **Batch & prove unspent burns:**
      - If `!registered || !release_height_eligible || unspent.is_empty()`, stop for this tick.
      - Loop (bounded by `unspent.len()`):
        - Select up to `MAX_BRIDGE_PROOFS (32)` burns from `unspent` (oldest `ingested_unix` first) that pass `release_net(next_height, gross)` and fit `Σ gross <= balance`.
        - Check flush triggers — proceed to `prove_batch` only if ANY trigger holds (otherwise stop for this tick):
          1. `selected.len() == 32`;
          2. `partial_rival_remainder == true` and `Σ release_fee(gross, next_height) >= --min-batch-fee` (default `100` base units on `main`/`test`, `0` on `regtest`);
          3. oldest selected burn age `>= --batch-window-secs` (default `120 s`) and `Σ release_fee(gross, next_height) >= --min-batch-fee` (default `100` base units on `main`/`test`, `0` on `regtest`);
          4. `--immediate` solo self-relay mode (`selected.len() >= 1`).
        - Call `ChainProofBackend::prove_batch(&anchor, &burn_contract, &vk_commit, &selected_records)`:
          - On `Ok(proved)`: atomically persist `cached_batch[chain_id]` **before** calling `sendreleasebatch`, then stop for this tick.
          - On `Err(BackendError::InvalidBurnWitness { bad_nfs, reason })`: intersect `bad_nfs` with the nullifiers of `selected`. If the intersection is empty (defensive guard against a buggy backend), treat as `Transient` and abort this tick. Otherwise log `(chain_id, bad_nfs, reason)`, atomically remove those offending `(chain_id, nf)` entries from `burns` (allowing corrected evidence for the same `(chain_id, nf)` to be re-ingested later without extra journal state), remove them from `unspent`, and continue the loop so the remaining valid burns are immediately eligible to be selected and proved.
          - On `Err(BackendError::Transient(msg))`: log and abort this tick without modifying `burns` or `cached_batch`.

---

## 9. Chain-aggregate prover (`specie-proverd`) startup caching

- `specie-proverd` builds or loads its Batched Bridge-Block outer-wrapper `CircuitData` (`Stage 1/2/3`, `pipeline.rs`) **once at startup** (`OnceLock` / durable cache), giving `0 s` per-block setup cost.
- On bridge-free blocks (`PI_BRIDGE_OP_DIGEST == ZERO12`), `FoldCore::fold` skips bridge proving through its conditional bridge socket (`dummy_bridge_block_compressed_proof()`).
- On bridge-bearing blocks (`1..=32` ops, `≤ 4` `Π_meta` batches), `FoldCore::fold` proves in-process with no separate bridge-prover daemon or IPC protocol change.

---

## 10. Design notes

- **Why `relayer/` is top-level (not inside `prover/fold/`):** `docs/spec/verifier-profile.json` hash-pins `prover/fold`, `prover/validity`, and `prover/fold/Cargo.lock`. Keeping `relayer/` as a top-level Rust crate with its own lockfile lets backends reuse Specie's Rust ZK stack directly while the pinned `prover/` tree stays unchanged when the relayer or a chain adapter changes.
- **Why `ChainProofBackend` isolates `BatchBurnAttestAir`:** `BatchBurnAttestAir` (`wrap_real_batch_burn_cached`) is an envelope attestor without source-chain consensus verification. Real spend layers bring their own registered translator VKs (`P_3`); isolating the mock prover behind `MockChainBackend` keeps the mock out of the production path.
- **Why release verification runs inside `BridgeState::ApplyBlock`:** A single block can contain `[REGISTER(C), LOCK(C), RELEASE(C)]`. Running the release verifier inside `ApplyBlock` (after applying `bb.txs` to `m_registry` + `m_reg_words`, under the single existing `BridgeUnwindGuard`) keeps the node in step with `BridgeBlock24Air` with atomic whole-block rollback.
- **Why batch witnesses are kept:** `specied` has no bounded reorg-depth cap yet, so pruning raw `WireBatchWitness` bytes at `coverage - AGG_LAG` would break deep-reorg disconnect/reconnect. `payloadRoot` (`def:releaseleaf`) already keeps witnesses structurally prunable later with zero consensus changes.
- **Why `GETDATA` is paced before download + 1 verifier thread + `MAX_CONFLICTS_PER_NF = 1`:** Checking queue/token capacity *before* sending `GETDATA` avoids downloading `280 KB` just to drop it and guarantees honest `INV` announcements are never stranded under overload. One dedicated verifier thread keeps P2P I/O unblocked without worker-vs-worker races, and strictly-higher-fee replacement (`MAX_CONFLICTS_PER_NF = 1`) keeps all pooled batches pairwise nullifier-disjoint.
- **Why `PiUnbound` (`rc == 5`) and `BelowFloor` (`rc == 7`) are tip-dependent on relay:** Under current static-anchor consensus rules (`rule:staticanchor`), a registered `chain_id` fixes its anchor for its lifetime (a reorg can remove a registration rather than swap its anchor), while `BelowFloor` depends on `release_fee(h)` across halving boundaries. Treating `rc == 5` as a conservative tip-scoped relay reject with no peer penalty avoids false blacklisting on tip/registration races and stays future-proof when anchor advancement activates, while block connect strictly condemns both against the block's authenticated parent/height.
- **Why `specie-relayer` is level-triggered on `getbridgeeligibility` instead of scanning blocks:** `specied`'s live `Nullifier` tree already answers `nullifiers_spent[j]` in `O(1)` at the active tip. Retaining each burn's original `BurnRecord` (including `source_proof_witness`) for an operational retention period (`--retention-secs`, default 24 h; deeper reorgs after deletion require re-ingesting from the source-chain adapter) and checking `getbridgeeligibility` on every tick needs no block cursor, locator or fork reconciliation, and handles reorgs within the retention period (including shorter heavier chains), rival partial inclusion, long outages, and RPC failover to a fresh node with one simple loop.

## 11. Tests

The rules above are pinned by:

- `node/test/unit/tx/release_batch_codec_tests.cpp`: the unplaced wire format, size cap and `batch_id`;
- `node/test/unit/mempool/release_mempool_tests.cpp`: admission, replacement, capacity and tip revalidation;
- `node/test/unit/p2p/release_relay_scheduler_tests.cpp` and `node/test/unit/net/peerman_tests.cpp`:
  paced `GETDATA`, token and queue reservation, timeouts, late replies and `RELBATCH` handling;
- `node/test/unit/node/bridge_k32_connect_tests.cpp`: sequential connect, template packing and reorgs;
- `node/test/unit/node/release_relay_rpc_tests.cpp`: the RPC surface;
- `prover/fold/specie-fold/tests/fold_bridge_k32.rs`: folding blocks with several bridge operations;
- `relayer/tests/relayer_conformance.rs` and `node/test/functional/feature_bridge_in_relayer.py`: the
  relayer daemon end to end, including invalid burn evidence.
