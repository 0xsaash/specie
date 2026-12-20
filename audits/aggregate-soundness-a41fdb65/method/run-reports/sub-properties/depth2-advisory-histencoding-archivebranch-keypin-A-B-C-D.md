# Sub-property Audit Run: depth-2 A-D (advisory coverage, history encoding agreement, archive branch consistency, key-pin enforcement)

**Batch**: `security-properties.md` l.50 (A), l.106 (B), l.107 (C), l.112 (D, internal node; children l.113-116 argued as part of D, not labelled)

Items audited:
- B (Native/in-circuit history encoding agreement): the argument closes. The leaf encoding is the same in all four implementations: 16 little-endian 16-bit groups of the raw BLAKE3 id bytes, placed after `DOM_HIST_LEAF` in a width-24 state with 7 zero limbs, output limbs 0..12. The four are C++ `hist_id_groups`/`hist_leaf_of_groups`, Rust `id_groups`/`leaf_of_groups`, the fold's `id_groups` (from the `c_pow_hash_combiner` words) and `c_hist_leaf`. Node and bag are `htwo(htwo(l,r), [tag,0^11])` in each. The merge puts the older peak on the left in each. The bag is seeded `[BAG, count, 0^10]` and folds in descending order in each. Width-24 constants and layers are textually identical in C++ and Rust, and the circuit takes the Rust constants. The node's archive ids are the same raw bytes as Rust `pow_hash` (`blake3_pow.cpp:PowHash`). No issue filed.
- C (History archive branch consistency): the argument closes. The archive only grows along one captured ancestry, `CBlockIndexAncestry` over a pinned `CBlockIndex*`. `Drive` picks connect or reorg by comparing the leaf at `C-1`, or by walking back to the highest matching leaf. Every mutating path clears `m_ready` before it mutates, and a failure leaves the service degraded. Serving uses `try_to_lock` on the same mutex the whole drive holds. `ServeProofAtTip` refuses any tip whose leaf is not at `count-1`. When an aggregate is held, each served receipt is also re-checked against that tip's verified aggregate. No issue filed.
- D (Key-pin enforcement at verification): the argument closes for every verifier of untrusted proofs:
  - the in-process `FoldVerifier`;
  - the history-receipt path;
  - the prover-daemon `VerifierClient` and the daemon `serve_verify`;
  - the release accept screen (C-ABI stateless).

  Light-serve verifies nothing itself; it forwards to RPC. Key bytes come only from the compiled-in `FOLD_VK*`. Startup checks the `.bin` bytes against the `.json` digest. Cap and digest are checked by `check_cyclic_proof_verifier_data`. PI count and common data are enforced by `validate_proof_with_pis_shape` under the pinned common. The release path uses frozen common data, the 57-PI check, the D_release suffix and a commitment equal to the registered one. Absent key, genesis, network or verifier → `VK_UNAVAILABLE` / `VERIFIER_UNAVAILABLE` / rc 5 / −1, and each of these maps to not-covered, not relayed or not accepted. No issue filed. The known pending rebake is recorded once below.

Items deferred:
- A (Upstream advisory coverage): deferred, for the same reason as every earlier advisory-bearing run.
  - `targets/upstream/` and `targets/specie/deps/` still do not exist (re-checked with `ls /workspace/targets/` and `find / -iname 'ADVISORIES*'`). There is no network.
  - The "each published advisory" half cannot be closed from in-tree evidence, because nothing in the tree lists advisories published after cf7bd91 / 3244adf7 beyond the six that `prover/validity/vendor/PATCHES.md` records.
  - The fourth spot-check (GHSA-m23j) holds; see the argument summary.
  - **A re-dispatch needs**: GHSA/RustSec exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and Telos plonky2_goldibear (or the operator's `ADVISORIES.md`), plus the pristine bases and upstream history after them, under `targets/specie/deps/` or `targets/upstream/`. A should then be dispatched alone, since it shares no context with B-D.

Items skipped:
- (none)

**Sub-leaves identified** (argued individually in this run):
- Inside B:
  - `Leaf group order and byte source agree across the node archive, Rust and circuit`. Closes; see B.1–B.3.
  - `Node/bag tagging and merge orientation agree`. Closes; see B.4.
  - `Width-24 permutation agreement (constants, layer order, output slice) between C++ permute24, Rust perm_block and c_perm24`. Closes by reading; KAT-backed (`conformance/history_accumulator_kats.json` → `check_history_kats.cpp`, `history_accumulator_kat_tests.cpp`, fold `tests/history_gadget.rs`).
  - `Archive index arithmetic agrees with the frontier`. The sibling `(h>>l)^1` and the peak index `start>>k` match the carry-based frontier. Closes.
- Inside C:
  - `Single-ancestry invariant of the archive`: leaves 0..count−1 are always the header ancestry of one block. Closes, by induction over `Recover` / `Drive`.
  - `No serve while mutating or degraded`. Closes.
  - `Served tip ↔ archive prefix binding`. Closes.
- Inside D:
  - `Key bytes source`. Closes.
  - `Proof VD tail and cap equal to the pin`. Closes.
  - `PI count from pinned common`. Closes.
  - `Daemon key-instance identity`. Closes.
  - `Release envelope pinning`. Closes for the stateless node path. The fold's self-cert path omits the registered-commitment comparison by design; see the D note.
  - `Absent-pin fail-closed mapping`. Closes.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first half), SECURITY-ISSUE-TEMPLATE; `security-properties.md` (full); `context/specie/TARGET.md`; `missing.md`.
- Prior run logs: `depth2-advisory-histanchor-receipt-persisted-A-B-C-D.md` (full); `depth1-forks-intarith-vkpin-prodbuild-A-B-C-D.md` and `depth4-advisory-height-carryforward-keypin-A-B-C-D.md` (pin and advisory sections).
- failure-modes.md: l.135 (width-24 Poseidon2 divergence), l.166, l.169, l.179, l.284-298 (history), l.382, l.408, l.411, l.453, l.465.
- spec-statements.md: `#hist-leaf-node-bag-def`, `#hist-frontier-append-def`, `#hist-append-rule`, `#hist-receipt-verification`, `#rr-history-archive-authenticated`, the aggregate PI layout (l.321) and the external-verifier rule (l.201).
- code-locations.md: the history entries (l.39-49, 157-179, 504, 539-560, 608-649, 679, 763-766, 895-909, 956-979, 1104-1149), the VK/pin entries (l.11-37, 55-65, 89-93, 485-505, 757-777, 813-816, 871-888, 985-1024, 1047) and the init/verdict entries.
- Code read:
  - C++ consensus: `node/consensus/history_w24.hpp` (full); `poseidon2_w24.hpp` (1-260).
  - C++ node: `node/src/node/history_archive.hpp`, `history_accumulator.hpp`, `history_service.hpp`, `history_worker.hpp` (all full).
  - `node_context.cpp`: 535-580, 760-860, 1138-1175, 4180-4300, 4360-4410, 4500-4600, 4640-4720, 4725-4790, 5190-5335.
  - `rpc/node_rpc.cpp` `gethistoryproof` (3311-3431); `rpc/light_serve.cpp` (grep).
  - `node/src/consensus/fold/` `aggregate_verifier.hpp`, `aggregate_verifier_fold.cpp`, `fold_vk.hpp`, `release_verifier_fold.cpp` (all full); `prover_client.cpp` (380-420, 600-640, 720-880).
  - `chainstate/blake3_pow.cpp` `PowHash`; `chainstate/block.cpp` (1-60); `chainstate/bridge_state.cpp` (660-720); `p2p/net_processing.cpp` (3380-3430).
  - `node/init.cpp` (355-375, 400-535).
  - Rust validity: `prover/validity/src/history_w24.rs` (1-200); `poseidon2_w24.rs` (1-220); `header.rs` `pow_hash`.
  - Rust fold: `prover/fold/specie-fold/src/gadgets.rs` (91-118, 420-480, 560-682); `canonicity.rs` (440-482, 1025-1125).
  - Rust fold: `abi.rs` (60-300, 660-800); `server.rs` (55-60, 118-175, 265-320, 350-400); `screen.rs` (1-200); `vk.rs` (14-245); `pipeline.rs` (185-187, 1115-1151).
  - Vendored plonky2: `plonk/verifier.rs` (1-80), `plonk/validate_shape.rs` (grep l.23), `recursion/cyclic_recursion.rs` (211-232).
  - Vendored Plonky3: `fri/src/verifier.rs` (30-160).
  - Build and pins: `cmake/gen_fold_vk.py`, `cmake/GeneratedHeaders.cmake` (grep), `conformance/mainnet/fold_vk.json`, `docs/spec/verifier-profile.json` (1-12, 70-95).

## Argument summary

### B: Native/in-circuit history encoding agreement

**Claim (strongest reading).** For every block id, these must produce the same 12-limb leaf:
- the node's `HistoryArchive` (the source of served receipt paths and of the checkpoint-gate root);
- the C++ `HistFrontier`;
- the Rust `history_w24` (the receipt verifier inside `specie_verify_history_receipt`);
- the fold's in-circuit `c_hist_leaf` / `c_hist_append` / `c_hist_root`.

Every node and bag hash, the merge orientation and the root seed must also agree, so that a peak the archive derives is bit-identical to the `hist_peaks_latest` the aggregate exposes. Adversary: a prover choosing header bytes, or anyone presenting receipts. A divergence would let a path valid in one encoding authenticate a different header in another, or make honest receipts fail.

1. **Byte source of the id.**
   - The node archive is fed by `CBlockIndexAncestry::IdAt` → `GetBlockHash().begin()` (node_context.cpp:4738-4747). The block hash is `specie::crypto::PowHash`, which finalises BLAKE3 directly into `uint256::begin()` (`blake3_pow.cpp:84-108`, `chainstate/block.cpp:33-37`). So the archive sees the raw BLAKE3 output bytes.
   - Rust `Header::pow_hash` returns the same `blake3_256(pre)` bytes over the same preimage: `DOM_POW_OUTER` BE ‖ `PREFIX_LEN` LE ‖ `ser[..PREFIX_LEN]` ‖ digest (`header.rs:198-207`).
   - The tip-side ABI and the receipt's claim id both go through Rust `pow_hash`. The node's genesis id goes through `GetBlockHash`. Both are compared to the same in-circuit groups at `abi.rs:144-151`, so any byte-order divergence between the two would already break every aggregate verification. That is a liveness-visible tie, not a silent one.
2. **Group order.**
   - C++ `hist_id_groups`: `g[g] = id[2g] | id[2g+1]<<8` (`history_w24.hpp:22-25`).
   - Rust `id_groups` (`history_w24.rs:30-33`) and `pipeline::id_groups_kb` (`pipeline.rs:185-187`) use the identical formula.
   - In-circuit (`canonicity.rs:446-448`): `id_groups[g] = le_sum(out[g/2][16(g%2)..16(g%2)+16])`, where `out` is the BLAKE3 output as 8 LE u32 words of bits. Group g is the low (even g) or high (odd g) half of word g/2, which is bytes 4⌊g/2⌋+2(g%2) and the byte after it, i.e. bytes 2g and 2g+1, little-endian.
   - The same bit indexing (`out[w][8k + bit]` = bit of byte 4w+k) is what the PoW target comparison uses at `canonicity.rs:452-455`.
   - This matches spec `#hist-leaf-node-bag-def` ("bytes 2g, 2g+1").
3. **Leaf permutation input and output.**
   - C++: `st = [DOM_HIST_LEAF, g0..g15, 0^7]`, `permute24`, `out = st[0..12]`.
   - Rust: `input[0] = DOM, input[1..17] = groups`, the rest zero, `perm_block(..).1` = `state[..12]`.
   - Circuit: `c_hist_leaf` builds the same 24-vector (`gadgets.rs:630-635`), and `c_perm24` returns `st[0..12]` (`gadgets.rs:91-118`).
   - The tags are identical constants: C++ `0x484C4546/0x484E4F44/0x48424147`, Rust `hash.rs:117-119`, and the circuit takes the Rust constants.
4. **Node, bag and merge.**
   - `node(l,r) = h2(h2(l,r), [NODE,0^11])` and `bag(p,a) = h2(h2(p,a), [BAG,0^11])` in C++ `hist_tagged2`, Rust `node`/`bag_step` and circuit `c_hist_node`/`c_hist_bag_step`. `h2` = the first 12 limbs of P24(a‖b) in all three: C++ `hash_two_n12`, Rust `hash_two_n12`, circuit `c_cat24` + `c_perm24`.
   - Merge orientation: every implementation puts the existing (older) peak on the left:
     - C++ `HistFrontier::append`: `hist_node(peaks[i], carry)`;
     - `HistoryArchive::Append`: `hist_node(levels[lv][len-2], levels[lv][len-1])`;
     - Rust `append`: `node(peaks[i], carry_val)`;
     - circuit `c_hist_append`: `c_hist_node(peaks_in[i], &carry_val)`.
   - Receipt orientation: bit l of `h − start` = 0 → `node(cur, sib)`, identically in C++ and Rust `verify_leaf_at`. The archive's absolute sibling index `(h>>l)^1` equals the relative one, because `start` is a multiple of 2^k (descending occupied sizes). Its peak index `start>>k` is the same node the carry recurrence leaves in slot k.
5. **Root and count.** Seed `[DOM_HIST_BAG, count, 0^10]`, then descending occupied slots:
   - C++ `root()` uses `(uint32_t)count`;
   - Rust uses `from_canonical_u64(count)`, with count ≤ 2^24−1 < p;
   - the circuit uses `acc[1] = count` and `select(count_bits[i], step, acc)`.

   The only in-circuit use is the anchor (count = 1, `one_bits`), and native `Frontier::genesis(..).root()` gives the same value (`abi.rs:186-190`).
6. **Permutation.**
   - Round constants: `RC_BEG24`/`RC_END24`/`RC_PART24`, `SUM_COEFF24` and `DIAG24` in C++ match Rust `EXT24[0..4]`/`EXT24[4..8]`/`INT24`/`INTERNAL_SUM_COEFF24`/`INTERNAL_DIAG24`. I read them side by side; every value I compared matches.
   - Round structure is identical: initial external layer; 4 full rounds of (add, cube, external); 23 partial rounds of (add, cube on s0, internal); 4 full rounds.
   - The circuit's `c_perm24` follows the same structure using `Consts24::frozen()`.
   - The C++ `apply_mat4` is shared with width-16 and is outside this read. Width-24 is also the header-PoW and state-root hash, so a divergence would break block validity and the header KATs long before history.
7. **Capacity bounds.** `HistoryArchive::Append` refuses `count > HIST_MAX_HEIGHT`, which is the same as Rust `append` and C++ `HistFrontier::append`. The circuit's height gate bounds `h ≤ 2^24−2`. These agree.

Failure-mode cross-check: l.291 (leaf encoding / merge order disagreement), l.290 (domain separation / count binding) and l.135 (width-24 divergence): none applies. The end-to-end tie is that served receipts are re-verified by the Rust verifier against aggregate peaks (`gethistoryproof` → `VerifyHistoryReceiptForTip`), so an archive/circuit drift shows up as rc 9, not as an accepted false receipt.

**Conclusion.** The argument closes.
- **Confirming test:** a test that builds an N-step aggregate (regtest KAT chain), builds `HistoryArchive` from the same ids in C++, and calls `specie_verify_history_receipt` for every h < N with the C++ paths; expect rc 0 for all of them.
- **Fault injection:** swap the two bytes in `hist_id_groups`, or swap `l`/`r` in `HistoryArchive::Append`; expect rc 9 on every non-peak h. The KATs and `history_gadget.rs` already cover Rust↔C++ and Rust↔circuit pairwise.

### C: History archive branch consistency

**Claim.** Any archive state used to build a receipt served against tip T must have leaves 0..count−1 equal to leaf(id) of T's ancestors at heights 0..count−1. This must hold after any interleaving of connect, disconnect, reorg, restart and concurrent RPC, and no receipt may be built from a state in mid-update. Adversary: a peer controlling the order and timing of blocks and reorgs, and concurrent RPC callers.

1. **Captured ancestry.**
   - Every mutation runs inside `HistoryService::Drive` on the worker thread. It is the only production mutator: grep for `m_history->` finds only `Drive`, `ServeProofAtTip` and `RootAtCount`.
   - It runs against one `CBlockIndexAncestry` built from `m_history_target`. That is a `CBlockIndex*` captured under `m_history_cap_mtx` and published by `NotifyHistory`, which is called under `cs_main` with the active tip.
   - `IdAt(h) = tip->GetAncestor(h)->GetBlockHash()`. `pprev`/`pskip` are immutable once inserted, so the ancestry is a single fixed chain for the whole drive (invariant (1) in the `history_service.hpp` header).
2. **Single-ancestry invariant (induction).** Base: `Recover` rebuilds `auth` from leaf 0 of the captured ancestry and installs it only on success (`history_accumulator.hpp:43-75`). Step:
   - `Drive` takes the connect branch only if `ExtendsCompletedLocked`, i.e. archive leaf C−1 == leaf(target.IdAt(C−1)). Collision resistance of `hist_leaf`, plus the fact that a block id commits to its parent, makes target's ancestors 0..C−1 equal to the archive's leaves. `OnConnect` then appends `IdAt(C..T)`.
   - Otherwise `FindForkLocked` returns the highest h ≤ min(C,T) with a matching leaf h−1 (or 0). By the same argument, the prefix 0..h−1 is shared. `OnReorg(h)` truncates to h (`TruncateTo` keeps `h>>l` per level) and appends `IdAt(h..T)`.

   In every case the resulting leaves are exactly the target's ancestry.
3. **No serve mid-update.**
   - `OnConnect`/`OnReorg`/`Recover` set `m_ready = false` before the first mutation.
   - Every early return after that leaves `m_ready` false. `RunDriveLocked` then marks the service `m_degraded`.
   - The read-only early returns (`ReadRange` failure, `target < prev_count`, no root) happen before any mutation.
   - Exceptions also set `m_degraded`.
   - `ServeProof*` and `RootAtCount` take `m_mtx` with `try_to_lock`. `Drive` holds `m_mtx` across the whole drive, including persistence. A degraded or tip-less service serves nothing.
   - The next drive from a degraded state is a full `Recover` (`Drive`: `!m_has_tip || m_degraded`).
4. **Tip binding.**
   - `m_tip_id` is the id captured before mutation and published only on success. The archive count after success is `anc.Count()`.
   - `ServeProofAtTip(h, count, T)` requires `LeafAt(count−1) == hist_leaf(T)`. With (2), this forces leaves 0..count−1 = T's ancestry. That holds whether T is the archive tip or an ancestor of it, and a T on another branch is refused.
   - The claim header is then read from `tip->GetAncestor(h)` in the block index, not from the archive. When an aggregate is held for T, the receipt is verified end to end against that aggregate's frontier (`VerifyHistoryReceiptForTip`, which reads the aggregate keyed by T and re-verifies it in full).
5. **Disconnect, reorg and lag.**
   - Notifications collapse into a single pending flag, so the archive may lag the active tip. A lagging archive is still a correct ancestry of *its* tip.
   - A request for a newer tip fails the leaf check (refused). A request for a reorged-out tip that the archive still holds yields a receipt that is true relative to that tip, and the aggregate check applies.
   - Whether serving a no-longer-active tip is acceptable belongs to l.143 (Light-serving verification) and l.153; it was noted by the previous history run and is not re-argued here.
6. **Restart.** `Recover` never installs store-loaded nodes (argued in the previous run, l.105). The worker drives nothing until the first post-reconciliation `NotifyHistory` (`DriveHistoryOnce` returns early on a null target).
7. **Checkpoint-gate consumer.** `FrontierRootOfAncestry` uses `RootAtCount(H+1, id(target))`, which carries the same leaf binding. On a busy or degraded service it falls back to a full header replay into a fresh `HistoryArchive`. Both are header-ancestry derived.

Failure-mode cross-check:
- l.298 (archive updated from another ancestry, or served while partially updated): excluded by steps 1-3.
- l.453 (workers read archive state mid-mutation): excluded by the `m_mtx` try-lock.
- l.465 (worker before reconciliation): excluded by step 6.

**Conclusion.** The argument closes. Fragility (not filed): continuity of the appended range is checked only in `HistoryService::Drive`. The public `HistoryService::OnConnect(anc)` / `OnReorg(anc, fork)` and `HistoryAccumulator::OnConnect` append whatever range the ancestry yields, without checking that `IdAt(prev_count−1)` matches the archive's last leaf. Only tests call them today. A future production caller with a mismatched ancestry would produce a mixed-branch archive whose receipts are caught only when an aggregate is held (rc 9). With `agg_available=false` they would be served unchecked. Tests to confirm the current state:
1. **Mid-drive serve:** use `SetDriveMidHookForTest` during an `OnReorg` to call `ServeProofAtTip`; expect nullopt.
2. **Reorg window:** archive at A-tip; switch the active chain to B without driving; request explicit B tip → refused; drive; then request the old A tip → refused.
3. **Fault injection:** call `HistoryService::OnConnect` with a sibling-branch ancestry, then `gethistoryproof` with an aggregate held; expect rc 9.

### D: Key-pin enforcement at verification

**Claim.** For each verifier that accepts proofs from untrusted parties, the key bytes it verifies under must be the pinned bytes, and so must the circuit digest and constants/sigmas cap the proof claims (the cyclic VD tail), the common data (gates, FRI config, PI count) and the PI count it enforces. When the key, genesis or network pin is missing, or the verifier is missing, the verdict must not be accept, covered, relayed or stored.

1. **In-process aggregate verifier.**
   - `FoldVerifier::Verify` (`aggregate_verifier_fold.cpp:25-48`) size-checks the node-derived inputs.
   - It takes `FoldVkFor(rules_version, m_ring_depth)` (`fold_vk.hpp`). That is `FOLD_VK` for (1,7), `FOLD_VK_REGTEST` for (1,3) when non-empty, and empty otherwise. An empty result returns `VK_UNAVAILABLE`.
   - `rules_version` comes from the stored header and `ring_depth` from chain params. A prover can only push the selector toward "empty" (unpinned rulesVersion), which fails closed.
2. **Pin integrity at startup** (child l.113).
   - `CheckFoldVkDigest` hashes the embedded bytes, which come from `conformance/*/fold_vk.bin`, and compares them with `fold_vk_sha256` from the separate `fold_vk.json` (`cmake/gen_fold_vk.py`).
   - It runs whenever `want_verify || prove` (`init.cpp:441`), and a mismatch aborts startup.
   - `docs/spec/verifier-profile.json` lists the same sha256 for both keys (`keys[]`, l.77-89) and the git objects of the two JSON files.
   - An empty regtest VK passes the check but is then unpinned in `FoldVkFor`, which fails closed.
3. **What the bytes fix** (child l.114).
   - `verify_aggregate_impl` decodes `VerifierCircuitData` (verifier-only plus common) from those bytes (`abi.rs:113-119`) and decodes the proof against `vk.common`.
   - `check_cyclic_proof_verifier_data` reads the VD tail from the proof's PIs and requires `constants_sigmas_cap` and `circuit_digest` to equal the pinned key's (`cyclic_recursion.rs:211-232`).
   - `vk.verify` → `validate_proof_with_pis_shape` requires `public_inputs.len() == common_data.num_public_inputs` (`validate_shape.rs:23`). It then derives challenges with the pinned `circuit_digest` and checks openings against the pinned cap and common FRI config.
   - The PI-count lower bounds at `abi.rs:135, 168, 181` are therefore redundant guards. The equality comes from the pinned common.
   - The network and history checks read fixed classed-lane offsets that the pinned key's layout fixes.
4. **History-receipt verifier.** `VerifyHistoryReceiptForTip` uses the same `FoldVkFor(in.rules_version, RingDepth())` (empty → `HISTORY_VK_UNAVAILABLE`). `specie_verify_history_receipt` runs the full `verify_aggregate_impl` before reading any peak. ABI rc 2 (VK decode) is remapped to VK-unavailable and is never success.
5. **Prover-daemon client** (installed instead of `FoldVerifier` on `-prove` nodes).
   - Every verify-socket connect and reconnect runs `CheckVerifyVk`: `OP_VK` on that socket, SHA-256 compared with SHA-256 of `FoldVkFor(RULES_VERSION, ring_depth)`. An empty pin is false and closes the socket (`prover_client.cpp:389-414, 619-622, 805-818`).
   - The daemon's verify socket answers both `OP_VK` and `OP_VERIFY` from the same `Arc` `vk_cached` (`server.rs:122-166, 361-378`), so the key that was checked is the key used.
   - Verdicts outside 0..5 and every transport error → `VERIFIER_UNAVAILABLE`. `verify_frame` forwards only 0/3/4/5 as verdicts; rc 2 becomes an op error, which is also unavailable.
   - The daemon ignores `rules_version`. It cannot produce an accept for a non-v1 header, because the circuit pins rulesVersion; this was recorded by the depth-1 run.
6. **Release screen** (child l.115).
   - The node path: `FoldReleaseVerifier` → `specie_accept_batch_release_stateless` → `accept_batch_release_stateless` with `reg_pins = Some(..)`. It first requires `param_words[RELEASE_VK_COMMIT] == reg_vk_commit` and `BURN_CONTRACT == reg_burn_contract` (`screen.rs:118-125`), and `CFG[0] == ENVELOPE_VERSION_V1` with the rest zero (`screen.rs:127-132`).
   - `verify_supplied_wrap` checks that the cap height equals the canonical common's cap height. It decodes **only verifier-only data**, canonically, and requires its Poseidon2 commitment to equal the registered commitment. It verifies under `VerifierCircuitData { verifier_only, common: canonical_common }` (`vk.rs:64-89`), so the supplied VK cannot replace common data or FRI parameters.
   - `canonical_common` in production FRI is `release-common.bin` (`pipeline.rs:1130-1146`). Startup `CheckReleaseProfilePin` compares SHA-256 of the circuit-built common with the compiled-in `RELEASE_COMMON_SHA256` (the generator checks that this equals sha256 of `release-common.bin`), and checks D_release (`init.cpp:433-439`). Value-bearing networks cannot set `-provefri ≠ 0` (`init.cpp:366`).
   - Then `pis.len() == BATCH_WRAP_NUM_PIS` (57), the D_release suffix, and the chain, anchor, burn, digest and count equalities (`vk.rs:198-222`).
   - The fold's `accept_batch_release_self_cert` passes `reg_pins = None`. That is the producer's pre-screen; the in-circuit equality of the witnessed key's commitment with the registered param word (l.103, ticked) is the binding authority there.
7. **Absent pins** (child l.116):
   - **Key:** (1), (4), (5).
   - **Genesis/network:** `network_of_genesis(gid)` None → rc 5 in `verify_aggregate_impl` and in the receipt ABI. A zero gid (no genesis ancestor) also gives None in release builds, where the `debug_assert` is compiled out. Mainnet's absent genesis row therefore fails closed; this is the known liveness consequence, filed elsewhere.
   - **Release:** an unknown `network_id` gives −1 and missing registration words give `LocalStateMissing`.
   - **Verdict mapping:** `ClassifyAggCoverage` maps rc < 0 → TransientUnavailable and rc == 2 → ConfigUnavailable, and `AggproofAccept` rejects both (node_context.cpp:4203-4214, 4668-4684). P2P does not store, relay or penalise on `VK_UNAVAILABLE` (net_processing.cpp:3411-3415). The coverage gate returns `covered` only for rc 0 (node_context.cpp:554-560).
   - **Mock verifiers:** `-provemock`/`-verifymock` are refused off regtest (`init.cpp:525-534`).
8. **Other call sites.**
   - `light_serve.cpp` forwards to `getaggregatebytes` and verifies nothing itself.
   - `verify_aggregate_authenticated_pis` has no non-test caller.
   - The relayer links no aggregate verifier (grep).

Failure-mode cross-check ("Native key-pin checks missing, weak or applied to a different copy"): C-ABI caller bytes; daemon copy; self-reported key; ignored selector; empty pin; generated header; daemon ignoring ruleset. Each is addressed in steps 1-7. The `FOLD_VK` ↔ `FOLD_VK_SHA256` check is generator-coupled (two files from one generator). That is the separate child l.130 (`Generator-independent pin checks`) and is not re-argued here.

**Known (operator), recorded once, not filed:** `conformance/mainnet/fold_vk.json` pins `fri.num_queries = 57` and `outer_fri.num_query_rounds = 54`, and `verifier-profile.json` and `release-common.bin` predate the 23/59/62 raise. One rebake is pending. Until then a production node refuses to start on `CheckReleaseProfilePin`, and the pinned fold VK rejects source-built aggregates. Both are fail-closed.

**Conclusion.** The argument closes. Tests to confirm:
- Patch one byte of `FOLD_VK` → startup abort.
- Start a daemon baked at another VK → verify socket refused, VERIFIER_UNAVAILABLE.
- Regtest with an empty `FOLD_VK_REGTEST` → a block above `AGG_LAG` is not activated.
- Append one PI to a valid KAT aggregate → rc 3 or 4.
- Supply a release VK whose verifier-only data commits to the registered word but carries a cap height ≠ 4 → rejected at the cap-height gate.
- Supply release `param_words` whose VK commit differs from `reg_vk_commit` → rc 3.

### A: Upstream advisory coverage (deferred)

In-tree spot check this run, GHSA-m23j-cj9m-ppg9 (`plonky3/fri/src/verifier.rs`):
- the query count and per-query commit-phase opening count are checked (l.36-40);
- reduced openings must be strictly descending in height (l.63-65);
- a single opening at `log_max_height` (l.110-112);
- after folding, the terminal `index < blowup` and the opening iterator must be exhausted (l.149).

The recorded disposition holds. With the earlier runs' checks of GHSA-vrmm, -hj49, -vj64 and -f69f, all six recorded dispositions have now been confirmed against code. Completeness against the published advisory list cannot be shown; see "Items deferred".

Issues filed:
- (none). Every step of B, C and D closed after tracing. The gaps I touched are already filed (producer-stored unverified aggregates, mainnet genesis row absent, generator-coupled pins) or known (rebake).

Unanchored findings:
- (none)

Out-of-batch findings:
- **Two `CBlockHeader::GetHash` definitions.** One is `bitcoin_shell/primitives/block.cpp:14` (`HashWriter`/SHA256d); the other is `chainstate/block.cpp:33` (BLAKE3 `PowHash`). Whether both are linked into `specied` for the same type was not checked. This bears on l.145 (Native expected-value fidelity: no shadowing copy of the same type or function). The id every history and aggregate input uses is the chainstate one, so B is unaffected if the class types differ. Suggest a focused l.145 dispatch that checks the link line and the namespaces.
- **`bridge_state.cpp:693`.** The native release apply tolerates `RELEASE_VERIFIER_UNAVAILABLE` when `!require_verify`. This is native block apply, not aggregate verification; the aggregate verifies releases in-circuit. Within bridge-release's remit; not filed.
- **Unchecked continuity in public mutators (C fragility).** `HistoryService::OnConnect/OnReorg/Recover(anc)` are public, and `HistoryAccumulator::OnConnect` does not check continuity of the appended range; only `Drive` does. They are test-only today. Recorded here rather than filed.

Missing from targets:
- Advisory material, unchanged from `missing.md`: GHSA/RustSec exports for Plonky3/Plonky3, telosnetwork/plonky3, 0xPolygonZero/plonky2 and Telos plonky2_goldibear (or `ADVISORIES.md`), the pristine bases cf7bd91 / 3244adf7, and upstream history after them. Needed for A; could go under `targets/specie/deps/` or `targets/upstream/`.
- The `nightly-2026-10-08` cargo toolchain and a C++ build. Needed to run the proposed end-to-end C++-archive → Rust-receipt test (B) and the D fault injections. This is an environment requirement, not a target dependency.

Items to add to enumeration lists (proposals only, not applied):
- **To `security-properties.md`**:
  - Under l.107: `Archive mutation continuity — every archive mutator (not only the drive dispatcher) checks that the appended range continues the archive's last leaf, so the single-ancestry invariant does not depend on which entry point is called.`
  - Under l.112: `Daemon verify-key re-check on reconnect — the node re-checks the daemon's verify key on every (re)connect, and the daemon answers key and verify requests from one immutable key instance.` (It holds; making it explicit protects it.)
- **To `failure-modes.md`**:
  - Under l.291: `Node archive fed a differently ordered id (display-reversed uint256, or a SHA256d header hash from a shadowing GetHash) than the BLAKE3 bytes the circuit groups.`
  - Under l.298: `Archive extended by a non-dispatcher entry point that does not check continuity with its last leaf, producing a mixed-branch archive.`
  - Under the release-envelope failure modes: `Release VK accepted with a cap height or common data taken from the supplied VK bytes rather than the frozen common.` (It holds today through `verify_supplied_wrap`'s cap-height gate and verifier-only decode.)
- **To `code-locations.md`**:
  - `node/src/chainstate/blake3_pow.cpp` `PowHash()`: the raw BLAKE3 id bytes the history archive hashes.
  - `node/src/bitcoin_shell/primitives/block.cpp` `CBlockHeader::GetHash()`: a second header-hash definition (SHA256d), relevant to l.145.
  - `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/validate_shape.rs` `validate_proof_with_pis_shape()`: the PI-count equality the aggregate verifier relies on.
  - `cmake/gen_fold_vk.py`: produces the `FOLD_VK*` bytes/digest pair from two separate conformance files.
- **To `spec-statements.md`**: none new.

**Ambiguities / uncertainties**:
- D's wording "checks the key bytes, digest, cap, common data and public-input count … against the pins" is met by pinning the whole `VerifierCircuitData` bytes (digest-checked at startup) and deriving everything else from them. No verifier separately compares the cap or PI count with a standalone pin. I read the property as satisfied by byte-pinning; if a separate per-field comparison is intended, no verifier does that.
- A receipt for an explicit tip with no stored aggregate (`agg_available=false`) is served on archive integrity alone, which C argues holds. Whether serving it at all is acceptable is l.143's question, as the previous history run noted.
