# Sub-property Audit Run: Leaf cursor state children (fail-closed load, address binding, handle round trip, exhaustion)

**Batch**: `security-properties.md#leaf-cursor-and-next-leaf-selection`, children at lines 48-51 (labels A-D). The parent and its first four children were argued in runs `2026-12-20-1400` and `2026-12-20-leaf-cursor-children`. I read those as research only. Every step below was re-read in the code during this run. All four items rest on one mechanism: the per-address `XmssTree` handle, its sealed file `keys/tree<c>[_<i>]`, the `keys/highwater` record and `bindings.dat`. I settled everything by static reading; the container has no compiler.

## Items audited:
- A (Fail closed on missing, corrupt or unavailable cursor state): **gap filed (Info)**, `absent-tree-cursor-and-highwater-read-as-first-use`. Corrupt, unauthenticated, malformed and unreadable files are treated as tampering in every loader: tree, high-water, bindings, keychain, ranges. Unlock then locks the wallet. An *absent* tree file is rebuilt at leaf 0 and persisted, and an absent high-water record reads as empty. Neither is checked against evidence of use. Leaf reuse is prevented only by the max-of-bounds in `next_leaf_for` (non-prunable bindings and the vault), so the per-file fail-closed claim does not hold.
- B (Cursor state is bound to its address): the argument closes. Tree files are sealed with XChaCha20-Poly1305 under a key derived from the account's (0,0) seed. The AAD is `SPCTREEF || sha256("SPCTREEFP"||seed00) || change || index`. A seed-keyed MAC sits outside the seal. High-water and bindings are single MAC'd and sealed records whose per-address keys sit inside the authenticated body. A file from another path, account or seed fails `wallet_open` or the MAC, and the loader throws. One sub-leaf holds only through the AEAD: the loaded state's internal root is not checked against the address (see Sub-leaves). Not filed.
- C (Signer handle serialization round-trips exactly): the argument closes for exact round trip and strict rejection of malformed or truncated input. `Bds::save` and `Bds::load` cover the same fields in the same order. Load checks the magic, version, h/k constraints, `leaf_idx <= 2^h`, field-canonical limbs, a bounded allocation, stack-usage accounting and the exact length. The shim adds `h == H`. The wallet adds MAC, magic, fingerprint and AEAD. The clause "rejects cursor-lowering state" is **not** implemented at load: an older authentic file for the same address loads. Selection compensates (`next_leaf_for` max, `sign_at` refusing behind-cursor leaves). Raw-cursor consumers are the existing issue `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`, cited and not re-filed.
- D (Exhaustion fails closed): the argument closes. At the normal-band end, `AddressSweepOnly` is raised. At the end-of-life end, `DisasterLeafReserved`. At the tree end, `next_leaf` throws `LeafRangeExhausted`, `sign_at`/`skip_to` throw `TreeExhausted`, `specie_xmss_sign` returns `RC_ERR`, `Bds::sign` aborts and `advance` saturates. Every leaf cast to `uint32_t` happens after a range check. Falling to another range only moves upward. The only clamps are upward (exhaust) or the spec-mandated Tier-2 cap.

## Items deferred:
- None.

## Items skipped:
- None.

## Sub-leaves identified
- Inside A: `A1 Corrupt, unauthenticated or unreadable cursor, high-water or binding files throw and lock the wallet` — **holds**. `read_file_status` maps only ENOENT to Absent; EACCES, ELOOP (`O_NOFOLLOW`), ENOTDIR and read errors become Unreadable or throw. `read_tree` throws on Unreadable, MAC, magic or fingerprint, AEAD and `from_state` failure (`key_manager_store.cpp:53-93`). `highwater_load` throws on Unreadable, MAC or parse (`highwater.cpp:120-135`). `BindOnceSigner::load` throws on Unreadable, MAC, magic, fingerprint, AEAD and decode (`binding_store.cpp:423-458`). Keychain and ranges behave the same. `unlock_seed_wallet` catches → `wallet_lock` (`wallet_unlock.cpp:187-195`). Lazy `tree_for` errors during signing propagate out of `next_leaf_for`, the floor provider and `sign_reserved`. No catch-all on these paths falls back. Every `catch (...)` I found in the scan, unlock and signer-setup paths rethrows after locking, or handles only node errors.
- Inside A: `A2 An absent cursor or high-water file for an address with durable evidence of use is refused or fenced, not treated as first use` — **does not hold per file**, holds by composition. Filed Info.
- Inside A: `A3 An absent binding store on a claimed wallet with no vault refuses unlock` — **holds** (`wallet_signer_setup.cpp:223-224, 311-313`). Bindings are never pruned: the only `map_` resets are in `load()`.
- Inside A: `A4 A lost keys/ directory forces a recovery scan before signing` — **holds**. A regenerated keychain sets `provenance_unknown`, or a missing `fence.applied` gives `RESTORE_FENCE_PENDING` (`wallet_spend.cpp:23-35`). The rescan reapplies the Tier-2 stride when `!restore_fence_applied` (`wallet_scan.cpp:122-139`).
- Inside B: `B1 Tree file AEAD binds (change, index), seed fingerprint and account key` — **holds** (`key_manager_store.cpp:76-86, 99-111`; `wallet_mac.cpp:27-37`; `KeyManager::seed_for` passes `account_`). Filenames `tree<c>` and `tree<c>_<i>` cannot collide because `change` is 0 or 1 and index 0 uses only the short form.
- Inside B: `B2 Loaded handle's internal root and seed equal the address's expected owner` — **not checked at load**. `sign_at` verifies σ against `expected_owner(p)` (keychain root, or derived from the seed) before return, so an inconsistent state cannot release a signature. The walletd floor provider, however, uses `kmp->tree_for(c,i).root()`, the root stored in the state, to look up `has_unindexed_spend` and `observed_leaf_floor` (`wallet_signer_setup.cpp:361-369`). Under the AEAD only wallet-written state loads, and every writer seals the handle for the same `(c,i)` (`load_tree`, `apply_leaf_fence`, persist callback). The one producer of unauthenticated state is the test tree cache (`xmss_tree.cpp:59-79`), which loads by `sha256(seed)` filename with no root check. It is honoured on testnet, which is the existing issue `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`. Not filed.
- Inside B: `B3 Tree files carry no network binding` — by design the same seed yields the same tree on every network. This is not substitution across addresses. It belongs to "Seed bound to one network per installation".
- Inside C: `C1 Field-exact round trip of seed, kp, root, cursor and traversal state` — **holds** (`xmss_w24.hpp` `save`/`load`, same order). `completed` is written as 0 or 1 and read as `!= 0`. That is a semantic round trip, not a byte-exact one, for non-canonical input, which cannot occur under the AEAD.
- Inside C: `C2 Strict rejection of malformed or truncated encodings` — **holds syntactically**. Semantic fields are not validated: treehash `height` and `next_idx`, stack entry heights, consistency of the auth path with `leaf_idx`, and the root against `sk_seed`. A bad value produces wrong signatures, which `verify_signed_leaf` catches by burning the leaf. It cannot cause out-of-bounds access, because stack-usage accounting is enforced and `wots_leaf_pk` takes a truncated index. Reachable only with wallet-authenticated or test-cache state. Not filed.
- Inside C: `C3 Cursor-lowering state is rejected` — **not at load**; compensated at selection (see C above).
- Inside D: `D1 Band ends fail closed` — `require_spend_leaf` (`binding_sign.cpp:26-31`) runs on the selected leaf before the `uint32_t` cast and before reservation, in both `bind_and_sign` and `bind_inputs`. `sign_tx` → `bind_inputs` is the only production caller.
- Inside D: `D2 Tree end fails closed` — `next_leaf` throws when `hb >= 2^16-1` or `next >= hi`; `XmssTree::sign_at` (`xmss_tree.cpp:180-191`); `specie_xmss_skip_to` rejects `>= 2^H`; `specie_xmss_sign` rejects `leaf_idx >= 2^H`; `Bds::advance` saturates; `Bds::skip_to`/`sign` `SPECIE_ENSURE` abort.
- Inside D: `D3 Range fall-through moves only upward` — `effective_ranges` is sorted by `lo`, and each candidate is `>= handle_cursor` (`binding.cpp:169-187`).

## Context loaded
- Code read: `wallet/core/src/{key_manager.cpp, key_manager_store.cpp, xmss_tree.cpp, highwater.cpp, wallet_mac.cpp, atomic_file.cpp, leaf_cursor.cpp, binding.cpp (next_leaf_for), binding_sign.cpp, binding_store.cpp (decode/persist/load), tx_sign.cpp}`, `wallet/core/include/specie/wallet/{xmss_tree.h, highwater.h, wallet_mac.h, leaf_cursor.h, binding.h (Path)}`, `node/src/ledger/wallet_abi_shim.cpp` (keygen, sign, cursor, skip_to, exhaust, state_save, state_load), `node/consensus/xmss_w24.hpp` (`Bds` in full: save, load, sign, advance, skip_to, bds_round, treehash), `wallet/walletd/src/{wallet_signer_setup.cpp (build_bind_signer, ensure_sole_device_ranges), wallet_unlock.cpp (unlock_seed_wallet), wallet_state_files.cpp (has_state_file, load_ranges), wallet_restore.cpp (local_restore_state, replace path), wallet_recovery_markers.cpp (load_fence_applied, datadir_has_history), wallet_spend.cpp (require_sign_freshness), wallet_scan.cpp (catch sites, Tier-2 stride), handoff_activation.cpp (materialize), main.cpp (paths, account, boot)}`.
- Spec: `#ws-wr-cursor-monotonic` ("MUST fail closed when cursor state is unavailable"), `#ws-signer-abi-contract-table` (state_load "strictly"), `#ws-handle-cursor-reconcile`, `#ws-wr-exhaust`, `#ff-tree-cursor-file`, `#ff-journal-tree-seal`, `#ff-keychain-highwater-ranges`, `#ff-mac-no-rollback-detection`, `#wc-startup-next-leaf`, `#abi-xmss-sign-persist-before-release-comment`.
- Failure modes: lines 136-169 (next-leaf bounds, absent cursor file (line 141), width/clamp, rewind, loaded state validation (lines 151-154), band/tree end (line 155), high-water failure modes (lines 158-163), band fall-through (line 167)).
- Prior issues consulted: `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`, `datadir-has-no-format-epoch-so-downgrade-is-undetected`, `in-place-datadir-rollback-undetected-with-default-vault`, `ordinary-signer-reopen-trusts-unsynced-rename`, `recovered-marker-auth-failure-treated-as-absent`, `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`.

## Argument summary

### A. Fail closed on missing, corrupt or unavailable cursor state
Claim (strongest reading): for every address, if its tree cursor file, the high-water record or the binding journal is missing, unauthenticated, malformed or unreadable, no new binding is made at that address until the state is re-established. The wallet never substitutes cursor 0, the band start or an empty floor set. Adversary: crash or power loss, a same-host user who cannot write the wallet's private files, and user or tool error in handling the data directory.

1. **Read classification.** `read_file_status` (`atomic_file.cpp:117-137`) opens with `O_RDONLY|O_NOFOLLOW`. Only `ENOENT` gives Absent. Any other open error gives Unreadable, and a read error throws. A symlink, a directory or a permission denial is therefore never "absent".
2. **Tree file.** `read_tree` throws on Unreadable, on a MAC failure, on a wrong magic, size or fingerprint, on an AEAD failure (including a swapped `(c,i)`) and on a `from_state` failure. It returns empty only on Absent (`key_manager_store.cpp:50-97`). Corruption is tamper. ✔
3. **High-water.** `highwater_load` throws on Unreadable and on a MAC or parse failure (strict count, unique keys, `valid_floor`, exact length) (`highwater.cpp:75-136`). ✔
4. **Bindings.** `BindOnceSigner::load` throws on every failure except Absent (`binding_store.cpp:423-458`). ✔
5. **Propagation.** These loaders run in `build_bind_signer` (high-water, bindings via the signer constructor) and lazily through `tree_for` during selection and signing. Unlock wraps everything in `catch (const std::exception&)` → `wallet_lock`. Selection and signing have no catch. ✔
6. **Absent cases (the gap).**
   - Tree: `load_tree` builds `XmssTree(seed_for(c,i))` and persists cursor 0 (`key_manager.cpp:67-73`). No check against the high-water record, the bindings, the vault or the keychain.
   - High-water: a missing file leaves `w.highwater` at its prior in-memory value or default, and `chain_check_pending` is not armed.
   - Bindings: an absent `bindings.dat` gives an empty map. It is refused only when `previously_claimed` holds and the vault is absent.
   - ✘ per file.
7. **Why no reuse today.** `next_leaf_for` = max(lo, hb+1, tree cursor, floor) (`binding.cpp:152-188`). Bindings are never pruned. A released signature always has a binding in `bindings.dat` (reserved before signing) and in the vault (written before broadcast). The chain-observed floor covers confirmed spends. Losing `keys/` entirely forces a recovery scan (A4). Reuse therefore needs `bindings.dat`, the vault and the high-water record all missing while `device_id`, `ranges.dat` and `vault.synced` are also missing. That is the "loss of local state" or rollback case, owned by the restore subtree and covered there by `in-place-datadir-rollback-undetected-with-default-vault`.
8. **Failure-mode cross-check.**
   - Line 141 (absent cursor file → leaf 0 while other evidence exists): present. Filed Info.
   - Line 139 (missing bound source defaults to zero): the high-water record defaults to empty, but it is not the only source.
   - Line 160 (corrupt high-water treated as absent): does not occur.

**Scenario that would confirm or rule out:** the unit test in the issue's Reproduction section (delete `keys/tree0`, then `keys/highwater`, then the journal and the vault, and observe `leaves_remaining_at`, `next_leaf_for` and the unlock refusal). Fault injection: set `chmod 000` on `keys/tree0` and expect "UNREADABLE"; truncate `keys/highwater` by one byte and expect a MAC refusal; copy `keys/tree0_1` over `keys/tree0_2` and expect "could not be decrypted".

### B. Cursor state is bound to its address
Claim: a cursor or handle state written for `(account, change, index, seed)` cannot be loaded as the state of any other tuple.
1. Key: `derive_record_key(SEAL_DOMAIN, seed_for)` = SHA-256(`SPCTREEK` || seed_for(0,0,0)). `KeyManager::seed_for` calls `specie_derive_seed(seed_, account_, change, index)`, so the key is per (seed, account). The MAC key uses the `SPCHWMAC` label over the same input.
2. AAD: `TREE_MAGIC || tree_fp(seed00) || LE32(change) || LE32(index)` (`key_manager_store.cpp:76-79, 104-107`). The writer and reader build the AAD identically, from the filename's own `(change, index)` arguments, not from file contents.
3. Therefore: a different index or branch gives an AEAD failure; a different account or seed gives a MAC failure before the AEAD; a different file type gives a magic mismatch. All of them throw (A1).
4. High-water and bindings: one file each per data directory. Addresses are keys inside a body that is MAC'd (and sealed for bindings) under the per-(seed, account) key. Entries cannot be moved between addresses without breaking the MAC. Account is always 0 in walletd (`main.cpp:100`; no `--account` flag), and a different account's file would fail the MAC anyway.
5. Writers: every `persist_tree_state(c,i,·)` call passes the state of `tree_for(c,i)` (`key_manager.cpp:72, 103`; `binding_sign.cpp:140-146`; `wallet_signer_setup.cpp:185-191`). No code path seals one address's handle under another's AAD.
6. Residual (B2): the handle's root is not re-derived at load. Release is guarded by `verify_signed_leaf(expected_owner)`. The floor provider keys on the state's own root. Safe under the AEAD.
- Argument closes.
- **Test to rule out:** copy `keys/tree0_1` to `keys/tree0_2` and unlock, then sign from (0,2). Expect "could not be decrypted — … a cursor swapped from another address".

### C. Signer handle serialization round-trips exactly
1. `Bds::save` writes `SPXB`, v1, h, k, `leaf_idx`, sk_seed, kp[XKP], root, auth[h], keep[h], treehash[h−k]{height, next_idx, completed, stackusage, node}, retain[2^k−k−1], then the stack length and entries. `Bds::load` reads the same sequence.
2. Strictness checks:
   - magic and version;
   - `k>=2 && k<=h && (h-k) even && h<=32` (a negative int `h` fails `k<=h`);
   - `leaf_idx <= 2^h`;
   - each limb `< P`;
   - a `need()` guard before the retain allocation;
   - `slen <= 2h+2`;
   - `sum(stackusage) == slen`;
   - `off == size`.
   The shim adds `h == H`. Truncated input fails `need`, and trailing bytes fail `off == size`.
3. The wallet layer adds `wallet_mac_verify_strip`, magic and fingerprint, and AEAD with path AAD before `from_state`. Any byte change fails the MAC or AEAD.
4. Seed, address and cursor are preserved: sk_seed, kp, root and `leaf_idx` are copied verbatim.
5. Cursor-lowering: `Bds::load` cannot know the durable cursor, and `read_tree` does not compare against the high-water record or bindings. An older authentic file for the same address loads with a lower cursor. Compensation:
   - `next_leaf_for` takes the max;
   - `bind_and_sign` and `bind_inputs` use only that leaf;
   - `sign_at` refuses `leaf < cursor` and skips forward;
   - `durable_cursor` (handoff) throws if the saved and live cursors differ.
   Raw tree-cursor consumers are the existing Low issue.
6. Failure modes line 152 (state not validated against address and durable cursor) and line 153 (internally inconsistent state) are partially present. Both are reachable only with wallet-authenticated state or the test cache. Not filed.
- **Test:** for a set of tree states (fresh, after 1, after 2^k, after 2^16−1 and after exhaust), save → load → save and compare the bytes. Truncate at every offset and expect `RC_ERR`. Flip `leaf_idx` to 2^16+1 and expect `RC_ERR`.

### D. Exhaustion fails closed
1. Selection: `next_leaf` (`leaf_cursor.cpp:30-52`) throws `LeafRangeExhausted` when `hb >= LEAF_CAPACITY-1` or `next >= hi`/`>= LEAF_CAPACITY`. All arithmetic is `uint64_t`, and an empty bound set is `std::optional` (no −1 wrap).
2. Range iteration: the loop over sorted ranges tries a higher range only when the current one is used up. It throws `LeafRangeExhausted` when none remain (`binding.cpp:169-187`).
3. Bands: `require_spend_leaf` throws `DisasterLeafReserved` for `>= 49152` and `AddressSweepOnly` for `>= 48128` unless the input is being swept out (`binding_sign.cpp:26-31, 49, 85`). The leaf is never clamped down to the band end. Selection does not fall through to the next band.
4. Width: `uint32_t(leaf)` (`binding_sign.cpp:86`) runs after `require_spend_leaf`, so `leaf < 49152`. `Path::valid()` rejects `leaf >= 2^16` on decode.
5. Tree end: `XmssTree::sign_at` turns a skip failure or `RC_ERR` from sign into `TreeExhausted`. The library refuses `leaf_idx >= 2^H`. `Bds::advance` stops at 2^h. `Bds::skip_to` and `sign` abort on violation.
6. Fences: `apply_leaf_fence` caps at `LEAF_CAPACITY` and calls `exhaust`, an upward clamp that burns every leaf. `tier2_restore_leaf_fence` caps at 48128 or 49136 as the spec says (restore subtree).
- Argument closes.
- **Test:** call `skip_to(48127)`, sign one payment, then attempt another and expect `AddressSweepOnly`. Sweep up to 49151, then sweep again and expect `DisasterLeafReserved`. Call `exhaust()`, then `next_leaf_for` and expect `LeafRangeExhausted`. Call `sign_at(65535)` and then `sign_at(65536)` and expect `TreeExhausted`.

## Issues filed:
- `/workspace/audits/wallet-onetime-key/issues/plausible/absent-tree-cursor-and-highwater-read-as-first-use.md` (Info)
- Cited, not re-filed: `address-reserve-checks-use-tree-cursor-not-effective-next-leaf` (raw tree-cursor consumers, the C "cursor-lowering" gap), `datadir-has-no-format-epoch-so-downgrade-is-undetected` (the same `load_tree` behaviour under downgrade), `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf` (unauthenticated cached handle state, B2).

## Out-of-batch findings
- `next_leaf_for` counts **every** binding in `map_` at `(c,i)` within the range. For a whole-tree range [0, 65536) that includes Band-3 paths. If disaster-band bindings for an address reach an ordinary signer's journal (for example through an imported vault), `hb+1 >= 49152` and the address fails with `DisasterLeafReserved` for all ordinary and end-of-life signing. This fails closed, so there is no reuse, but it can strand funds. Same family as failure mode line 71 and the `observe_leaf` note in run `2026-12-20-leaf-cursor-children`. Not traced to a concrete import path. Belongs to the band and stranding subtrees.
- `ensure_sole_device_ranges` uses `tree_for(...).cursor() != 0` as the "existing signing tree" test. The test itself creates leaf-0 trees when they are absent, and it ignores `keys/highwater` (`wallet_signer_setup.cpp:129-132`). This concerns single-signer authority. It is mentioned in the filed issue but not argued here.
- `restore_from_mnemonic`: when every local record fails verification under the phrase and `seed.fp` is absent, `replace_local_state` is reached after an explicit `overwrite=true`. Same-seed state damaged by disk corruption is then wiped as foreign. The step is operator-confirmed, and the warning text says the state "could not be matched". Belongs to the restore subtree.

## Unanchored findings
- None.

## Missing from targets
- None. A build toolchain would have let the reproduction tests above run. The container has none, by operator instruction.

## Items to add to enumeration lists
(Proposals only; the coordinator will not apply them in this run.)
- **To `security-properties.md`**, under "Fail closed on missing, corrupt or unavailable cursor state":
  - `Absence is checked against evidence of use — a missing cursor or high-water file for an address with a non-zero floor, a binding, or keychain allocation is refused or fenced to that evidence, never rebuilt at leaf 0.`
  - `Corruption is tamper — loaders distinguish only ENOENT as absent and throw on every other read, MAC, AEAD or parse failure, and unlock locks the wallet.`
- **To `security-properties.md`**, under "Cursor state is bound to its address": `Loaded handle root is checked against the address owner — the root inside a loaded signer state equals the keychain or seed-derived owner before the handle is used for floors or signing.`
- **To `failure-modes.md`**:
  - `A gate or check that inspects a tree cursor (e.g. "has this address signed?") creates the tree at leaf 0 as a side effect when the file is absent, so the check both passes and persists a zero cursor.`
  - `The floor provider queries chain-observed floors under the root stored inside the loaded signer state rather than the authenticated keychain owner.`
- **To `code-locations.md`**:
  - `wallet/walletd/src/wallet_signer_setup.cpp` `ensure_sole_device_ranges` lines 129-132 (tree-cursor gate) and the floor-provider lambda lines 361-370 (uses `tree_for().root()`).
  - `node/consensus/xmss_w24.hpp` `Bds::load` (strict decoder) and `Bds::advance`/`skip_to` (saturation and abort).
- **To `spec-statements.md`**: none new. `#ws-wr-cursor-monotonic` already carries "MUST fail closed when cursor state is unavailable".

## Ambiguities / uncertainties
- A's wording ("absent … blocks new bindings") is stricter than the code's intentional "absent means first use" convention. I treated the specification's `wr:cursor` as authoritative and filed the gap at Info because no reuse path exists today. A reviewer may decide the redundancy is the intended design and close it as documentation.
- C's clause "rejects … cursor-lowering state" cannot be met by the library alone, which has no durable cursor to compare against. I read it as a requirement on the wallet layer, which compensates at selection and does not reject at load.
- D: I argued the normal and end-of-life bands and the tree end. Band-3 exhaustion has its own sibling ("Recovery exhaustion fails closed", line 62) and was not argued here.
