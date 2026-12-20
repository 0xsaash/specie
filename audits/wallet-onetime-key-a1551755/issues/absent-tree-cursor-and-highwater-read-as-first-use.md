# An absent tree cursor file or high-water record is read as first use, with no check against evidence that the address has signed (verification gap, no current attack)

**Severity**: Info
**Impact**: No current exploit. Specification rule `wr:cursor` says the wallet "MUST fail closed when cursor state is unavailable". The wallet does not do this. A missing `keys/tree<c>[_<i>]` file is rebuilt as a fresh leaf-0 tree and persisted, and a missing `keys/highwater` is read as an empty floor set. This happens even when the keychain, the binding journal or the vault shows that the address has already signed. Leaf reuse is prevented today only because next-leaf selection also takes the maximum with the bound leaves and the chain-observed floor. Any code that reads the tree cursor directly sees the regenerated value of 0.
**Validation Status**: Plausible
**Location**: `wallet/core/src/key_manager.cpp:62-75` (`KeyManager::load_tree`), `wallet/core/src/key_manager_store.cpp:50-97` (`KeyManager::read_tree`, `return {}` on ENOENT), `wallet/core/src/highwater.cpp:116-122` (`highwater_load`), `wallet/walletd/src/wallet_signer_setup.cpp:169-175` and `:129-132` (`build_bind_signer`, `ensure_sole_device_ranges`), `wallet/core/src/binding.cpp:152-188` (`BindOnceSigner::next_leaf_for`, the bound that compensates)
**Found by agent:** sub-property-auditor, batch = security-properties.md#leaf-cursor-and-next-leaf-selection (label A, "Fail closed on missing, corrupt or unavailable cursor state")
**Violates security property:** `security-properties.md#leaf-cursor-and-next-leaf-selection/fail-closed-on-missing-corrupt-or-unavailable-cursor-state`
**In scope of audit?** Yes

## Description
The sub-property requires that absent, unauthenticated, malformed or unreadable cursor, high-water or binding state block new bindings for the address, and not default to a fresh or lower cursor. The wallet handles the corrupt, unauthenticated and unreadable cases correctly: every loader throws, and unlock locks the wallet. The absent case is different. It is decided per file with no cross-check:

1. **Tree cursor file.** `read_tree` returns an empty pointer when `read_file_status` reports ENOENT. `load_tree(change, index, create_if_missing = true)`, which every `tree_for` call uses, then builds `XmssTree(seed_for(change, index))` at leaf 0 and immediately persists it with `persist_tree_state`. Nothing compares this against the keychain (the address is allocated), `keys/highwater` (a non-zero floor for the address), the binding journal (bindings at this `(change, index)`) or the vault. After the rebuild, the durable file also says cursor 0.
2. **High-water record.** `highwater_load` returns `nullopt` for ENOENT. `build_bind_signer` then skips the assignment and the `chain_check_pending` set-up, so the wallet runs with no persisted per-address floors and no saved scan hash. Nothing checks whether the rest of the data directory (tree files with cursor > 0, a non-empty binding journal, `vault.bin`, `device_id`, `ranges.dat`) shows a wallet that has already signed.

The same comment appears in all these loaders: "Only an absent file is first use". The project chose this on purpose. The specification's `wr:cursor` makes no such exception ("MUST fail closed when cursor state is unavailable"). Neither does `wallet/core/include/specie/wallet/leaf_cursor.h` ("signing fails closed when it is unavailable").

### Why there is no current attack
- `BindOnceSigner::next_leaf_for` takes `max(range lo, highest bound leaf + 1, tree cursor, floor provider)`. The binding journal is never pruned: no erase or prune path exists in `binding*.cpp`. Every released signature was first reserved in `bindings.dat` and mirrored to the vault before broadcast. So when only the tree file is missing, or only the high-water record, or both, the bound-leaf term still reaches past every leaf that has signed.
- When `bindings.dat` is also missing, an existing wallet still has `device_id`, `ranges.dat` or `vault.synced`, so `previously_claimed` is true. Unlock then needs `vault.bin` and refuses with "configured signing-range vault is missing" if it is absent (`wallet_signer_setup.cpp:311-313`). If the vault is present, `load_own_vault` adopts its bindings.
- When the whole `keys/` directory is missing, the keychain is regenerated. Unlock then sets `provenance_unknown` (no creation record) or `restore_fence_applied = false` (no `fence.applied`), and `require_sign_freshness` refuses to sign until a recovery scan re-fences from the chain.
- The local adversary in this audit cannot delete the wallet user's files. `atomic_write` never turns an existing file into an absent one, even across a crash.

Today, then, a missing file can only come from the user or their tools: a partial copy or backup restore of the data directory, a sync tool that skips `keys/`, or manual cleanup after a "corrupt high-water" error. That error tells the user to "rescan to rebuild it". In each of these cases one-time-key safety rests on the redundant bounds, not on the fail-closed rule the specification states.

### Where the missing fail-closed check already shows
- Code that reads the tree cursor directly sees 0 after a rebuild: `KeyManager::active_receive_address`, `active_receive_at_reserve`, `active_change_index`, `leaves_remaining_at`. This has the same root cause as the existing issue `address-reserve-checks-use-tree-cursor-not-effective-next-leaf` (Low), and a missing tree file is one more way to trigger it.
- `ensure_sole_device_ranges` decides whether a wallet with no range record is "an existing signing tree" by testing `tree_for(branch, index).cursor() != 0` (`wallet_signer_setup.cpp:129-132`). It ignores `keys/highwater`. When the tree files are missing, that check builds leaf-0 trees itself and passes, and the installation claims the whole tree. That is an authority question for the single-signer subtree, not a leaf-reuse path, because selection still applies the high-water floor.
- `datadir-has-no-format-epoch-so-downgrade-is-undetected` describes the same `load_tree` behaviour when a different release has moved the tree files. The root cause filed here is the absence handling itself, not the missing format epoch.

## Attack Scenario and Steps
No attack exists against the shipped code under this audit's adversary model. This records a fragility:
1. A wallet signs at address (0,0) up to leaf 41. `keys/tree0` holds cursor 42, `keys/highwater` holds floor 42, and `bindings.dat` holds the bindings for leaves 0..41.
2. `keys/tree0` disappears, for example after a partial restore of the data directory.
3. At unlock, `tree_for(0,0)` rebuilds the tree at leaf 0 and persists it. `leaves_remaining_at(0,0)` now reports 65,536. The receive-rotation logic believes the address is fresh.
4. Signing still chooses leaf 42, because the high-water floor and the bound leaf 41 + 1 apply. If a future change dropped either bound, for example pruning buried bindings as the sub-property "Binding map is write-once and append-only" allows, or a code path that reads the tree cursor alone, the next signature would reuse leaf 0.

**Attack Requirements and Assumptions:**
- File loss in the data directory caused by the user or their tooling. A local attacker who can only bind ports or write to shared locations cannot cause it.
- No exploit today, because `next_leaf_for` composes all bounds.

## Impact on Users
None today. Safety against a missing cursor file depends on undocumented redundancy, not on the fail-closed rule the specification promises. A refactor that prunes bindings, adds a raw tree-cursor consumer to signing, or moves the floor provider would turn a missing tree file into leaf reuse with no warning.

## Technical Details / Code Analysis
`wallet/core/src/key_manager.cpp:62-75`:
```cpp
XmssTree* KeyManager::load_tree(uint32_t change, uint32_t index, bool create_if_missing) {
  const auto akey = std::make_pair(change, index);
  auto it = trees_.find(akey);
  if (it != trees_.end())
    return it->second.get();
  auto tree = read_tree(change, index);
  if (!tree) {
    if (!create_if_missing)
      return nullptr;
    tree = std::make_unique<XmssTree>(seed_for(change, index));
    persist_tree_state(change, index, tree->save());
  }
  return trees_.emplace(akey, std::move(tree)).first->second.get();
}
```
`wallet/core/src/key_manager_store.cpp:53-56, 96`:
```cpp
  // Only an absent file is first use; an unreadable or empty one must fail closed, not rebuild
  // at leaf 0.
  const ReadStatus rs = read_file_status(path, st);
  ...
  return {};
```
`wallet/core/src/highwater.cpp:120-122`:
```cpp
  const ReadStatus rs = read_file_status(path, buf);
  if (rs == ReadStatus::Absent)
    return std::nullopt;
```
`wallet/walletd/src/wallet_signer_setup.cpp:169-175`:
```cpp
  if (!w.highwater_path.empty()) {
    if (auto h = specie::wallet::highwater_load(w.highwater_path, seed_for)) {
      w.highwater = *h;
      w.chain_check_pending = (h->last_scanned_hash != specie::wallet::Hash{});
      w.chain_diverged = false;
    }
  }
```
The compensating bound, `wallet/core/src/binding.cpp:170-183`:
```cpp
    const uint64_t handle_cursor =
        std::max<uint64_t>(tree_for_(change, index).cursor(), floor_for_ ? floor_for_(change, index, whole_tree) : 0);
    std::optional<uint64_t> highest_bound;
    for (const auto& [path, b] : map_) {
      ...
    }
    const uint64_t cand = std::max<uint64_t>({r.lo, highest_bound ? *highest_bound + 1 : 0, handle_cursor});
```
`read_file_status` (`wallet/core/src/atomic_file.cpp:117-122`) maps only ENOENT to Absent. Every other open error is Unreadable, and loaders throw on it. Corrupt, foreign and swapped files throw in `read_tree` (MAC, magic or fingerprint, AEAD with `(change, index)` AAD, `from_state`), in `highwater_load` (MAC, parse) and in `BindOnceSigner::load` (MAC, magic, fingerprint, AEAD, decode). Unlock's `catch` then calls `wallet_lock`. Corruption is therefore treated as tampering. Absence alone is not cross-checked.

## Reproduction
None was run: the container has no compiler. To confirm with a walletcore or walletd unit test:
1. Create a wallet, sign three payments from (0,0), and lock.
2. Delete `keys/tree0` only, then unlock. Expect, as the bug: unlock succeeds, `keys/tree0` is rewritten with cursor 0, and `km->leaves_remaining_at(0,0) == 65536`. Expect, as the compensating bound: `signer->next_leaf_for(0,0) == 3`.
3. Also delete `keys/highwater`, then unlock. Expect `next_leaf_for(0,0) == 3` (bound leaves only) and no error.
4. Also delete `bindings.dat` and `vault.bin`, keeping `keys/device_id` and `keys/ranges.dat`. Expect unlock to refuse with "configured signing-range vault is missing". This shows the fail-closed point is reached only when every redundant bound is gone.

## Recommendations
- When a tree file is absent, refuse to rebuild it at leaf 0 if any durable evidence of use exists for that address: a non-zero `highwater` floor, any binding at `(change, index)` in the journal or vault, or the address being the active or a past index in the keychain. Otherwise fence the rebuilt tree to that evidence before persisting it. `apply_leaf_fence(change, index, max(highwater, highest bound + 1))` would do this.
- Treat a missing `keys/highwater` on a data directory that has other signing history (non-empty journal, tree files with cursor > 0, `device_id`, `vault.synced`) as `RESTORE_FENCE_PENDING`: require a recovery scan before signing, as is already done for a missing `fence.applied`.
- Write the redundancy into `wallet/core/README.md` and the specification, so that a future change does not remove a bound that is load-bearing.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
