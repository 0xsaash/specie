# A bind-once signer with no device enrolled selects ordinary leaves from the whole tree, so sole-ownership verification is enforced only by walletd's construction order

**Severity**: Info
**Impact**: No current attack. walletd verifies sole whole-tree ownership only because it installs the range provider last and resets the signer on any earlier failure. Any new caller that builds a `BindOnceSigner` and signs without calling `set_device` would get ordinary signing over the whole tree with no ownership check.
**Validation Status**: Plausible
**Location**: `wallet/core/src/binding.cpp:93-96` (`set_device`), `wallet/core/src/binding.cpp:151-188` (`next_leaf_for`), `wallet/walletd/src/wallet_signer_setup.cpp:177-344` (`build_bind_signer`), `wallet/walletd/src/wallet_unlock.cpp:187-195` (unlock failure handler)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 72 (Sole whole-tree ownership records and verification)
**Violates security property:** `security-properties.md#single-active-ordinary-signer-per-seed/sole-whole-tree-ownership-records-and-verification`
**In scope of audit?** Yes

## Description
The spec (`#ws-sole-ownership-verification`) requires an ordinary signer to verify, at unlock and before handoff, that its recorded ownership covers `[0, 2^H)` on both branches for its own writer only. walletd puts that check at the point of leaf selection. `set_device(w.device_id, usable_ranges)` installs a range provider. `usable_ranges` returns `{}` unless `has_sole_whole_tree(w)` holds, and with `{}` `next_leaf_for` throws.

The library default fails open. `BindOnceSigner::next_leaf_for` starts from `candidates{LeafRange{0, LEAF_CAPACITY}}` and narrows it only `if (ranges_for_)`. A signer that has a tree provider but no device enrolled therefore treats the whole tree as its own. The header comment (`binding.h:208-209`) says a signer *with* a device enrolled is never given the whole tree. It does not say that a signer *without* one always is.

Today walletd is safe because of three facts the signer cannot check:
1. `build_bind_signer` assigns `w.signer` and calls `set_tree_provider` at lines 177-198, and calls `set_device` only at line 344, after all the ownership checks.
2. Every exception between those lines (`DEVICE_TRANSFER_REQUIRED`, vault missing, `SOLE_DEVICE_CONFLICT`, and others) reaches the `unlock_seed_wallet` catch, which calls `wallet_lock` and resets `w.signer`. In the legacy boot path in `main.cpp` the process exits instead.
3. Unlock runs under `g_wallet_mtx` (`RpcTrace`). The sync tick, which can sign twin sweeps, uses `try_to_lock` on the same mutex, so it cannot see the half-built signer.

Recovery installations return early without `set_device`. They are protected separately because `next_leaf_for` throws `RECOVERY_ONLY` first.

## Attack Scenario and Steps
There is no attack on the shipped code. The hazard is regression-shaped:
1. A future change adds a signing-capable path that builds its own `BindOnceSigner` (an offline tool, a helper or a test-only path compiled into production), or moves a `wait_without_wallet_lock` or callback into `build_bind_signer` before line 344.
2. That signer, or a concurrent tick, calls `bind_and_sign` or `sign_tx` for an ordinary address.
3. `next_leaf_for` returns a leaf from `[0, 2^16)` without consulting any range record. A copied or non-primary installation, or one whose records hold only foreign or partial claims, would then sign.

**Attack Requirements and Assumptions:**
- It requires a code change or a new caller. No current caller can trigger it.

## Impact on Users
None today. It is recorded because the sole-ownership gate depends on construction order and exception cleanup in walletd rather than on the signer, and the signer's default is the permissive one.

## Technical Details / Code Analysis
`wallet/core/src/binding.cpp:151-167`:
```cpp
uint64_t BindOnceSigner::next_leaf_for(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (recovery_destination_)
    throw std::runtime_error("RECOVERY_ONLY: ordinary and end-of-life signing are disabled");
  require_unfrozen(change, index);
  if (!tree_for_)
    throw CursorUnavailable();

  std::vector<LeafRange> candidates{LeafRange{0, LEAF_CAPACITY}};
  if (ranges_for_) {
    const std::vector<RangeRecord> claims = ranges_for_();
    candidates = effective_ranges(claims, device_id_, change);
    ...
```
`wallet/walletd/src/wallet_signer_setup.cpp:177-183` creates the signer and installs the tree provider (so `tree_for_` is set). `set_device` is called only at line 344, after `ensure_sole_device_ranges` at line 325. `wallet/walletd/src/wallet_unlock.cpp:187-195` resets the signer on any failure through `wallet_lock`. Production constructions of `BindOnceSigner` are `wallet_signer_setup.cpp:177`, `handoff_activation.cpp:120` (adopt and persist only, no signing) and `handoff_state.cpp:74` (snapshot only).

## Reproduction
None (static). To confirm: a walletcore unit test that builds a `BindOnceSigner` with `set_tree_provider` and no `set_device`, then calls `next_leaf_for(0, 0)`, returns a leaf instead of throwing `NoLeafRange`. Fault injection in walletd: throw from `ensure_sole_device_ranges` after `w.signer` is assigned, then check that `w.signer` is null afterwards (it is, through `wallet_lock`).

## Recommendations
Make the signer fail closed. Either require a range provider for ordinary leaf selection (throw `NoLeafRange` when `ranges_for_` is unset and `recovery_destination_` is unset), or take the device and range provider in the constructor. Alternatively, build the signer in a local variable and assign `w.signer` only after `set_device`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
