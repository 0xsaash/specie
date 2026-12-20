# Unverified Band-3 leaf indices reported by the node are permanently added to a recovery installation's exclusion bitmap, which can exhaust the disaster band

**Severity**: Low
**Impact**: A lying recovery node can fabricate mempool (or unconfirmed-block) inputs that claim disaster-band leaf indices for a victim address. The recovery installation durably adopts those indices into its used-leaf bitmap, cannot remove them, and refuses to evacuate that address once all 16,384 bits are set. As a lesser effect, a single fabricated index permanently downgrades a verified `RESUME` installation to blind-repeat status.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/real_chain_client.cpp:122-145` (`parse_tx_obj`, mempool `leaf_index` taken from a JSON field), `wallet/walletd/src/real_chain_client.cpp:406-410` (`get_mempool`), `wallet/walletd/src/wallet_rpc_recovery_preview.cpp:86-105,133` (`current_recovery_quote`), `wallet/core/src/binding.cpp:273-299` (`adopt_bindings`), `wallet/core/src/recovery_sign.cpp:37-48,77-85` (`sample_recovery_leaf`, `recovery_use`), `wallet/walletd/src/wallet_scan.cpp:23-41,250-254` (`collect_observed_leaves` in `sync_logged`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` "Band-3 leaf allocation excludes every possibly-used leaf" (with "Recovery-only mode is latched before evacuation" and the banded-partition children)
**Violates security property:** `security-properties.md#disaster-recovery-evacuation-never-reuses-a-leaf/band-3-leaf-allocation-excludes-every-possibly-used-leaf/band-3-exclusion-set-is-complete`. The exclusion set takes in node data that is neither verified nor confirmed. The finding also bears on the main property's "no operation, including recovery, strands funds the user controls".
**In scope of audit?** Yes

## Description
In a recovery installation, the exclusion bitmap `U` (`BindOnceSigner::recovery_leaves_`) is the union of journal reservations, imported vault records, chain observations and mempool observations. The union is correct for leaf safety: whatever goes into `U` can never be drawn. But nothing authenticates the chain and mempool observations before they are adopted, and adoption is irreversible:

- **Mempool**: `RealChainClient::get_mempool` → `read_mempool` → `parse_tx_obj`. `leaf_index` is a plain JSON field in the node's `getrawtransaction` reply (`real_chain_client.cpp:142-143`). No signature is parsed or checked. `owner`, `salt` and `amount` are also node-supplied. The only check is that they form a commitment, which any values do.
- `current_recovery_quote` sets one bit in `bits` for every mempool input with `owner == source` and `leaf_index >= 49152` (`wallet_rpc_recovery_preview.cpp:87-98`). It then calls `w.signer->adopt_bindings({}, observations)` (`:103-105`).
- `adopt_bindings` merges the bits into `recovery_leaves_` and `persist()`s them through the recovery journal (`binding.cpp:288-296`). Bits are only ever added. No code path clears them.
- **Blocks**: `sync_logged` → `collect_observed_leaves` adopts the tracker's observed Band-3 leaves on every sync tick, including in recovery mode (`wallet_scan.cpp:33-34,250-254`). Those leaves come from depth-0 blocks whose signatures are never verified. That is the same source as the already-filed `node-fabricated-spend-permanently-raises-leaf-floor`.

Consequences in the recovery installation:
1. **Exhaustion**: `sample_recovery_leaf` throws `RECOVERY_BAND_EXHAUSTED` when `used.count() == 16384` (`recovery_sign.cpp:39-41`). The quote never offers a batch once `bits.all()` (`wallet_rpc_recovery_preview.cpp:133`). This fails closed, as it should for leaf safety. But the address's coins then have no evacuation path. The ordinary signer is lost (the disaster premise) and is in any case disabled on this installation.
2. **Status downgrade**: any adopted bit that the head's recorded coverage does not include makes `recovery_use()` return `BlindRepeat` (`recovery_sign.cpp:82-83`). The next signature commits with `clear_coverage`, so the installation never again qualifies for `RESUME` or a verified recovery handoff.

An honest wallet does not need to trust these indices. A real Band-3 spend of the wallet's own address carries an XMSS signature that the wallet can verify against the owner root it holds. A fabricated one cannot carry a valid signature, because the attacker does not have the key.

## Attack Scenario and Steps
1. The victim's device is lost. The victim runs `preparerecoverywallet` with a fresh destination and points walletd at a node. Per the threat model, the attacker controls that node, or squats its loopback RPC port while the real node is down.
2. When the victim calls `previewrecoverysweep` for a source address `S`, the node's `getrawmempool` returns about 512 fake txids. For each txid, `getrawtransaction` returns 32 inputs with `owner = S`, arbitrary `salt`/`amount`, and `leaf_index` values that together cover 49152..65535.
3. `current_recovery_quote` adopts all 16,384 bits for `S` and persists them in the recovery journal.
4. The victim switches to an honest node. The bits remain. Every later quote for `S` shows no batch, and `sign_recovery_leaf` would throw `RECOVERY_BAND_EXHAUSTED`. The coins at `S` cannot be evacuated by this installation, by its recovery-handoff receivers (the bits travel in the handoff package), or by any installation that imports its vault.

A single fake index (step 2 with one input) is enough for consequence 2.

**Attack Requirements and Assumptions:**
- The attacker is the node the recovery installation queries at least once while it quotes, or while it syncs a fabricated block. This is in scope: "The adversary controls the network and every node the wallet talks to".
- No keys, no mining and no valid signatures are needed.
- The attacker gains nothing. This is a denial-of-funds attack against a victim who is already in a disaster scenario.
- A Tier-2 sole-device reclaim from a different OS account or host remains a hazardous alternative exit (spec Table row 5), so "permanent" is relative to the recovery path.

## Impact on Users
After device loss, the coins at the targeted addresses can no longer be evacuated. Evacuation is the wallet's designed last-resort path. Even one fabricated index permanently removes verified-resumption status, which forces `REPEAT` confirmations and blocks verified recovery handoff. Leaf reuse does not occur, because the failure is in the safe direction. The harm is permanent stranding or degradation caused by transient, unauthenticated node data.

## Technical Details / Code Analysis
`wallet/walletd/src/real_chain_client.cpp:131-145` (mempool input parsing):
```cpp
    need_word(in["owner"], owner, "input owner");
    need_word(in["salt"], salt, "input salt");
    const uint64_t amt = parse_amount(in["amount"]);
    Hash c{};
    if (specie_commit(amt, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
      throw std::runtime_error("getrawtransaction: invalid input opening");
    WInput wi;
    wi.commitment = c;
    wi.owner = owner;
    if (in.exists("leaf_index"))
      wi.leaf_index = parse_leaf_index(in["leaf_index"]);
```
`wallet/walletd/src/wallet_rpc_recovery_preview.cpp:86-105`:
```cpp
  std::set<Hash> pending;
  const auto mempool = recovery_mempool(*w.chain);
  for (const auto& tx : mempool)
    for (const auto& input : tx.inputs) {
      ...
      } else if (*input.leaf_index >= DISASTER_LEAF_BEGIN) {
        if (input.owner == *owner)
          bits.set(*input.leaf_index - DISASTER_LEAF_BEGIN);
        else if (const auto other = w.km->locate_owner(input.owner))
          observations[*other].set(*input.leaf_index - DISASTER_LEAF_BEGIN);
      }
    }
  // Mempool entries may disappear before the next scan. Keep observed indices before returning the quote.
  if (bits != records.leaves)
    observations[*path] = bits;
  if (!observations.empty())
    w.signer->adopt_bindings({}, observations);
```
`wallet/core/src/binding.cpp:288-296` (`adopt_bindings`, union then persist):
```cpp
  const bool observations_changed = merge_recovery_leaves(recovery_leaves_, known);
  ...
  if (owners_changed || merged.added || merged.completed || observations_changed) {
    const bool require_reopen = storage_failed_;
    storage_failed_ = true;
    persist();
    storage_failed_ = require_reopen;
  }
```
`wallet/core/src/recovery_sign.cpp:37-41`:
```cpp
uint32_t sample_recovery_leaf(const RecoveryLeafSet& used) {
  const size_t count = used.size() - used.count();
  if (!count)
    throw std::runtime_error("RECOVERY_BAND_EXHAUSTED: the source has no available disaster leaves");
```
`wallet/core/src/recovery_sign.cpp:82-84` (`recovery_use`):
```cpp
  if (const auto& previous = recovery_journal_->coverage())
    return *previous == recovery_coverage(recovery_leaves_, map_) ? RecoveryUse::Resume : RecoveryUse::BlindRepeat;
  return recovery_leaves_.empty() ? RecoveryUse::First : RecoveryUse::BlindRepeat;
```
The spec (`#ws-wr-cursor-recovery-band-allocation`, `#bx-evac-leaf-selection`) requires excluding "observed chain and mempool leaves". It does not say those observations may be unauthenticated. For the ordinary floor, the spec does require *confirmed* spends (`#ws-anti-rollback-floor`). The code applies neither confirmation nor signature verification to Band-3 observations.

## Reproduction
None (no build toolchain in this container). Suggested test: a `ChainClient` mock whose `get_mempool` returns 512 transactions × 32 inputs with `owner = source` and `leaf_index = 49152 + k`. Open a recovery installation, call `current_recovery_quote`, reopen the signer, and assert `recovery_records_for(source).leaves.all()` and that `sign_recovery_leaf` throws `RECOVERY_BAND_EXHAUSTED`. For the downgrade variant, use one input, then check that `recovery_use()` changes from `Resume` to `BlindRepeat` after an honest-node reopen.

## Recommendations
- Before adopting a disaster-band observation, deserialize the input's wire signature (the node can return raw transactions) and verify it against the owner root and the transaction digest. Adopt only indices taken from signatures that verify. Do the same in `CoinTracker::process_block`, as the sibling issue recommends.
- Alternatively, keep unverified mempool observations in a non-durable "pending exclusion" set that blocks drawing those leaves for the current session without changing the durable bitmap or the coverage. Persist only verified or confirmed observations.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
