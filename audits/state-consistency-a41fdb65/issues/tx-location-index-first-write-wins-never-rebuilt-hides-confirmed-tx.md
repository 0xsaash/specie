# Tx-location index is never rebuilt after a crash, and its first-write-wins insert lets a stale record permanently hide a confirmed transaction

**Severity**: Low
**Impact**: After a crash (or a logged index write/erase failure) around a block connect or reorg, `getrawtransaction` reports a transaction that is confirmed on the active chain as "No such transaction". The index never repairs itself, and nothing detects the divergence.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`UpdateForReorg` 5066-5175, `PersistTxLocations` 3037-3073, `IndexConfirmedBlock` 3093-3109, `GetConfirmedTx` 3121-3150); `node/src/storage/block_db.cpp` (`WriteTxLocations` 229-245, `EraseTxLocations` 253-266)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#reorganization-correctness/off-root-reorg-effects-reconciled`
**Violates security property:** `security-properties.md#reorganization-correctness/off-root-reorg-effects-reconciled` (the transaction-location index is not reconciled to the new active branch)
**In scope of audit?** Yes. The sub-property names the transaction-location index explicitly, and the property paragraph covers "any caches or indexes served" and crashes "at any point".

## Description
The transaction-location index maps a txid to a block hash. It lives in BlockDB and is the only source `GetConfirmedTx` (and so the `getrawtransaction` RPC) uses for confirmed transactions. It is maintained in exactly three places, all of which run after the chain commit and outside it:
- `IndexConfirmedBlock` on the mint paths (`node_context.cpp:2113, 2387`);
- `UpdateForReorg`, for each connected block (`:5141`), and `PersistTxLocations(..., erase=true)` for each disconnected block (`:5089`).

Three properties combine:
1. **No rebuild.** Nothing re-derives the index at startup or after a fault. `grep` finds no other caller of `WriteTxLocations`, `EraseTxLocations` or `IndexConfirmedBlock`. RESTART-RECOVERY.md only lists "`ReadTxLocation` on demand".
2. **Failures are only logged.** `PersistTxLocations` catches every exception and logs "auxiliary lookup index, continuing" (`:3062-3072`). If `GetBlockBody` fails for a disconnected or connected block, `UpdateForReorg` skips the erase or the write without any log (`:5088`, `:5138`).
3. **First write wins.** `WriteTxLocations` writes a key only if it does not already exist (`block_db.cpp:240-242`: `if (!m_impl->db.Exists(key)) batch.Write(key, bh);`). A stale record that names an abandoned block is therefore never overwritten by the block that now confirms the same txid. The txid depends on height only through the signing-domain schedule (`tx/transaction.cpp:440-447`), so a transaction re-mined on the competing branch at a nearby height has the same txid.

The spec's mitigation covers only one direction. `GetConfirmedTx` filters out a record whose block is off the active chain (`:3132-3134`, REORG-EFFECTS `tx-index`), so a stale record is never reported as confirmed. Nothing handles the opposite case, a missing or blocked record for a transaction that is confirmed. A replay of the active chain would index it; the node reports it as absent.

## Attack Scenario and Steps
Fault-driven (environmental adversary), with an optional miner to re-mine the transaction.

**Path 1 (crash after a commit):**
1. The node connects block N (linear, peer path) or reorganizes onto a branch containing N. `ConnectTip` commits durably (index entry and tip pointer, synced).
2. The process is killed (OOM, power loss, `kill -9`) before `UpdateForReorg` / `IndexConfirmedBlock` writes N's tx locations. The window is the rest of the activation (possibly several more blocks in a reorg) plus `UpdateForReorg`.
3. On restart the durable tip is N, and `pre_tip == post_tip`, so `UpdateForReorg` does not run for N (`node_context.cpp:839-853`). No code re-indexes N.
4. `getrawtransaction <txid of a tx in N>` → mempool miss → `ReadTxLocation` miss → "No such transaction (mempool or confirmed)", permanently.

**Path 2 (stale record blocks the re-mined copy):**
1. Transaction X is confirmed in block A at height h, and X→A is written.
2. A reorg (or `invalidateblock`) disconnects A. The erase of X→A does not happen because of a crash after the durable disconnect, a logged `EraseTxLocations` failure, or a `GetBlockBody` failure for A (silently skipped at `:5088`).
3. X is re-admitted (live path) or re-broadcast, and a miner includes it in block B on the active chain at a height with the same signing domain, so the txid is the same.
4. `IndexConfirmedBlock(B)` → `WriteTxLocations` finds the key X already present and skips it. The record stays X→A.
5. `GetConfirmedTx(X)`: A is not on the active chain → false. X is reported as non-existent while it is confirmed in B, permanently (until A returns to the active chain).

**Attack Requirements and Assumptions:**
- A crash at a specific window, or an IO error on an unsynced auxiliary write. Both are in the audit's environmental adversary model.
- Path 2 additionally needs the same transaction to be confirmed again on the new branch. That is the normal outcome after a reorg, since disconnected transactions are re-admitted to the mempool.
- No consensus state is affected. Only the served index diverges.

## Impact on Users
Wallets, exchanges or indexers that use `getrawtransaction` to confirm deposits or withdrawals see a confirmed transaction as unknown. They may re-broadcast it, wait forever, or double-pay off-chain. The node gives no warning, and a resync is the only repair. No consensus or coin-state divergence results.

## Technical Details / Code Analysis
`node/src/storage/block_db.cpp:229-245`:
```cpp
void BlockDB::WriteTxLocations(const std::vector<std::array<uint8_t, 48>>& txids,
                               std::span<const uint8_t> block_hash32) {
  ...
  for (const auto& id : txids) {
    const auto key = TxLocKey(id);
    if (!m_impl->db.Exists(key))
      batch.Write(key, bh);          // first write wins; a stale record is never replaced
  }
  m_impl->db.WriteBatch(batch, false);  // unsynced
}
```
`node/src/node/node_context.cpp:5084-5111` (disconnected leg of `UpdateForReorg`):
```cpp
    if (GetBlockBody(hh, db, h)) {
      PersistTxLocations(hh, db, static_cast<uint64_t>(h), true);   // erase only if body readable
      ...
    }
    UnindexBlock(hh);  // REORG-EFFECT-CELL: tx-index  (RAM only)
```
`node/src/node/node_context.cpp:5133-5143` (connected leg):
```cpp
    if (GetBlockBody(hh, cb, h)) {
      if (m_mempool) m_mempool->RemoveForBlock(cb.txs);
      IndexConfirmedBlock(hh, p->nHeight, cb);                        // skipped silently on read failure
    }
```
`node/src/node/node_context.cpp:3056-3072`: write and erase exceptions are caught and only logged.
`node/src/node/node_context.cpp:839-853`: on restart, `UpdateForReorg` runs only if startup activation moves the tip, so effects lost before the crash are never replayed.
`node/src/node/node_context.cpp:3121-3134`: `GetConfirmedTx` reads only the durable record and returns false when the named block is off the active chain. There is no fallback scan.

## Reproduction
None (no toolchain in this container). Suggested tests:
- Crash matrix: add a `MaybeKill` point after `CommitConnect` in a peer-path connect and before `UpdateForReorg`. Restart and assert `GetConfirmedTx` finds every transaction in the tip block. Expected today: it fails.
- Stale-record blocking: connect A containing X; set `m_test_fail_txloc` (the existing seam in `block_db.cpp:257`) for the erase; reorg to a branch whose block B contains X at the same domain height; clear the seam. Assert `GetConfirmedTx(X)` returns B. Expected today: it returns false, because `WriteTxLocations` skipped the existing key.

## Recommendations
- Make `WriteTxLocations` overwrite (or overwrite when the existing record's block is not on the active chain). That way the block confirming the txid on the active branch always wins.
- At startup, re-index the transactions of the last K active-chain blocks (or of every block above the last durably recorded index height) so a crash window cannot leave confirmed transactions unindexed. Alternatively, record an "indexed through (height, hash)" marker in the same batch as the locations and reconcile against it.
- Optionally, have `GetConfirmedTx` fall back to scanning the bodies of recent active blocks when a record is missing or stale.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
