# Bodies served to peers and RPC clients are never re-bound to the header's payloadRoot, and a body read fault on the confirmed-transaction path is reported as "No such transaction"

**Severity**: Info
**Impact**: Whether a served block body matches its header rests entirely on the body store's write protocol and framing hash. No serve path checks it at read time, unlike every state-deriving read of the same store. Separately, an IO fault reading a confirmed transaction's block body is reported to wallet and RPC clients as "No such transaction", the same answer the node gives for a reorged-away transaction.
**Validation Status**: Plausible
**Location**: `node/src/p2p/shim/blockstorage_shim.cpp:33-79` (`BlockManager::ReadBlock` x2, `ReadRawBlock`); `node/src/p2p/net_processing.cpp:1866-1892` (`ProcessGetBlockData` body read); `node/src/node/node_context.cpp:3153-3189` (`GetBlockBody`), `:3121-3150` (`GetConfirmedTx`); `node/src/rpc/node_rpc.cpp:680-713` (`getrawtransaction`), `:730-735` (`getblock`), `:1943-1946` (`getblockstats`). Siblings that do re-bind: `node/src/chainstate/vendor/block_manager_adapter.cpp:14-35`, `node/src/node/node_context.cpp:167-183` (`RequiredBaseFee`), `:3845-3852` (`DeriveCheckedEffects`), `:3881-3917` (`VerifyBlockRootsForAdmission`).
**Found by agent:** sub-property-auditor, batch = security-properties.md#light-client-served-state-matches-the-active-chain/served-data-re-bound-and-faults-surfaced
**Violates security property:** `security-properties.md#light-client-served-state-matches-the-active-chain/served-data-re-bound-and-faults-surfaced`
**In scope of audit?** Yes. The property paragraph covers "any caches or indexes served", and the environment adversary includes IO errors. Part 1 is a verification gap (defense in depth) with no concrete substitution path under the modeled adversary. Part 2 is a concrete served-answer error under an IO fault.

## Description

**Part 1: no read-time re-binding on serve paths.** `BodyStore::ReadBody` (`chainstate/body_store.cpp:138-165`) checks the record's magic, its length bound and the SHA-256 of the payload stored in the frame. That proves the record is intact. It does not prove that the record is this block's body. Only `ComputePayloadRoot(body) == index.payloadRoot` proves that. Every state-deriving consumer of the body store adds that check:
- `DeriveCheckedEffects` (`node_context.cpp:3845-3852`) returns `Mismatch`.
- `RequiredBaseFee` (`:167-183`) reports an IO fault on mismatch.
- `VerifyBlockRootsForAdmission` (`:3891-3917`) returns `TORN`, for the block and for its maturity ancestors.
- The vendored adapter `VendorBlockManager::ReadBody` (`chainstate/vendor/block_manager_adapter.cpp:22-33`) states the invariant as "I5: the body on disk must be the one the header commits to" and refuses on mismatch.

No serve path does:
- P2P `getdata` (`net_processing.cpp:1866-1892`) calls `BlockManager::ReadBlock(block, pos, hash)` or `ReadRawBlock(pos)` in the shim (`blockstorage_shim.cpp:33-79`). These pair the index header with whatever well-framed record is at `pos` and send it.
- `GetBlockBody` (`node_context.cpp:3170-3176`) reads `idx->GetBlockPos()` and returns `DeserializeBlockBody(...)` without recomputing the payload root. It backs `getblock`, `getblockstats`, `GetConfirmedTx`/`getrawtransaction`, `UpdateForReorg`'s tx-index and mempool re-add, and `RebuildBridgeTo`. `RebuildBridgeTo` is protected indirectly, because it compares bridge roots to the header.

So a body that is well framed but belongs to another block would be served as this block's body, with no error and no log. Today, I could not construct a way for the modeled adversary to place one there:
- `WriteBody` fsyncs before the index records the position.
- `RepairTail` refuses to truncate below any committed position (`body_store.cpp:270-300`).
- `RepairBodyStore` refuses when a committed body lies in a file beyond the append cursor (`chainstate/recovery.cpp:46-53`).
- Bit rot inside a record fails the frame hash.

The serve-side guarantee therefore holds by construction of the write side, not by a read-time check. It breaks under any change or fault that makes a committed position hold a different intact record: a missing-file fallback, a mis-restored `blocks/` directory, a filesystem that loses an `ftruncate` while keeping later data, or a glue bug of the kind the vendored adapter's I5 assertion was written to catch.

**Part 2: read fault reported as absence.** `GetConfirmedTx` (`node_context.cpp:3121-3150`) looks up the tx-location index and checks that the block is on the active chain. It then calls `GetBlockBody`. If the body read fails (`m_bodies->ReadBody` returns false, an IO or frame-hash fault), `GetBlockBody` returns false and `GetConfirmedTx` returns false. `getrawtransaction` (`node_rpc.cpp:697-712`) then throws `RPC_INVALID_ADDRESS_OR_KEY "No such transaction (mempool or confirmed)"`. Its help text says that answer means the transaction was "reorged away". The read fault is not logged, does not latch, and cannot be told apart from absence. `getblock` and `getblockstats` likewise turn a read fault into "Block not found". That is at least an error, but it carries the not-found code rather than a storage-fault code.

This is distinct from `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`. That issue is about the index record being missing or stale. Here the index record is correct and the body read fails at serve time.

## Attack Scenario and Steps

Part 2 (environment fault, no remote attacker):
1. Transaction T is confirmed in active block B. The tx-location index maps T to B.
2. A read of B's body fails: EIO on the blk file, or a sector error inside the record so the frame hash fails.
3. A wallet calls `getrawtransaction T`. `GetConfirmedTx` returns false, and the client receives "No such transaction (mempool or confirmed)".
4. The client follows the documented meaning ("reorged away") and treats T as unconfirmed. It may re-broadcast or re-spend logic around it. The node logs nothing. A replay of the active chain would report T as confirmed.

Part 1 (verification gap): no concrete scenario under the modeled adversary. See Description.

**Attack Requirements and Assumptions:**
- Part 2 needs only a local read fault, which the scope's environment adversary includes.
- Part 1 needs a committed position to hold a different intact record. The current write protocol and startup checks prevent that, so Part 1 is reported as fragility.

## Impact on Users

- Part 2: wallets and RPC clients get a wrong answer for a confirmed transaction during a disk fault, with no signal that it is a fault. Consensus state is unaffected.
- Part 1: none today. If the write-side invariant is ever broken, peers would receive bodies that fail their `payloadRoot` check (`SubmitBlock` returns `INVALID` without condemning the header, `node_context.cpp:2853-2857`), and RPC clients would receive a block body that does not belong to the header shown next to it, with no detection anywhere on the serve side.

## Technical Details / Code Analysis

`node/src/p2p/shim/blockstorage_shim.cpp:33-51`: body paired with header, no payload-root check:
```cpp
bool BlockManager::ReadBlock(CBlock& block, const FlatFilePos& pos, const std::optional<uint256>& expected_hash) const {
  ...
    hdr = idx->GetBlockHeader();
  }
  std::vector<uint8_t> body;
  if (!m_bodies->ReadBody(pos, body))
    return false;
  block.SetNull();
  static_cast<CBlockHeader&>(block) = hdr;
  block.m_specie_body = std::move(body);
  return true;
}
```

`node/src/node/node_context.cpp:3168-3176` (`GetBlockBody`): read fault and decode fault both return plain `false`, with no payload-root check:
```cpp
  if (idx->nStatus & BLOCK_HAVE_DATA) {
    const FlatFilePos pos = idx->GetBlockPos();
    if (!pos.IsNull()) {
      std::vector<uint8_t> body_bytes;
      if (!m_bodies->ReadBody(pos, body_bytes))
        return false;
      return specie::tx::DeserializeBlockBody(body_bytes, out);
    }
  }
```

`node/src/node/node_context.cpp:3131-3138` (`GetConfirmedTx`): a fault becomes "not confirmed":
```cpp
  const ::CBlockIndex* idx = m_chainstate->LookupBlockIndex(block_hash);
  if (!idx || !m_chainstate->ActiveChain().Contains(*idx))
    return false;
  specie::tx::BlockBody bb;
  int h = 0;
  if (!GetBlockBody(block_hash.ToString(), bb, h))
    return false;
```

`node/src/rpc/node_rpc.cpp:712`:
```cpp
throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "No such transaction (mempool or confirmed)");
```

Contrast with the sibling `chainstate/vendor/block_manager_adapter.cpp:22-33`, which states and enforces the invariant:
```cpp
    // I5 (harness): the body on disk must be the one the header commits to. ...
        const auto pr = specie::ledger::ComputePayloadRoot(bb);
        const bool match = (std::memcmp(pr.data(), index.payloadRoot.begin(), 32) == 0);
        assert(match && "...");
        if (!match) return false;
```

## Reproduction

None run (no compiler in this environment). Two tests would confirm it, both under `BUILD_TESTING=ON`:
1. Part 2: connect a block containing transaction T, call `NodeContext::SetBodyReadFailForTest(true)` (`node_context.cpp:3833`), then call `getrawtransaction T`. Expected today: "No such transaction". A fix would give a storage-fault error.
2. Part 1: connect blocks B1 and B2, then `BodyStore::TestOverwriteBody(pos(B1), body(B2))` (a well-framed record with a valid frame hash). Call `getblock B1 0` and send a P2P `getdata` for B1. Expected today: B2's body is served under B1's header with no error. Peers that receive it return `INVALID` at `SubmitBlock`'s payload-root check.

## Recommendations

- Recompute `ComputePayloadRoot` and compare it to `index.payloadRoot` in `GetBlockBody` (for the disk branch) and in the P2P shim's `ReadBlock`/`ReadRawBlock`, as the vendored adapter and the state-deriving reads already do. On mismatch, log loudly and refuse to serve. Consider latching the same "block bodies on disk may be corrupt" fatal used by `ReconstructConnectPayload`.
- Give `GetBlockBody` a three-way result (found / absent / fault). Have `GetConfirmedTx`, `getrawtransaction`, `getblock` and `getblockstats` return an internal or storage error on fault instead of "not found" or "No such transaction".

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
