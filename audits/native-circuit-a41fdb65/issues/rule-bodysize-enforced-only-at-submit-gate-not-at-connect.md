# Consensus rule `rule:bodysize` is checked only at the `SubmitBlock` entry gate, not at block connect

**Severity**: Info
**Impact**: No verdict differs today. The node's only check of the consensus body-size limit (`MAX_PAYLOAD`) sits in the `SubmitBlock` entry gate, not in block connect, reconstruct or admission. It is also measured on the relayed encoding rather than the producer encoding the spec names. Agreement holds only because every network block passes through `SubmitBlock` and because capacity classes keep real bodies far below the limit.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp:2790-2792` (`SubmitBlock`), `node/src/chainstate/block_commit.cpp:66-80` (`BlockCommit::Connect`, no size gate), `node/src/node/node_context.cpp:3843-3976` (`DeriveCheckedEffects`, `VerifyBlockRootsForAdmission`, `ReconstructConnectPayload`, no size gate), `node/src/chainstate/body_store.cpp:138-152` (`BodyStore::ReadBody` refuses bodies over `MAX_PAYLOAD_BYTES`), `node/src/node/node_context.cpp:2015-2125` (`ConnectAssembledBlock`, no size gate)
**Found by agent:** sub-property-auditor, batch = security-properties.md "Native entry points apply one rule set" children (lines 176-179)
**Violates security property:** `security-properties.md#native-entry-points-apply-one-rule-set/consensus-rules-live-at-block-connect` (line 179): "no consensus rule is enforced only in mempool, relay or template policy, so hand-built blocks get the native verdict the circuit gives."
**In scope of audit?** Yes

## Description
`rule:bodysize` is a consensus rule. The spec says: "A block whose serialized producer body (Def. def:bodygrammar) exceeds MAX_PAYLOAD = 33,488,896 bytes MUST be rejected." `CSM-STATE-MACHINE.md` §1c and the reject-reason table list it as a mandatory reject.

The node enforces it once, in `NodeContext::SubmitBlock`, before any parse. It measures the bytes after the header, which is the relayed encoding, not the producer encoding the rule names. Nothing on the paths that actually give a verdict or a post-state re-checks it:
- `BlockCommit::Connect` (the authoritative connect),
- `DeriveCheckedEffects` (used by both pending-verify and reconstruct-from-disk),
- `VerifyBlockRootsForAdmission` (selection admission),
- `ConnectAssembledBlock` and `GenerateBlock` (local mint).

The only other size check is in the storage layer. `BodyStore::ReadBody` refuses to read a stored body larger than `MAX_PAYLOAD_BYTES`, and its callers treat that as a local I/O fault, not a consensus reject. `ReconstructConnectPayload` raises "unreadable OWN block body" and halts. `RequiredBaseFee` sets `io_err`, and `SubmitBlock` returns `SYSTEM_ERROR`.

So `rule:bodysize` lives in an entry gate, the pattern the sub-property rules out. Today it is masked:
1. Every network block body reaches the node through `SubmitBlock`:
   - P2P full and compact blocks go `ProcessNewBlock` → `m_block_submitter` → `SubmitBlock` (`p2p/shim/validation_shim.cpp:162-176`, `node/peer_stack.cpp:132-135`).
   - RPC `submitblock` calls `SubmitBlock` (`rpc/node_rpc.cpp:980`).
   - The only other code that stages or writes a body is local mint. `ConnectAssembledBlock` is coinbase-only, and `GenerateBlock` is bounded by the template.
2. Capacity classes bound real bodies. At most 512 signatures and 4,095 segments, plus at most 4 release batches with proofs of 512 KiB or less and keys of 256 KiB or less, give bodies of a few MB at most. That is far below 33.5 MB. Earlier runs measured the class-bounded producer body at under 7 MiB (`body-commit-limits-txshape-auth-children.md`, `completeness-limits-release-edge-foldclass-children.md`). The circuit has no byte cap of its own.

## Attack Scenario and Steps
There is no attack on the current code. The fragile scenarios are:
1. A future path stores or stages a body without going through `SubmitBlock`. Examples: a `-loadblock`/reindex importer, a body-fetch path that writes straight to `BodyStore`, or a mint path that skips template truncation. That path would connect an over-`MAX_PAYLOAD` body that every `SubmitBlock`-gated peer rejects. The local node would then halt when it re-reads the body through `ReconstructConnectPayload` (`ReadBody` refuses it), not reject it.
2. A parameter change (a larger class, larger release proofs, or a smaller `MAX_PAYLOAD`) lets a class-valid body exceed `MAX_PAYLOAD`. The relayed measure is `producer − 8 + 4·n_tx`, so it is not the measure the spec defines, and the node would reject or accept on the wrong number. The circuit has no byte cap, so a proof would attest a block the node rejects, or the reverse near the boundary.

**Attack Requirements and Assumptions:**
- Needs a new body-ingest path that bypasses `SubmitBlock`, or a parameter change that makes `MAX_PAYLOAD` binding. Neither exists today.

## Impact on Users
None today. The finding records a structural dependence: the check sits at the entry gate and not in the one authority that decides the block verdict (`CSM-STATE-MACHINE.md` §8, "one authority per verdict"). Its encoding also differs from the spec's. If either masking condition goes away, honest nodes can disagree with each other and with the circuit about a block's validity, or a node can halt on a block it accepted.

## Technical Details / Code Analysis
`node/src/node/node_context.cpp:2783-2792`, the only consensus-level size check, applied to the bytes after the fixed-size header (the relayed body):
```cpp
specie::chainstate::BlockSubmitOutcome NodeContext::SubmitBlock(const std::vector<uint8_t>& block_bytes,
                                                                bool min_pow_checked,
                                                                bool force_processing) {
  using O = specie::chainstate::BlockSubmitOutcome;
  if (block_bytes.size() < CBlockHeader::HEADER_SIZE)
    return O::INVALID;
  const size_t body_start = CBlockHeader::HEADER_SIZE;
  // spec: rule:bodysize
  if (block_bytes.size() - body_start > static_cast<size_t>(specie::consensus::MAX_PAYLOAD_BYTES))
    return O::INVALID;
```
`node/src/chainstate/block_commit.cpp:77-82`, the authoritative connect, which has no size gate:
```cpp
  if (body.empty() || expected_state_root32.size() != 48 || effects.size() < 4)
    return CommitResult::STRUCTURE_FAIL;
  (void)sig_material;
  tx::BlockBody parsed;
  if (!tx::DeserializeBlockBody(body, parsed))
    return CommitResult::STRUCTURE_FAIL;
```
`DeriveCheckedEffects` (`node_context.cpp:3843-3879`) checks `payloadRoot`, `ringRoot`/`executionRoot` and `baseFee`, but not size. `VerifyBlockRootsForAdmission` (`3881-3937`) checks the same plus the ancestor `payloadRoot`s, also not size.

`node/src/chainstate/body_store.cpp:147-152`, the storage-layer cap, which callers turn into a local fault:
```cpp
    const uint32_t size = RLE32(hdr + 4);
    if (size > static_cast<uint32_t>(specie::consensus::MAX_PAYLOAD_BYTES)) {
      std::fclose(f);
      out.clear();
      return false;
    }
```
`ReconstructConnectPayload` (`node_context.cpp:3960-3964`) maps a failed `ReadBody` to `EmitFatalError("connect payload: unreadable OWN block body ...")` and `PO::LocalIoFault`, which leads to `ENGINE_POISONED`.

For comparison, the other `SubmitBlock`-only checks are all re-checked on the connect path:
- `BridgeOpsWithinCeiling` and `NoTxAfterBridgeOp`: `DeriveV9Transition` and `PrescreenBody`.
- The release height check: `PrescreenBody`.
- The capacity class: `DeriveV9Transition`, with the real matured count.
- Signatures: `Connect`.
- nBits, MTP and future time: `AcceptBlockHeader` → `ContextualCheckBlockHeader`.
- Version and `rulesVersion`: `CheckBlockHeaderFields`.

`rule:bodysize` is the only one with no connect-side counterpart.

## Reproduction
None. To confirm by test, use a `SPECIE_TEST_SEAMS` unit test:
1. Stage a pending payload via `CoinStateCommitSink::SetPendingPayload` for a header whose body is a valid block padded past `MAX_PAYLOAD_BYTES`. A shrunken `MAX_PAYLOAD_BYTES` build makes this practical.
2. Call `ActivateBestChain`. Expect connect to succeed (`COMMITTED`).
3. Restart, or evict the pending entry, so that connect of a child goes through `ReconstructConnectPayload` → `ReadBody`. Expect a fatal halt instead of a reject.

## Recommendations
- Enforce `rule:bodysize` in the verdict authority: in `DeriveCheckedEffects` (and so in admission), or at the top of `BlockCommit::Connect`.
- Measure the producer-body length the spec defines, not the relayed byte count.
- Keep the `SubmitBlock` check as an early DoS gate only.

## Validation Information
