# Shim ProcessNewBlockHeaders calls the live AcceptBlockHeader directly, bypassing the fatal-error latch the live entry point enforces

**Severity**: Info
**Impact**: After the chainstate has latched a fatal error and is supposed to be halted, peers can still add headers to the live in-memory block index and move the best header. This mutates node state that the lifecycle declares frozen, through a shell entry point rather than the node's serialized, latch-checking entry.
**Validation Status**: Plausible
**Location**: `node/src/p2p/shim/validation_shim.cpp:113-158` (`ChainstateManager::ProcessNewBlockHeaders`); `node/src/chainstate/chainstate_manager.cpp:78-170` (`AcceptBlockHeader`), 173-182 (`ProcessNewBlockHeader`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-bitcoin-shell-integration (B)
**Violates security property:** `security-properties.md#vendored-bitcoin-shell-integration/shell-originated-mutation-goes-through-the-node-lifecycle`
**In scope of audit?** Yes

## Description
The live manager's single-header entry point refuses all work once a fatal error is latched:
```cpp
// node/src/chainstate/chainstate_manager.cpp:173-182
bool ChainstateManager::ProcessNewBlockHeader(const ::CBlockHeader& header,
                                              specie::validation::ValidationState& state) {
  if (HadFatalError()) {
    state.Error("chainstate halted after fatal error");
    return false;
  }
  ::CBlockIndex* pindex = AcceptBlockHeader(header, state);
  ...
```
Every other live mutator (`ActivateBestChain` 386, `InvalidBlockFound` 569, `ConnectTip` 749, 828, `InvalidateBlock` 1054, `ReconsiderBlock` 1163) has the same guard. The shim, which serves the vendored net_processing for `headers` and `cmpctblock` messages, does not go through `ProcessNewBlockHeader`. It calls the lower-level `AcceptBlockHeader` directly and does not check the latch:
```cpp
// node/src/p2p/shim/validation_shim.cpp:113-129
bool ChainstateManager::ProcessNewBlockHeaders(std::span<const CBlockHeader> headers,
                                               bool min_pow_checked,
                                               BlockValidationState& state,
                                               const CBlockIndex** ppindex) {
  if (!min_pow_checked) { ... return false; }
  LOCK(::cs_main);
  const CBlockIndex* last = nullptr;
  for (const CBlockHeader& h : headers) {
    specie::validation::ValidationState vstate;
    ::CBlockIndex* idx = m_live->AcceptBlockHeader(h, vstate);
    ...
  }
  ...
  m_best_header = const_cast<CBlockIndex*>(m_live->GetBestHeader());
  return true;
}
```
`AcceptBlockHeader` inserts the header into `BlockManager`'s index, raises it to `BLOCK_VALID_TREE`, and updates the live best header. After a fatal latch, the node continues to grow and reshape its header tree from peer input. The fatal-error contract ("chainstate halted") says the in-memory chainstate should be frozen for diagnosis and shutdown.

## Attack Scenario and Steps
1. Some local fault latches a fatal error (for example a storage write failure in `ConnectTip`). Remote peers stay connected until shutdown completes, or indefinitely if the node is configured not to abort.
2. A peer sends `headers` messages that pass `min_pow_checked` (valid PoW headers, for example a real competing branch).
3. The shim accepts them into the live index and updates `m_best_header`. Through the block-download logic, net_processing then requests their bodies. `ProcessNewBlock` → `SubmitBlock` is latch-checked further down, so bodies are refused, but header state keeps changing.

**Attack Requirements and Assumptions:**
- Requires the node to already be in the fatal-latched state. The attacker cannot cause the latch.
- Headers need valid PoW (anti-DoS gate), so this is not a cheap memory-exhaustion vector beyond what normal operation allows.
- No consensus state (tip, coin state, bridge) changes, because activation is latch-guarded.

## Impact on Users
Low. Post-mortem state (best header, header tree) may differ from the state at the moment of the fault, which complicates diagnosis. The node also keeps doing header-sync work while halted. It is a contract inconsistency between the two header entry points.

## Technical Details / Code Analysis
See the snippets above. `HadFatalError()` is checked in seven live mutators (`chainstate_manager.cpp` lines 175, 386, 569, 749, 828, 1054, 1163) and is absent from `AcceptBlockHeader` (78-170), which is the function the shim calls. `NodeContext::HadFatalError()` (`node_context.cpp:213-214`) also includes kernel notifications. Neither form is consulted by the shim.

## Reproduction
None. To confirm: a unit test that latches a fatal error on a `ChainstateManager` (as the existing fatal-latch tests do), builds the shim around it, calls `shim.ProcessNewBlockHeaders({valid_header}, true, state)`, and asserts that `live.LookupBlockIndex(valid_header.GetHash())` is now non-null and `GetBestHeader()` moved. This is the observable bypass.

## Recommendations
In the shim's `ProcessNewBlockHeaders`, return `state.Error("chainstate halted after fatal error")` when `m_live->HadFatalError()` is true. Alternatively, add the guard to `AcceptBlockHeader` itself, so every caller inherits it.

## Validation Information

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
