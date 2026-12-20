# Unwired admission and bridge-root verifiers default to MATCH / "sound" in the commit sink and chainstate manager

**Severity**: Info
**Impact**: A ChainstateManager or CoinStateCommitSink built without the admission verifier or the bridge-root verifier reports every block's roots as MATCH and the local bridge state as sound. Such a node would admit blocks to tip selection without the ancestor-body and ring/execution-root check, and would condemn blocks on a bridge mismatch without first proving its own bridge state sound. The shipped node wires both, so this is fragility, not a live bug.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/coin_state_commit_sink_graft.cpp:531-535` (`VerifyRootsForAdmission`), `:223-225` (`OurBridgeProvenSoundBeforeCondemn`), `:441` (disconnect snapshot check); `node/src/chainstate/chainstate_manager.cpp:1272-1279` (`AdmissionVerdictFor`); wiring in `node/src/node/node_context.cpp:486-500`
**Found by agent:** sub-property-auditor, batch = security-properties.md#determinism-and-replay-equivalence
**Violates security property:** `security-properties.md#determinism-and-replay-equivalence/unwired-dependencies-fail-closed`
**In scope of audit?** Yes

## Description

The sub-property has two clauses: every injectable verifier, gate and commit-sink method the live node relies on (a) is wired, and (b) "an absent or default implementation cannot report MATCH, durable, connectable or success."

Clause (a) holds. `NodeContext::Startup` constructs the one production `CoinStateCommitSink` and calls every setter immediately (`node_context.cpp:486-500`): `SetFatalHandler`, `SetBridgeRebuilder`, `SetBridgeRootVerifier`, `SetPayloadReconstructor`, `SetPendingVerifier`, `SetAdmissionVerifier`. No other production code constructs the sink.

Clause (b) does not hold for three defaults:

```
// node/src/chainstate/coin_state_commit_sink_graft.cpp:531-535
AdmissionVerdict CoinStateCommitSink::VerifyRootsForAdmission(const ::CBlockIndex& index) {
  if (m_verify_admission)
    return m_verify_admission(index);
  return AdmissionVerdict::MATCH;
}

// node/src/chainstate/coin_state_commit_sink_graft.cpp:223-225
bool CoinStateCommitSink::OurBridgeProvenSoundBeforeCondemn(const ::CBlockIndex& index, const char* trigger) {
  if (!m_bridge || !m_verify_bridge_root || !index.pprev)
    return true;           // "our bridge is sound" -> proceed to condemn the block
  ...

// node/src/chainstate/coin_state_commit_sink_graft.cpp:440-441 (disconnect)
    bool restored = m_bridge->RestoreTo(BlockHashWord(bh));
    if (restored && m_verify_bridge_root && !m_verify_bridge_root(*parent)) {   // skipped when unwired

// node/src/chainstate/chainstate_manager.cpp:1272-1279
specie::chainstate::AdmissionVerdict ChainstateManager::AdmissionVerdictFor(const ::CBlockIndex* pindex) {
  ...
  if (!m_commit_sink) return V::MATCH;
  if (m_admission_matched.count(pindex)) return V::MATCH;
  const V v = m_commit_sink->VerifyRootsForAdmission(*const_cast<::CBlockIndex*>(pindex));
  if (v == V::MATCH) m_admission_matched.insert(pindex);
```

The neighbouring defaults fail closed, so the permissive ones are inconsistent with the sink's own convention:
- An absent pending verifier never trusts caller-supplied effects ("Fail closed: never trust caller-supplied pending effects without a verifier", `:76-78`).
- An absent reconstructor yields `Unavailable` (`:81-93`).
- An absent bridge rebuilder yields `false` → `ENGINE_POISONED` (`:450-466`).
- `NullVerifier` (aggregates) returns -1, and the history receipt null verifier "never accepts".

`VerifyRootsForAdmission` is load-bearing. It is the only place that re-binds the N maturity-ancestor bodies to their headers' `payloadRoot` before `DeriveV9Transition` reads them to build the ring (`node_context.cpp:3896-3915`). The connect-time path `DeriveCheckedEffects` checks only the block's own `payloadRoot` (`node_context.cpp:3848-3852`). `FindMostWorkCandidate` defers a branch whose verdict is not MATCH (`chainstate_manager.cpp:1305-1309`). With the default, that gate is vacuous.

## Attack Scenario and Steps

No attack on the shipped node. The failure needs a construction path that omits a setter:
1. A future entry point, tool or refactor builds `ChainstateManager` + `CoinStateCommitSink` (for example a reindex or replay utility, or a second chainstate for snapshot validation) and does not call `SetAdmissionVerifier` / `SetBridgeRootVerifier`.
2. The admission gate reports MATCH for every block. A substituted or rotted ancestor body (well-framed record at a wrong position, see `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`) then flows into ring derivation unchecked. The block's `ringRoot` / `executionRoot` / state-root comparison fails at connect, and the block is condemned as invalid rather than the local fault being detected.
3. On a bridge mismatch, `OurBridgeProvenSoundBeforeCondemn` returns true without checking local bridge state, so a local bridge divergence condemns a valid block.

**Attack Requirements and Assumptions:**
- A non-default construction path, plus an environmental fault. Not reachable in the shipped binary.

## Impact on Users

None in the shipped configuration. Recorded because the sub-property explicitly asks that defaults cannot report MATCH or success, and these three do. The rest of the sink fails closed.

## Technical Details / Code Analysis

See the Description. Production wiring (`node_context.cpp:486-500`):

```
  m_sink = std::make_unique<specie::chainstate::CoinStateCommitSink>(*m_commit, *m_state);
  m_sink->SetBridge(m_bridge.get());
  m_sink->SetFatalHandler(...);
  m_sink->SetBridgeRebuilder(...RebuildBridgeTo(&target, true)...);
  m_sink->SetBridgeRootVerifier(...BridgeMatchesCommittedRoot(&target)...);
  m_sink->SetPayloadReconstructor(...ReconstructConnectPayload(...)...);
  m_sink->SetPendingVerifier(...VerifyPendingPayload(...)...);
  m_sink->SetAdmissionVerifier(...VerifyBlockRootsForAdmission(idx)...);
```

## Reproduction

None. Confirming test: construct `CoinStateCommitSink` without `SetAdmissionVerifier` and assert `VerifyRootsForAdmission` returns MATCH. Construct `ChainstateManager` with no sink and assert `AdmissionVerdictFor` returns MATCH. Both follow from the quoted code.

## Recommendations

Make the defaults fail closed. Return `AdmissionVerdict::DEFER` (or a dedicated `UNAVAILABLE`) when `m_verify_admission` is unset or there is no sink. Return `false` from `OurBridgeProvenSoundBeforeCondemn` when a bridge is installed but `m_verify_bridge_root` is not. Treat an unverifiable restored snapshot as not restored. Alternatively, take the verifiers as constructor arguments so an unwired sink cannot be built.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
