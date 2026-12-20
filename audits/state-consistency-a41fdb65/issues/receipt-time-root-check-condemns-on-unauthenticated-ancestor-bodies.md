# Receipt-time ring/execution-root check durably condemns a block using ancestor bodies that are never re-bound to their headers

**Severity**: Low
**Impact**: If an ancestor's stored body is frame-valid but is not that block's body (for example, `blocks/` restored or copied from another node, or a misdirected write on a misbehaving device), `SubmitBlock` durably marks an honest child block and its subtree `BLOCK_FAILED_VALID`. The local fault becomes a permanent verdict that survives fixing the store. The admission and connect paths were designed to park in this situation, not condemn.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`SubmitBlock` lines 2917-2936, `ComputeRingTransition` lines 3192-3244, `GetBlockBody` lines 3153-3190, `Startup` tip-body check lines 648-659 and bridge agreement lines 801-823); compare `VerifyBlockRootsForAdmission` lines 3881-3937 and `DeriveCheckedEffects` lines 3843-3879
**Found by agent:** sub-property-auditor, batch = security-properties.md#storage-fault-handling (with #block-index-validity-flags-and-invalidity-marking)
**Violates security property:** `security-properties.md#storage-fault-handling/faults-are-never-verdicts` and `security-properties.md#block-index-validity-flags-and-invalidity-marking/disposition-polarity` (also `#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/operator-repair-procedures/partial-or-mixed-datadirs-detected`)
**In scope of audit?** Yes. The environment (storage faults) is an in-scope adversary, and condemnation must reflect only facts about the block.

## Description

Three sibling paths derive a block's parent-relative roots (`ringRoot`, `executionRoot`, `baseFee`) from the maturity window of ancestor bodies read through `GetBlockBody` → `BodyStore::ReadBody`. `ReadBody` checks only the frame magic, the length and the content SHA-256 of the record at the indexed position. RESTART-RECOVERY.md says: "`ReadBody` itself does not [compare the payloadRoot]". The three paths treat that read differently:

| Path | Re-binds each ancestor body to its header's `payloadRoot`? | On mismatch |
|---|---|---|
| `VerifyBlockRootsForAdmission` (selection) | Yes, lines 3896-3913 → TORN | drop, never condemn |
| `DeriveCheckedEffects` (connect) | No | `PayloadOutcome::Mismatch` → BODY_MISMATCH → park |
| `SubmitBlock` (receipt) | **No** | `MarkHeaderFailedOnStructuralReject` → `InvalidBlockFound` → durable `MarkFailedAtomic` |

CSM-STATE-MACHINE.md §1c explains why the admission verdict re-checks ancestors: "a present-but-wrong ancestor yields TORN/DEFER (our fault) and can never mis-condemn an honest child as LIE". The receipt path condemns in exactly the case that rationale guards against. Once the header is indexed (headers-first sync, or an earlier body-less announcement), `InvalidBlockFound` writes a durable FAILED row and `F` mark. It also marks the whole descendant subtree failed in RAM, which is re-derived on every restart.

Startup does not detect a wrong-but-frame-valid body either:
- The tip-body check (lines 648-659) only requires `ReadBody` to succeed.
- The bridge agreement check (lines 801-823) recomputes the tip's bridge-op digest from the stored body. When neither the real nor the substituted body carries bridge operations, both digests are zero and the check passes.

## Attack Scenario and Steps

This is an environment or operator-procedure scenario, not a peer attack.

1. An operator restores `<datadir>/blocks` from a backup, or copies it from another node on the same network, while keeping `blockdb`/`coinstate`. Mixed datadirs are part of the property's repair-procedure leaf. Alternatively, a device misdirects a write. The index rows now point at frame-valid records that hold other blocks' bodies.
2. `RepairBodyStore` passes, because the committed positions hold valid frames within file size. The tip body is readable, and the bridge check passes (no bridge ops at the tip). Startup succeeds.
3. A peer relays the next honest block X whose header the node already indexed. `SubmitBlock` calls `DeriveV9Transition(parent, ...)`. The ring is built from the wrong ancestor coinbases, so `ringRoot != h.ringRoot`, and `MarkHeaderFailedOnStructuralReject(X)` runs. X is in the index, so `InvalidBlockFound(X)` marks X and all its descendants FAILED and persists X's mark.
4. The node is stuck below X. After the operator repairs `blocks/`, the durable FAILED mark remains, so the honest chain stays rejected until someone diagnoses it and runs `reconsiderblock`.

**Attack Requirements and Assumptions:**
- A local store inconsistency is required (mixed or restored datadir, or misdirected write). A remote attacker cannot cause it.
- X's header must already be indexed for the condemnation to be durable. Otherwise it only enters the RAM pre-index reject cache.

## Impact on Users

A node operator who makes a plausible repair mistake ends up with a node that permanently rejects the honest chain. The rejection is recorded as a consensus verdict, not a local fault. No wrong state is served, so this is a liveness-and-flag-integrity problem. It is filed because the validity flag no longer reflects a fact about the block itself, which is the polarity rule the spec makes normative.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:2917-2936` (`SubmitBlock`):

```cpp
  if (parent->HaveNumChainTxs()) {
    uint384 ringRoot, execRoot;
    bool io_err = false;
    if (!DeriveV9Transition(parent, height, bb, effects, ringRoot, execRoot, &io_err)) {
      if (io_err)
        return O::SYSTEM_ERROR;
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
    if (ringRoot != h.ringRoot) {
      if (!m_chainstate->MarkHeaderFailedOnStructuralReject(self_hash))
        return O::SYSTEM_ERROR;
      return O::INVALID;
    }
```

`node/src/node/node_context.cpp:3216-3221` (`ComputeRingTransition`). Ancestor bodies are used without a `payloadRoot` check:

```cpp
    if (!GetBlockBody(a->GetBlockHash().ToString(), abb, ah)) {
      if (a->nHeight > 0) { if (io_error) *io_error = true; return false; }
    } else {
      for (uint32_t j = 0; j < abb.coinbase.size(); ++j) { ... CoinbaseCommitment(...) ... }
```

`node/src/node/node_context.cpp:3896-3913` (`VerifyBlockRootsForAdmission`). The sibling that does re-bind:

```cpp
      const auto apr = specie::ledger::ComputePayloadRoot(abb);
      if (std::memcmp(apr.data(), a->payloadRoot.begin(), 32) != 0)
        return V::TORN;
```

`RequiredBaseFee(*m_bodies, parent, ...)` reads the parent body on the same receipt path, and the baseFee mismatch branch (line 2911) also condemns. I did not check whether `RequiredBaseFee` re-binds the parent body.

## Reproduction

None (no build environment). Suggested test: in a `node_context_tests` fixture, mine N+2 blocks, then overwrite one maturity-window ancestor's record with another block's frame-valid record of equal length (or swap two rows' `nFile/nDataPos`). Index the next block's header, submit its body, and assert that the block is not `BLOCK_FAILED_VALID` and that `SubmitBlock` returns `SYSTEM_ERROR`.

## Recommendations

Route the receipt-time check through the same ancestor authentication as `VerifyBlockRootsForAdmission`: re-check each maturity-window ancestor body (and the parent body used for `baseFee`) against its header's `payloadRoot`, and return `SYSTEM_ERROR` on a mismatch instead of condemning. This also follows CSM §8, "one authority per verdict". At startup, check the tip body's `payloadRoot` against the tip header, not just frame validity.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
