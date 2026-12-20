# Shutdown stops the fold producer before the P2P stack, and any block connected in that window restarts it

**Severity**: Info
**Impact**: On a `-prove` node, the shutdown step meant to quiesce the aggregate producer can be undone. The producer then keeps proving, writing aggregates, advancing its trailing coin state and pointer, and driving chain activation after shutdown has "stopped" it, and after the history worker is stopped. No lasting divergence was found, because startup re-derives or reconciles every store involved. The quiescence ordering the design claims does not hold as written.
**Validation Status**: Plausible
**Location**: `node/src/node/init.cpp` `Shutdown()` lines 300-312; `node/src/node/node_context.cpp` `StartProducerThread()` 4790-4795, `StopProducerThread()` 4797-4807, `DriveProducer()` 4686-4696, `UpdateForReorg()` 5146-5147, the `SubmitBlock`/connect tail 2114-2115, `~NodeContext()` 391-397
**Found by agent:** sub-property-auditor, batch = security-properties.md "Durable write ordering across stores" children (A-D)
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/shutdown-quiescence-and-ordering`
**In scope of audit?** Yes. The sub-property requires each background writer, the fold producer and its pointer included, to be stopped and drained before the stores it reads or writes are closed, with nothing persisting after the final chain flush.

## Description

`specied`'s shutdown sequence (`init.cpp:300-312`) runs in this order:

1. Stop the RPC server.
2. Call `node->StopProducerThread()`.
3. Stop the P2P stack (`peer_stack->Stop()`, which joins the message-handler thread).
4. Destroy the `NodeContext`. Its destructor stops release admission, then the history worker, then calls `StopProducerThread()` again.

`StopProducerThread()` sets `m_producer_stop = true`, interrupts the fold client and joins the thread. Nothing prevents a restart. `StartProducerThread()` restarts the thread whenever it is not joinable, and resets the stop flag:

```cpp
// node_context.cpp:4790-4795
void NodeContext::StartProducerThread() {
  if (m_producer_thread.joinable())
    return;
  m_producer_stop.store(false);
  m_producer_thread = std::thread([this] { ProducerThreadLoop(); });
}
```

`DriveProducer()` calls it on every tip change of a proving node. It checks neither a shutdown flag nor the fatal latch:

```cpp
// node_context.cpp:4686-4696
void NodeContext::DriveProducer(const ::CBlockIndex* new_tip) {
  if (!m_prove || !new_tip || !m_agg_store || !m_fold_client)
    return;
  StartProducerThread();
  ...
}
```

`DriveProducer` runs at the end of every tip move: `UpdateForReorg` at line 5147, and the single-block connect tail at line 2115. Between step 2 and step 3, the P2P message-handler thread is still running. A block or header received in that window reaches `NodeContext::SubmitBlock` → activation → `UpdateForReorg`/connect tail → `DriveProducer`, and the producer thread is live again with `m_producer_stop == false`.

The restarted producer then runs a full `ProduceBundleUpTo` pass. That pass can:
- write aggregates through `CommitAggregate`;
- advance and checkpoint the producer's trailing coin state, and write the producer pointer;
- call `ReconsiderCoverage` and `ActivateBestChain`, which connect more blocks and run `UpdateForReorg`, which in turn calls `DriveFrontier` and `NotifyHistory`.

All of this can continue through step 3 and into the destructor. The destructor stops the history worker before the producer, so blocks the producer connects there are never followed by history. The thread is only finally joined by the destructor's second `StopProducerThread()`, before members are destroyed, so no store is used after it is closed.

## Attack Scenario and Steps

No adversary is needed. This is environment timing during a normal operator shutdown.

1. Run a `-prove` node with P2P enabled.
2. Send SIGTERM (or call RPC `stop`). `Shutdown()` stops RPC, then stops the producer.
3. Before `peer_stack->Stop()` joins `msghand`, a peer delivers a block that extends the tip. The node connects it and calls `DriveProducer`, which restarts the producer thread.
4. The producer folds, commits aggregates and its trailing state, and may activate further blocks. It does this while the P2P stack is torn down and after the destructor has stopped the history worker.
5. Shutdown completes. The history store is behind the committed tip, and the producer pointer and aggregates reflect work done after the "stop".

**Attack Requirements and Assumptions:**
- Requires a proving node (`-prove`/`-provemock`) and a block or coverage event in the shutdown window. Peers can supply blocks at will, so the window is reachable but short.
- Startup reconciliation covers every resulting state, so no lasting divergence follows:
  - the history archive is re-authenticated against the header ancestry;
  - the producer pointer is probe-checked and rebuilt;
  - aggregates are re-verified and the cursor is re-derived;
  - block connects are ordinary committed tips.

## Impact on Users

No persistent state divergence was identified. The defect is that the documented quiescence point does not exist for the producer. Background chain-mutating work (aggregate writes, producer trailing checkpoints, block activation) continues after shutdown has started and after peer writers (the history worker) are stopped. Correctness therefore rests on two other mechanisms: the destructor's second join, and startup reconciliation of every store the producer touches. A future change that persists something during that window without a startup reconciler would silently diverge. Examples: a new producer-owned record, or history persisted from the producer's activation path.

## Technical Details / Code Analysis

- `init.cpp:303` `if (state.node) state.node->StopProducerThread();` runs before `init.cpp:304` `state.peer_stack->Stop();`.
- `StopProducerThread` (4797-4807) sets `m_producer_stop`, calls `m_fold_client->InterruptForShutdown()` and joins. It does not set a sticky "shut down" state that `StartProducerThread` would honour.
- `StartProducerThread` (4790-4795) unconditionally clears `m_producer_stop`.
- `DriveProducer` (4686-4696) is called from `UpdateForReorg` (5147) and from the connect tail (2115), both reachable from P2P block submission.
- `~NodeContext` (391-397) stops release admission, then the history worker, then the producer, so a producer restarted in the window outlives the history worker.
- The producer loop (`ProducerThreadLoop` 4835-4883, `ProduceBundleUpTo` 4885-) calls `ReconsiderCoverage`/`ActivateBestChain`/`UpdateForReorg` under `cs_main`. It is not gated by `ShutdownWasRequested()` or by the fatal latch.

## Reproduction

None (no build environment). Suggested test, using `node_context_tests` with `SPECIE_TEST_SEAMS`:
1. Build a `-provemock` `NodeContext`.
2. Call `StopProducerThread()`.
3. Submit a block that extends the tip (as P2P would).
4. Assert that `m_producer_thread.joinable()` is false. Today it is true: the thread was restarted.

A crash-matrix variant: kill the process after the restarted producer writes its pointer but before destruction, and check that startup reconciles. That run is expected to pass, which confirms the Info rating.

## Recommendations

Make the producer stop sticky. Add a `m_producer_shutdown` flag that `StopProducerThread` sets and `StartProducerThread`/`DriveProducer` honour, or have `DriveProducer` return when `ShutdownWasRequested()`. Alternatively, stop the P2P stack before the producer in `Shutdown()`. In the destructor, stop the producer before the history worker, so that no producer-driven activation runs after history stops following the tip.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
