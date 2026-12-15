# Node specifications

These documents describe node behavior. The [consensus specification](../../docs/spec/specie-data-structures-spec.tex) defines protocol validity.

| Document | Scope |
|---|---|
| [ChainstateManager](CSM-STATE-MACHINE.md) | Block disposition, fork choice and recovery |
| [Node orchestration](NODE-ORCHESTRATION.md) | Startup, block submission and subsystem sequencing |
| [Restart recovery](RESTART-RECOVERY.md) | Durable records, reload paths and focused tests |
| [Durable write ordering](DURABLE-WRITE-ORDERING.md) | Cross-store write sequence and recovery map |
| [Reorg effects](REORG-EFFECTS.md) | Local state reconciliation across branch changes |
| [Fold producer](FOLD-PRODUCER-STATE-MACHINE.md) | The node's witness and aggregate production path |
| [Proof handling](PROOF-HANDLING-SPEC.md) | Aggregate relay, adoption and coverage policy |
| [Relayed block-body format](BLOCK-BODY-WIRE-FORMAT.md) | Peer body framing, decode bounds and `payloadRoot` items |
| [Bridge-in relayer and release mempool](BRIDGE-IN-RELAYER.md) | Release-batch relay and admission, template policy, RPCs and the relayer daemon |
