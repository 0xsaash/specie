# Mainnet genesis is pinned in the node but absent from the fold's genesis-network table, so no mainnet block above AGG_LAG can be proven or verified

**Severity**: Info
**Impact**: If this build ships as is, mainnet halts at height AGG_LAG (6). Node-valid mainnet blocks at height 7 and above can never get an aggregate: no prover can fold them, every aggregate fails verification with rc 5, and `-aggproof` cannot be disabled on mainnet.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/network_pins.rs:17-23, 52-58`; `prover/fold/specie-fold/src/canonicity.rs:56-94` (`c_pin_network_from_genesis`); `prover/fold/specie-fold/src/abi.rs:164-177` (`verify_aggregate_impl`); `prover/fold/specie-fold/src/fold_core.rs:545-560` (`prove_step`); `node/src/chainstate/chainparams.cpp:35, 145-171`; `node/src/node/init.cpp:347-362`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#aggregate-public-input-binding-agreement` (with `#capacity-class-agreement`, `#bridge-operation-agreement`, `#history-accumulator-agreement`)
**Violates security property:** `security-properties.md#aggregate-public-input-binding-agreement/external-verifier-bindings` (the node supplies and checks `network_id` derived from its own genesis identifier). It also bears on `security-properties.md#completeness-every-node-accepted-block-is-provable`.
**In scope of audit?** Yes. It is a completeness gap: node-valid blocks on a designated network that no honest prover can prove. It is recorded at Info because the fold's own source and tests describe it as a deliberate pre-launch fail-closed state ("Mainnet's genesis is not cut yet").

## Description
The native node and the fold disagree about whether mainnet has a genesis.

- **The node pins one.** `CMainParams` builds a mainnet genesis header and asserts its hash equals `MAINNET_GENESIS_HASH = 45da9790…306c` (`chainparams.cpp:35, 158-167`).
- **The fold has none.** Its table maps `Network::Mainnet` to `None` (`network_pins.rs:19-22`).

That table is the only source of truth for the genesis-to-network binding, and it is used in three places:
- **In-circuit.** `c_pin_network_from_genesis` builds one-hot selector rows only for networks with a pinned id (`canonicity.rs:62-68`). An `id_initial` equal to the mainnet genesis id matches no row, so `sel_sum == 1` cannot be satisfied and no aggregate can exist for a chain rooted at the mainnet genesis.
- **Prover.** `FoldCore::prove_step` resolves the network from the genesis id groups and returns `ProveError::UnpinnedGenesis` for the mainnet genesis (`fold_core.rs:545-560`). That maps to a deterministic prove failure, which is a halt.
- **Node-side verifier.** `verify_aggregate_impl` calls `network_of_genesis(gid_arr).ok_or(5)?` (`abi.rs:166`). For the mainnet genesis id it returns rc 5, which `ClassifyAggCoverage` maps to `Invalid`.

On mainnet, `-aggproof` defaults to on and cannot be turned off (`init.cpp:355-362`). Every block at height N > AGG_LAG needs a verified aggregate at some ancestor height ≥ N - AGG_LAG. None can be produced or verified, so the native node accepts blocks 7+ by its own rules while the aggregate side can never attest them. In the audit's terms, these are node-accepted blocks that no honest prover can prove.

Mainnet and testnet share ring depth 7, so they share the pinned fold VK (`fold_vk.hpp:FoldVkFor`). The table is welded into that circuit. Adding mainnet therefore needs a VK re-bake, which could be folded into the already-known pending rebake (23/59/62). Nothing at startup flags the mismatch: `CheckFoldVkDigest` and `CheckReleaseProfilePin` pass, and the node starts and mines mainnet until height 6.

## Attack Scenario and Steps
No attacker is needed. This is a configuration disagreement that fails closed:
1. Run `specied` on mainnet with the shipped binaries (fold build, `-prove`).
2. Blocks 1..6 are exempt from `rule:aggproof` and activate.
3. To fold block 1, the producer runs `FoldCore::prove_step` with `gid = MAINNET genesis id`. It returns `UnpinnedGenesis`, a deterministic halt.
4. Any aggregate relayed by a peer fails `verify_aggregate_impl` with rc 5 (`Invalid`) and is erased as provably bad.
5. Block 7 and every later block are withheld forever.

**Attack Requirements and Assumptions:**
- None. This is the default mainnet configuration of this source tree.
- The tree is pre-launch, and the fold test `genesis_pin_coverage_is_recorded` asserts that mainnet is missing on purpose. So this may be a launch checklist item rather than an oversight. The node, though, already has a cut mainnet genesis, which contradicts the fold's comment.

## Impact on Users
On a mainnet launched from this tree, the chain stops at height 6 for every node (a uniform liveness halt, not a fork). No funds are at risk. The node and the circuit disagree on whether mainnet blocks at height ≥ 7 are provable.

## Technical Details / Code Analysis
`prover/fold/specie-fold/src/network_pins.rs:17-23`:
```rust
pub fn genesis_network_table() -> Vec<(Network, Option<&'static str>)> {
    vec![
        (Network::Mainnet, None),
        (Network::Testnet, Some(TESTNET_GENESIS_ID_HEX)),
        (Network::Regtest, Some(REGTEST_GENESIS_ID_HEX)),
    ]
}
```
`prover/fold/specie-fold/src/abi.rs:164-176` (node aggregate verifier):
```rust
let net = crate::network_pins::network_of_genesis(gid_arr).ok_or(5)?;
```
`node/src/chainstate/chainparams.cpp:35` and `158-167`:
```cpp
static constexpr uint256 MAINNET_GENESIS_HASH{"45da97907e288d794cff6f8ed7020c6e841f67dd85219ff3cedb28d5f50e306c"};
...
genesis = CreateGenesisBlock(1700000000, 0, 0x1e010000, 1);
consensus.hashGenesisBlock = genesis.GetHash();
if (consensus.hashGenesisBlock != MAINNET_GENESIS_HASH) { ... assert(false && "genesis hash mismatch"); }
```
`docs/spec/verifier-profile.json` `baked_genesis_network_bindings` lists only networks 2 and 3. The normative profile agrees with the fold, so of the three the node is the odd one out.

## Reproduction
None yet. Two ways to confirm, both static-friendly:
- Unit check (Rust): byte-reverse `MAINNET_GENESIS_HASH` into a 32-byte id and assert `network_pins::network_of_genesis(&id) == None`. Then call `verify_aggregate_authenticated_pis` with any well-formed aggregate and that genesis id and observe `Err(5)`.
- Functional: start `specied -chain=main -prove` on an isolated host with `-connect=0` and mine. The node activates through height 6, then stays `AggPending`/`Invalid`, and the producer logs a `ProveFailedDeterministic` halt (`UnpinnedGenesis`) for block 1.

## Recommendations
Before launch, either add the mainnet genesis id (the byte reverse of `MAINNET_GENESIS_HASH`) to `genesis_network_table` and re-bake the depth-7 fold VK and `verifier-profile.json` with it (ideally in the pending rebake), or make the node refuse to start on mainnet while the fold table has no mainnet row. Add a build- or startup-time check that every network the node can run has a row in the fold's genesis table equal to the node's `hashGenesisBlock`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
