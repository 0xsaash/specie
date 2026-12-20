# Sub-property Audit Run: network binding, per-network parameters, domain tags, witness-bundle construction

**Batch**: `security-properties.md#network-and-fork-domain-separation-agreement` (children A–C) and `#completeness-every-node-accepted-block-is-provable/witness-bundle-construction-completeness` (D)

## Items audited
- A (Network binding in proofs): **Argument closes for testnet and regtest.**
  - Each fold step forces the aggregate `network` public input to the network whose pinned genesis id equals `id_initial`. It welds that input to the previous aggregate's network and to the selected class block's `PI_NETWORK`. The bridge aggregate's network is bound whenever the block has bridge ops.
  - The node supplies its own genesis id and selects the VK by its own ring depth.
  - Mainnet fails only through the existing mainnet-genesis issue; not re-filed.
- B (Per-network parameter agreement): **Argument closes for testnet and regtest. No new issue.** Checked per constant:
  - network_id, fork schedule, ring depth / maturity, genesis id and roots, base-fee genesis and target, and keys agree.
  - MAX_TARGET is native-only, and the in-circuit nBits band covers every network's limit.
  - Mainnet genesis is the existing issue. The checked-in VK staleness is the known rebake.
- C (Domain-tag agreement): **Values and positions agree everywhere I checked. Filed at Info as a verification gap:** `cpp-domain-tags-hand-literal-outside-registry-lint`.
  - The "same registry" half fails for the node: about ten C++ tags are hand-written literals, several duplicated, and the registry lint scans Rust only.
- D (Witness-bundle construction completeness): **Argument closes. No issue.**
  - The emitter's segment order, placeholder positions, padding, parent-root openings, ring slot and matured preimages, sequential bridge stream, envelope (magic, version, depths) and size bounds match what `FoldCore` / `parse_block_body` / `decode_bundle` consume, for every node-valid block shape I could construct.
  - One residual dependency, on how the AIR treats a second coinbase segment, is noted below and belongs to the coinbase children.

## Items deferred
- None.

## Items skipped
- None.

## Sub-leaves identified
- **Inside A: Aggregate network is genesis-derived and carried per step.**
  - `c_pin_network_from_genesis` is called in every classed step (`canonicity.rs:1061-1072`).
  - `network` is connected to `inner_network` unconditionally, so the dummy base proof's value is overridden by the genesis pin.
  - The argument closes.
- **Inside A: Every wrapped block proof attests the same network.**
  - A single verified block proof `p` is shared across the one-hot `class_sel` (`canonicity.rs:693-711`).
  - `network == Σ sel·p.PI_NETWORK` (`:1066-1072`).
  - The wrapper exposes the Plonky3 PIs as its first public inputs and observes them in the challenger (`wrap.rs:251-256`).
  - In the block AIR, `PI_NETWORK` is the one-hot schedule-row network and feeds digest Word0 limbs 8-9 (`block_tx24.rs:4102-4177`).
  - The argument closes.
- **Inside A: The bridge aggregate attests the same network.**
  - `c_bind_bridge_domain` (`gadgets.rs:209-233`) equates the bridge aggregate's network and height with the block's when `bridgeOpDigest ≠ 0`.
  - When the digest is zero the dummy aggregate is used, and nothing network-sensitive is in it.
  - The argument closes.
- **Inside A: The node verifies against its own network.**
  - `DeriveAggVerifyInputs` / `VerifyAggregateForAncestor` (`node_context.cpp:4360-4400`) pass `gid = A->GetAncestor(0)->GetBlockHash()`. That is the node's own genesis, which `chainstate_manager.cpp:115` pins to `hashGenesisBlock`.
  - `verify_aggregate_impl` derives the network from `gid` and checks the network PI (`abi.rs:164-176`). The history receipt does the same (`abi.rs:205-215, 263-266`).
  - The node never compares the network PI with `SigningNetworkId(chainType)` directly. It relies on the genesis→network and chainType→network maps agreeing. They do for testnet (`acde58…`↔`b6d028…`, id 2) and regtest (`7768b2…`↔`6ce4c3…`, id 3).
  - The argument closes, with the fragility already noted in the earlier parent run.
- **Inside B: Ring depth flows from one chainparams source to every consumer.**
  - Node `nRingDepth` (7/7/3) feeds:
    - the `ConsensusInvariantsHold` maturity tie (`chainparams.cpp:112-126`);
    - `MakeProverDaemonClient(SigningNetworkId, fri, RingDepth)` (`init.cpp:466`) → daemon argv;
    - `FoldVkFor(rules, depth)` and `CheckVerifyVk` / `PreflightVkDigest`;
    - the ring witness depth `log2(nCoinbaseMaturity)`;
    - the bundle `ring_depth`, which the daemon decodes against `prover.ring_depth()` (`abi.rs:644`).
  - The argument closes.
- **Inside B: MAX_TARGET is native-only and the circuit band covers it.**
  - No production prover code calls the ASERT functions (`difficulty.rs` is used only by bins and tests).
  - `c_nbits_to_target` (`gadgets.rs:521-571`) admits exponents 1..32 with the sign bit zero.
  - Mainnet and testnet `0x1e010000` and regtest `0x207fffff` (exponent 32, mantissa 0x7fffff) decode to the same 256-bit target that `SetCompact` gives.
  - The argument closes.
- **Inside C: Circuit-side tags are single-sourced.**
  - No tag literals appear in the AIR or fold. Every use imports the Rust `DOM_*` constant, and the Rust constants are linted against the registry.
  - The argument closes.
- **Inside C: Node-side tags are registry-anchored.** **Gap (filed, Info).**
  - Generated tags are anchored.
  - Hand-written literals (`DOM_DIGEST`×2, `DOM_CHAIN`/`DOM_PK`×2, `DOM_TREE`, `DOM_NULLIFIER`×2, `DOM_BRIDGE_SALT_W24`, `DOM_REGISTRY`, `DOM_CHAIN_ID`, `DOM_BRIDGE_ROOT`, `DOM_HIST_*`×2) are compared with nothing except indirectly through KAT vectors.
- **Inside D: Segment-order parity.**
  - Emitter order: `[n_cb openings] ++ effects(matured inserts, per tx: deletes, inserts) with one placeholder after each bridge tx's effects ++ release inserts ++ padding`.
  - Fold order (`prove.rs:285-396`): `coinbase, matured, per tx (in, out, lock/reg), releases, padding`.
  - The argument closes.
- **Inside D: Parent-root openings suffice.**
  - P2 (input in `S_prev`, no chained spend: `ledger.hpp:369-374`) and P3 (`S_prev[i]=EMPTY`) mean every delete is present in the parent and every insert slot is empty in the parent.
  - Coinbase openings at `i_first` precede every insert.
  - Placeholder and padding openings at `i_last` use a peeked slot that no recorded insert uses.
  - The fold re-derives live siblings (`reconstruct_live_sibs`).
  - The argument closes.
- **Inside D: Sequential bridge stream parity.**
  - Emitter (`BuildBridgeWitnessSequence`): applies `register_chain`, `credit(a_lock)`, and nullifier insert then `debit(gross)`, in `AppendBodyOps` order.
  - Native `BridgeState::ApplyBlock`: same order (registrations and locks in tx order, then `apply_releases` with insert then debit).
  - Fold match (`fold_core.rs:742-769`): tx-order lock/reg witnesses, then releases.
  - The scratch state is anchored to the parent's committed `bridgeRoot` (`BridgeReplayMatchesParentCommit`).
  - The argument closes.

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`.
- `security-properties.md`: the property paragraph and the network/completeness subtrees.
- Prior research:
  - run log `domain-completeness-soundness-paramdomain-parents.md`;
  - issue `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table.md`;
  - the plausible issue list, to avoid re-filing.
- `failure-modes.md`: §Network and fork domain-separation disagreement, §Completeness gap (witness bundle sub-tree), the rarely-reached predicate, and §Model or reference drift.
- `code-locations.md`: entries for `fold_vk.hpp`, `witness_bundle.{hpp,cpp}`, `witness_emitter.{hpp,cpp}`, `prover_client.{hpp,cpp}`, `specie_networks.h`, `check_domain_tags.py`, `chainparams`.
- `spec-statements.md`: `#domainsep-*`, plus spec tex `sec:domainsep` (registry table), `def:placement` P1–P9, `def:ring`.
- Code read, node:
  - `chainparams.{hpp,cpp}`, `consensus_graft.cpp:25-80`, `init.cpp:195-230, 460-510`
  - `node_context.cpp`: 465-485, 3180-3790 (ring, effects, bridge witness getters), 4360-4400
  - `node_producer_env.hpp`
  - `block_transition.cpp:1-215`
  - `bridge_state.cpp:576-760`, `bridge_release.hpp`
  - `witness_emitter.cpp` (full)
  - `consensus_constants.h`, `genesis_roots.h`
  - `ring.hpp`, `signing_domain.hpp`
  - tag sites in `wots.hpp`, `xmss_w24.hpp`, `poseidon2_w24.hpp`, `registry_tree.hpp`, `nullifier_tree.hpp`, `transaction.cpp`
  - `block_prescreen.hpp`, `transaction.cpp:575-760`
- Code read, prover:
  - `network_pins.rs`
  - `canonicity.rs`: 1-110, 680-715, 1030-1160
  - `abi.rs:120-330`, `fold_core.rs`: 95-175, 530-570, 670-900
  - `bundle.rs`: 1-600
  - `wrap.rs:236-270`, `gadgets.rs:200-260, 515-575`
  - `prove.rs:260-400`
  - `signing_domain.rs`
  - `block_tx24.rs`: 1130-1150, 1466-1523, 2270-2300, 2880-2895, 3770-3800, 4095-4185
  - tag sites in `wots_w24.rs`, `xmss_w24.rs`, `hash.rs`, `registry_w24.rs`, `bridge_register.rs`, `nullifier_w24.rs`
- Docs/specs: `docs/spec/network-parameters.json`, `docs/spec/tools/check_domain_tags.py`.

## Argument summary

### A: Network binding in proofs
Claim (strongest reading): a valid aggregate the node accepts attests a chain whose every block was proven under the node's own `network_id`. That holds for the block AIR digests and for the bridge aggregate and release domain. The node verifies with the key and parameters of its own network.

1. **Base case.**
   - At the base step, `id_initial` must equal block 1's `hashPrev` (`canonicity.rs:1046-1052`, `condition=0`).
   - `c_pin_network_from_genesis` constrains one-hot boolean selectors over the pinned genesis rows: `sel·(id_initial - gid_row) = 0`, `Σsel = 1`, `network = Σ sel·net_row`.
   - So `network` is a function of the genesis id. A genesis with no pinned row has no satisfying assignment.
2. **Induction.** `network[l] == inner_network[l]` at every step (`:1061-1064`), so the network is constant along the chain.
3. **Per block.**
   - `network[l] == Σ class_sel·p.PI_NETWORK+l`. Since `p` is a single proof shared across classes, this reduces to `network == p.PI_NETWORK`.
   - In the AIR, `PI_NETWORK` is the network of the one-hot schedule row whose height interval contains `PI_HEIGHT`. The same row's fork limbs `FD_D`, together with `PI_NETWORK`, form digest Word0 limbs 8-11.
   - Every transaction digest, and hence every signature, in that block is bound to this network.
4. **Bridge.** `c_bind_bridge_domain` binds the bridge aggregate's network and height to the block's when the op digest is nonzero.
5. **Native side.**
   - `verify_aggregate_impl` checks `pis[id_initial] == gid`, recomputes `net = network_of_genesis(gid)` (`ok_or(5)`), and checks the network PI.
   - The node passes its own genesis id (`node_context.cpp:4371-4375, 4392-4398`).
   - VK selection uses `FoldVkFor(rules, m_ring_depth)`, with the ring depth taken from chainparams.
   - The prover is constructed with `SigningNetworkId` and ring depth. `FoldCore::prove_step` additionally refuses `NetworkMismatch` / `BlockNetworkMismatch` (`fold_core.rs:557-566`).
6. **Gaps.** Only mainnet (existing issue). The two maps (chainType→id and genesis→id) are not cross-checked at startup. That fragility is already recorded in the earlier parent run.

How to confirm: run the existing Rust test `each_pinned_genesis_resolves_to_its_own_network`. Then add one assertion per network: `network_of_genesis(rev(hashGenesisBlock(chain))) == Network::from_id(SigningNetworkId(chain))`. Mainnet is expected to fail (existing issue).

### B: Per-network parameter agreement
Claim: for each network the node can run (`IsSpecieNetwork`: MAIN, TESTNET, REGTEST; SIGNET and TESTNET4 are refused at `init.cpp:700`), every per-network constant the node uses equals the circuit's or key's.

| Constant | Node | Circuit / key | Verdict |
|---|---|---|---|
| network_id | `SigningNetworkId` 1/2/3 (`chainparams.hpp:31-41`) | `Network` discriminants 1/2/3 | agree |
| fork schedule | `{(0,0)}` ×3 (`signing_domain.hpp`) | `[(0,0)]` ×3, AIR `fork_pair_table` | agree |
| genesis id | pinned hashes, asserted at construction | `network_pins.rs` testnet/regtest; mainnet `None` | agree on test/regtest; mainnet is the existing issue |
| genesis state root | `R_GENESIS_HEX` (BE display) → per-limb LE (`genesis_roots.h`) | `R_GENESIS_HEX` (per-limb LE) in `network_pins.rs` | agree (byte-swapped per limb, verified) |
| ring depth / maturity | 7/7/3, `nCoinbaseMaturity = 1<<depth` invariant | daemon built at node depth; VK selected by depth; ring slot = low `ring_depth` bits of height | agree |
| base fee genesis | genesis header `baseFee = 2` | `BASE_FEE_GENESIS = 2` for the base-step parent triple (`fold_core.rs:821`) | agree |
| base-fee target | `nBaseFeeTargetPayload` = `TARGET_PAYLOAD_BYTES` on all three (static_assert; regtest explicit) | constant | agree (the `SPECIE_FEE_TEST_NODE` build overrides it; test-only, out of scope) |
| MAX_TARGET / powLimit | 2^232 (main, test), 0x7fff… (regtest), native-only ASERT | in-circuit nBits exponent band 1..32 | covered |
| keys | `FOLD_VK` (depth 7: main and test), `FOLD_VK_REGTEST` (depth 3) | daemon VK checked against the pin | agree structurally; the checked-in VKs are the known stale rebake (recorded once) |
| release verifier profile | network-independent pin | network-independent | n/a |

The circuit is network-agnostic apart from the welded genesis table, so the depth-7 VK serves testnet and (once pinned) mainnet. Nothing in production prover code reads a per-network constant other than through `Network` or the node-supplied ring depth. The only in-prover default (`TraceDomainGuard::set(Mainnet,1)` at bake, `fold_core.rs:248`) affects sample traces, not the VK.

### C: Domain-tag agreement
Claim: every hash domain tag in a consensus preimage has the same value and the same position on the node and in the circuit, and both are sourced from the normative registry.

1. **Registry.** There are 21 rows (spec `sec:domainsep`).
2. **Circuit.** All tags are Rust `pub const DOM_*`. `check_domain_tags.py` compares each with the registry and rejects duplicates or unknown tags. No literal tags appear in the AIR or fold sources.
3. **Node.** I compared each tag by hand; all equal the registry:
   - Generated header: `POW_DOM`=0x53505057, `POW_DOM_OUTER`=0x5350504F, `DOM_LAST_OUTPUT`, `DOM_BRIDGE_MINT`, `DOM_HIST_*`, `DOM_VK_COMMIT`, `DOM_BURN_BATCH`.
   - Hand literals: `DOM_DIGEST`, `DOM_CHAIN`, `DOM_PK`, `DOM_TREE`, `DOM_NULLIFIER`, `DOM_BRIDGE_SALT`, `DOM_REGISTRY`, `DOM_CHAIN_ID`, `DOM_BRIDGE_ROOT`, `DOM_HIST_*`.
4. **Positions.** I checked these placements on both sides:
   - limb 0 of the tweak Word: WOTS chain `[DOM, i, j, kp5]`, pk tag `[DOM, kp5]`, XMSS `[DOM, h, idx, kp4]`;
   - nullifier key `h2(chain_id, h2(nf, [DOM,0…]))`;
   - salt `h2(nf, [DOM,0…])`;
   - registry aux `[DOM, mono_lo, mono_hi, bal0..3]`;
   - `chain_id` seed `[DOM,0…]`;
   - `bridgeRoot = h2(h2(h2(reg,null),[DOM]),bd)`;
   - digest Word0 `[DOM, ver, n_in, n_out, fee_lo, fee_hi, exp_lo, exp_hi, N0, N1, D0, D1]` (`transaction.cpp:91-102` vs `block_tx24.rs:4105-4117`).
5. **Gap.** The node-side "comes from the registry" step is unsupported: the lint does not read C++. Filed at Info.
6. **Retired tags.** `DOM_EXEC` and `DOM_TXROOT` are defined in Rust but are not in any live consensus preimage on the node. `DOM_BRIDGE_COIN` is in a production AIR permutation whose output is unused (`block_tx24.rs:3781-3786`), so it has no agreement impact. The lint's comment about it is inaccurate (noted in the issue).

### D: Witness-bundle construction completeness
Claim: for every block the node accepts, the producer path assembles a bundle that `specie-proverd` decodes and that `FoldCore::prove_step` consumes without a bundle-shaped failure (rc -10 or 13 due to bundle content).

1. **Single snapshot.** `NodeProducerEnv::Assemble` (`node_producer_env.hpp:83-155`) does the following:
   - pins block H by hash and reads the parent root from the index;
   - requires the trailing replica root to equal the parent root (`BundleStale` otherwise);
   - re-checks that H's hash is unchanged after gathering.
2. **Effects.** `DeriveV9Transition` → `BuildBlockOps` gives matured inserts (`tx_index` 0, `matured_slots`), then per tx: input deletes, output inserts and the lock/register op (non-state), then releases, only when `h > AGG_LAG` (`block_transition.cpp:46-101`). `SerializeEffects` keeps only S-touching ops, with recorded indices one per effect.
3. **Placeholders.** `BlockSegParams` sets `s_seen = n_matured + Σ(|in|+|out|)` up to and including each bridge tx and pushes a placeholder there. That equals the fold's placement of the `BridgeLock` / `BridgeRegister` seg right after that tx's outputs (`prove.rs:317-332`). It relies on `NoTxAfterBridgeOp` and on each bridge tx carrying exactly one op.
4. **Openings.** Every opening is against the parent view:
   - deletes at the recorded index with the leaf equal to the effect commitment (P2);
   - inserts at the recorded index as empty (P3; no chained spends);
   - coinbase segments at `i_first` (before any insert);
   - placeholders and padding at `i_last` (a parent-free slot unused by every recorded insert, by pigeonhole over `n_inserts+1` peeks).
   - Total `= 8·load_class − 1 = MAX_SEGS(class)`. That equals the fold's `segs.len()` (`fold_core.rs:117`).
   - The fold additionally checks `s_paths[si].index == slots[si]` for active S-ops (`fold_core.rs:802-813`). The emitter uses the same recorded slots.
5. **Ring.**
   - `GetConfirmedRingWitnessByHash` rebuilds the parent ring from the bodies of blocks h−N..h−1 and opens slot `h mod N`. The matured preimages come from block h−N's coinbase, using `CoinbaseSalt(h−N, j)`.
   - For `h ≤ N` the matured list is empty, matching spec `def:ring` and the native `ComputeRingTransition`.
   - The empty leaf `h2(0,0)` matches the genesis ring, `MAXCB = 2 ≤ MAX_MATURED = 256`, and `ring_depth = log2(N)` matches the daemon's.
6. **Bridge stream.**
   - `ExtractBridgeOps` uses `BuildBridgeOps`, which has the same order as the fold's expectation.
   - The scratch registry and nullifier state is either a retained snapshot or a genesis replay, accepted only if it reproduces the parent's committed `bridgeRoot`.
   - The working-copy updates mirror native `ApplyBlock` (register, credit `a_lock`, insert then debit `gross`), so same-block register→lock→release interactions get the right intermediate roots.
7. **Encoding parity.** I compared C++ `EncodeWitnessBundle` / `Put*` (per the code-locations description, cross-checked against the emitter's structs) with Rust `decode_bundle` / `read_*`:
   - magic "SWBN", version 1, state depth 30, ring depth;
   - u32 counts;
   - u64 index, Word leaf and 30 siblings per state path;
   - ring u32 index, leaf and `depth` siblings;
   - matured u64 amount, owner and salt;
   - bridge flag 0/1/2 + count in [2,32];
   - op bytes 0/1/2 with the Lock / Register / Release member layouts.
   - Every Word the node emits is a tree output or a canonical body word.
   - Size: the actual maximum is about 6.1 MB state plus 32×6101 bridge bytes, below both `kMaxBundleSize` and `MAX_BUNDLE_SIZE`.
8. **Residual dependency, not argued here.**
   - With `n_cb = 2`, both coinbase segments carry the same `i_first` opening, and the fold remaps the second coinbase op to `OutputInsert` in the AIR op list (`fold_core.rs:837-838`). The trace builder also flags `CoinbaseInsert` as `is_ins` (`block_tx24.rs:2283-2285`).
   - Whether the AIR requires anything of that opening beyond "untouched" (`seg_state` treats it as untouched, `block_tx24.rs:1141`) is a coinbase-AIR question. The tier-1 two-coinbase-output tests exist but are tests.
   - How to confirm: run `tier1_chain_two_coinbase_outputs_produce` with the node-emitted bundle (`ci/gen_refchain_*` + `OP_PROVE_BUNDLE`), or fault-inject the coinbase opening index for seg 1 and observe whether proving fails.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/cpp-domain-tags-hand-literal-outside-registry-lint.md` (Info; C)

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- Known, recorded once: the checked-in fold VKs, `verifier-profile.json` and fixtures predate the 23/59/62 recursion-profile raise.
- Existing issue, not re-filed: mainnet genesis is absent from the fold genesis table (A, B).
- Regtest relaxes native release-proof verification. `m_require_release_verify = (chain != REGTEST)` (`node_context.cpp:477`), and `bridge_state.cpp:693` accepts `RELEASE_VERIFIER_UNAVAILABLE` when it is not required. So a fold-free regtest node accepts releases whose proof the fold would reject (rc 12), and fold-enabled regtest nodes reject them natively. This is regtest-only and depends on the build. It belongs under "Configuration independence".
- `NetworkFor` maps any non-REGTEST, non-TESTNET(4) shell chain type to MAIN (`init.cpp:200-206`). This is guarded by `IsSpecieNetwork` at `init.cpp:700`, so it is unreachable, but it is a default-to-mainnet fragility.
- `DOM_BRIDGE_COIN` is used in a dead production-AIR permutation site (in the issue as a secondary note).

## Items to add to enumeration lists (proposed only)
- **To `security-properties.md`**:
  - Under Domain-tag agreement: `Node tag sourcing — every node-side domain tag is generated from, or statically asserted against, the registry, not hand-copied.`
  - Under Witness-bundle construction completeness:
    - `Bundle bridge-stream anchoring — the scratch registry/nullifier state the emitter starts from equals the parent's committed bridgeRoot.`
    - `Placeholder/padding slot selection — the slots used for non-state, coinbase and padding openings are empty in both the parent and the running state for every P4-admissible placement.`
- **To `failure-modes.md`**:
  - `Registry lint compares only one implementation's tag constants (Rust), leaving the other side's (C++) hand-written copies unchecked.`
  - `Witness emitter opens placeholder or padding segments at a slot that a producer-chosen (P4) recorded insert also uses.`
- **To `code-locations.md`**:
  - `node/src/node/node_producer_env.hpp` (`Assemble`, `BlockSegParams`: placeholder positions, class)
  - `node/src/chainstate/block_transition.cpp` (`AppendBodyOps` P5 order, `SerializeEffects`, `SerializeEffectIndices`)
  - `node_context.cpp` `GetConfirmedRingWitnessByHash`, `ExtractBridgeOps`, `GetConfirmedBridgeWitnessByHash`, `BridgeReplayMatchesParentCommit`
  - `node/consensus/ring.hpp`
  - `prover/fold/specie-fold/src/fold_core.rs:742-838` (bundle/body cross-checks)
- **To `spec-statements.md`**:
  - spec `def:placement` P2/P3/P4 (parent-relative input and insert conditions; free slot choice)
  - spec `def:ring` "For h ≤ 2^d the popped list is empty"

## Missing from targets
- None. Running the suggested confirmations (Rust tests, fault injection) needs a toolchain, not new sources.

## Ambiguities
- On C: I read "comes from the same registry" as requiring a mechanical tie, not just equal values. Under a values-only reading C fully closes and the issue is a fragility note.
- On D: I judged completeness of construction (shape, order, anchoring). Whether the AIR accepts every such bundle for every coinbase shape is left to the coinbase and placement children.
