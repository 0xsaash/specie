# Sub-property Audit Run: network/fork domain, completeness, soundness and full-parameter-domain parents

**Batch**: four top-level internal nodes of `security-properties.md`:
- `#network-and-fork-domain-separation-agreement` (line 130)
- `#completeness-every-node-accepted-block-is-provable` (line 135)
- `#soundness-circuit-acceptance-implies-node-acceptance` (line 142)
- `#agreement-over-the-full-parameter-domain` (line 154)

Each is argued as a parent: the parent's claim, the glue code joining its children, and whether the children as written compose to it. No child was labeled, so no child is reported as audited.

## Items audited
- A (Network and fork domain separation agreement: per-network and per-fork parameters are bound identically by node and circuit). The argument closes for testnet and regtest. For mainnet it fails only through the already-filed mainnet-genesis issue (not re-filed).
  - **Node pair.** The node's `(network_id, fork_id)` comes from `SigningNetworkId(chainType)` → {1,2,3} and `fork_id_at` (`signing_domain.hpp`).
  - **Circuit pair.** The circuit's comes from the genesis-pinned network (`c_pin_network_from_genesis`), welded to the block AIR's `PI_NETWORK`. The AIR derives the fork limbs from the same schedule at the authenticated height and feeds both into the digest initial Word (`block_tx24.rs:4102-4177`).
  - **Shared values.** The tables and lookup semantics are the same on both sides, and the genesis ids are byte-reverses of the node's genesis hashes (verified).
- B (Completeness: every node-accepted block is provable). The parent argument closes everywhere except one height-boundary gap, filed at Info: `node-has-no-native-cap-at-hist-max-height-aggregate-does`.
  - Classes have fixed trace shapes far below the KoalaBear 2^24 two-adicity limit.
  - Node and circuit limits are equal: 32 bridge ops, 4 batches, classes {128,256,512}.
  - Fold failures map to halts, never to `InvalidateBlock`.
  - The mainnet gap is the existing issue.
- C (Soundness: circuit acceptance implies node acceptance). The parent argument closes under the spec's stated division of labour.
  - Every public input the node consumes is compared against a node-derived value (`verify_aggregate_impl`).
  - The other tip values are reached through the in-circuit-welded header id.
  - The native-only residue (`payloadRoot`, ASERT, MTP/future time, nonempty inputs/outputs, wire signatures over the committed body) is always re-executed natively, because no node path activates a block on the proof alone.
  - No new issue.
- D (Agreement over the full parameter domain: the two sides agree for every input the node admits, not only over the tested range). A gap remains, filed at Info: `node-has-no-native-cap-at-hist-max-height-aggregate-does`.
  - The circuit caps heights at `HIST_MAX_HEIGHT` and the node does not.
  - Every other in-circuit height width (fork schedule 2^29, PI height limbs, ring slot bits, eras) covers the node's range up to that cap.
  - The fork-activation machinery agrees in semantics, but it is only exercised through a test schedule.

## Items deferred
- None of A-D.
- Children touched but not argued fully. List them so future dispatches label them:
  - Inside B: "Release proofs verifiable in-circuit" and the "Native and recursive proof-shape agreement" grandchild under bridge release. The native verifier reads degree bits and shapes from the proof; I did not compare them against the in-circuit fixed shape. This sits next to the known rebake area.
  - Inside B: "Witness-bundle construction completeness". I did not read `witness_emitter.cpp` or the bundle decoder here.
  - Inside C: "Witness determinism", "Cross-component consistency" (block AIR vs signature batches), and "Fixed circuit structure / preprocessed commitment pinned". These need the component AIRs loaded.
  - Inside A: "Domain-tag agreement". I did not walk the tag registry.

## Items skipped (with reason)
- None.

## Sub-leaves identified
- Inside A: `Network is a function of the bound genesis on the circuit side and of chain type on the node side, and the two functions agree`.
  - Circuit: `network_of_genesis(gid)` both in-circuit (`canonicity.rs:56-94`) and in the verifier (`abi.rs:164-177`).
  - Node: `SigningNetworkId(ChainType)`.
  - They agree only because each network's pinned genesis hash maps to the matching chain type. I verified this for testnet (`acde58…` ↔ `b6d028…`) and regtest (`7768b2…` ↔ `6ce4c3…`). Mainnet has no row (existing issue).
  - Nothing checks the two functions against each other at build or startup.
  - The argument closes for testnet and regtest.
- Inside A: `Block-AIR fork-limb derivation is schedule-exact`.
  - Constraints: one-hot over production `(network, entry)` pairs; `sel·(H - h_i - e) = 0` and `sel·(h_{i+1} - 1 - H - g) = 0` with e, g < 2^29; `D = Σ sel·f_i`; `PI_NETWORK = Σ sel·n_i` (`block_tx24.rs:4122-4177`).
  - Together these force `h_i <= H < h_{i+1}` for the selected network's row. That equals C++/Rust `fork_id_at_in` (last entry with activation <= h).
  - All magnitudes are below p.
  - The argument closes.
- Inside A: `Ambient trace domain cannot change the proved domain`.
  - `TRACE_DOMAIN` defaults to mainnet (`signing_domain.rs:90-104`), and trace builders read it.
  - The AIR pins the digest's domain limbs to `PI_NETWORK` and the schedule, so a wrong ambient domain makes the trace unprovable rather than unsound. `TraceDomainGuard` is set per block in `prove_step` (`fold_core.rs:683-685`) and in `prove.rs:812,892`.
  - None of the files that read the domain (`block_tx24`, `bridge_block24`, `digest24`, `digest_var24`, `bridge_verify`) uses rayon.
  - The argument closes as a soundness argument. The completeness side belongs to the "ambient context" children.
- Inside B: `Class shapes are fixed, so no input-dependent proof-system ceiling exists`.
  - Block AIR rows: `max(k·(depth+2), min_rows).next_power_of_two()`, with depth 30 → 32 rows per segment.
  - Top class: at most 4096 segments → 2^17 rows, and LDE 2^18 at validity `PROD_LOG_BLOWUP=1`.
  - Bridge block: fixed 2^11 rows.
  - Classed fold: pinned at <= 2^17 rows (`canonicity.rs:1190-1202`) with fold `PROD_LOG_BLOWUP=4` → 2^21.
  - Wrappers: <= 2^19 (`fold_core.rs:230`).
  - Everything is below the 2^24 two-adicity bound, and each is fixed per class rather than per block.
  - The argument closes.
- Inside C: `No proof-only activation path`.
  - Every activated block passes `BlockCommit::Connect` natively.
  - Coverage is an extra gate (`AggproofVerdict`), never a substitute.
  - There is no assumevalid or assumeutxo equivalent (`vendored_chainstate.hpp:35`).
  - The argument closes. This is what makes the native-only residue (INV-EXACTNESS) safe for the node itself. Proof-only clients rely on native validators, as documented.
- Inside D: `Native activation height cap`. Gap: the node has no native rule at `HIST_MAX_HEIGHT`; filed.

## Context loaded
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`, `research.md`, `missing.md`.
- Prior run logs, as research: bridge-capclass-aggpi-history, header-basefee-body-validtx, state-coinbase-ring-execroot.
- Existing issue: `mainnet-genesis-pinned-natively-but-absent-from-fold-network-table.md`.
- `security-properties.md`: read in full.
- `failure-modes.md`: lines 288-335 (network/fork, completeness, soundness, rarely-reached predicate) plus the outline.
- `spec-statements.md`:
  - `#genesis-network-pins`, `#genesis-contents`, `#signingdomain-ids-schedule`, `#signingdomain-binding`, `#signingdomain-releases`
  - `#rule-forkchoice-max-height-work`, `#rule-aggproof-*`
  - `#secprop-inv-state-capacity`, `#secprop-inv-exactness`
  - `#bvpaper-completeness-theorem`, `#bvpaper-lean-completeness-premises`
  - Spec tex lines 1583 and 2186-2222 (history bound).
- Code, node:
  - `node/consensus/signing_domain.hpp`
  - `node/src/chainstate/chainparams.{hpp,cpp}`, `validation.cpp`, `consensus_graft.cpp` (`ContextualCheckBlockHeader`, `GetNextWorkRequired`), `chainstate_manager.cpp:100-200`
  - `node/src/node/node_context.cpp`: 150-200 (`RequiredBaseFee`), 465-485 (`BlockCommit` network id), 590-615, 720-745, 4215-4260 (`AggproofVerdict`), 4760-4790
  - `node/src/tx/transaction.cpp:440-490` (`Txid`/`VerifyTxSignatures` network gate)
  - `node/src/chainstate/bridge_state.cpp:675-700`
  - `node/src/consensus/bridge_op_ceiling.hpp`, `consensus_constants.h` (batch/proof limits), `consensus/fold/fold_vk.hpp` (`FoldVkFor`), `consensus/fold/stateless_fold.hpp` (halt codes)
  - `node/src/node/init.cpp:200-230`, `history_archive.hpp`, `frontier_follower.hpp`
- Code, prover:
  - `prover/validity/src/signing_domain.rs`, `air/fork_domain_model.rs`
  - `air/block_tx24.rs`: 1290-1305, 1640-1662, 1915-1935, 4085-4200
  - `air/bridge_block24.rs:30-75`
  - `prover/fold/specie-fold/src/`: `canonicity.rs:40-100, 1055-1125`, `gadgets.rs:405-460, 649-682`, `network_pins.rs`, `abi.rs:120-330`, `fold_core.rs:179-260, 675-700`, `prove.rs:98-118`, `Cargo.toml` features

## Argument summary

### A: Network and fork domain separation agreement
Claim (strongest reading): for every network the node can run and every height it admits, the `(network_id, fork_id)` pair the node binds into signature digests, the release domain check and aggregate verification equals the pair the circuit binds. All other per-network parameters (genesis, ring depth, keys, MAX_TARGET, fee target) are the ones the circuit and its keys were built for.

1. **Node pair.**
   - `SigningNetworkId(ChainType)` → 1/2/3 (`chainparams.hpp:31-41`).
   - It is installed into `BlockCommit` immediately after construction (`node_context.cpp:474-479`); the member default `{3u}` is never observed on connect.
   - `VerifyTxSignatures`/`Txid` reject any id outside {1,2,3} (`transaction.cpp:441-445, 484-488`).
   - They then use `domain_limbs(network_id, height)` with the block height.
   - The release path passes the same id (`bridge_state.cpp:683`) and the native verifier computes `Network::from_id(id).domain_limbs(height)` (`screen.rs:161`, `prove.rs:1096`).
2. **Circuit network.**
   - `c_pin_network_from_genesis` forces the aggregate `network` PI to equal the network whose pinned genesis id equals `id_initial` (`canonicity.rs:56-94`).
   - `id_initial` is checked by the external verifier against the node's genesis id, and the verifier recomputes and compares the network PI (`abi.rs:144-177`).
   - The selected class block's `PI_NETWORK` is welded to `network` (`canonicity.rs:1066-1072`).
   - The bridge aggregate's network and height are bound to the block (prior run, `c_bind_bridge_domain`).
3. **Circuit fork.** The block AIR selects one `(network, entry)` pair and constrains `PI_NETWORK` and the fork limbs from it, with height-interval constraints on `PI_HEIGHT` (sub-leaf above). Digest Word0 limbs 8-11 are `PI_NETWORK` and the fork limbs `FD_D` (`block_tx24.rs:4102-4116`). `PI_HEIGHT` is welded to the fold height (`c_bind_height_limbs`, `canonicity.rs:1113-1120`).
4. **Same tables, same semantics.**
   - C++ `FORK_SCHEDULE_*` = {(0,0)} and Rust `fork_schedule()` = [(0,0)] for all three networks.
   - Both implement "last entry with activation <= h".
   - Both bound activations below 2^29.
5. **Other per-network parameters.**
   - Ring depth 7 (main/test) and 3 (regtest) select the fold VK (`FoldVkFor`). The fold welds the ring slot to the low `ring_depth` bits of the canonical height.
   - MAX_TARGET is native-only (ASERT). The circuit only bands the nBits exponent to [1,32]; regtest's `0x207fffff` (exponent 32) is inside it.
   - The fee target `nBaseFeeTargetPayload` is the constant on every shipped network. Only the `SPECIE_FEE_TEST_NODE` build overrides it (out of scope, see below).
   - Genesis ids agree for testnet and regtest; mainnet is absent from the fold (existing issue).
6. **Gaps.** Only the existing mainnet-genesis issue. Fragilities, not filed:
   - C++ `fork_schedule_of` maps unknown ids to the regtest schedule, while Rust `from_id` returns None. This is unreachable because every node caller passes `SigningNetworkId` and the tx paths reject unknown ids.
   - Nothing at build or startup checks the node's chain-type→network map against the fold's genesis→network map.

### B: Completeness
Claim: for every block the node activates, an honest prover holding the node's bundle can produce a block proof and an aggregate that the node's verifier accepts.
1. **Class fit.** The node's capacity load bounds the class, and each class has a fixed shape whose ceilings are far below the field and recursion limits (sub-leaf).
2. **Counts.**
   - Bridge ops: node `CountBridgeOps <= 32` = `MAX_OPS`.
   - Batches: node <= 4 = `MAX_BATCHES`.
   - Releases <= 32. The coinbase signed carry needs `n_tx + n_rel + 1 <= 2048`, which holds against 512 + 32 + 1 (prior run).
3. **Network and keys.** The prover is created with the node's `network_id` and ring depth (`prover_client.cpp:178-180`, `abi.rs:285-320` refusing unknown ids), and the per-block domain guard is set from them. Testnet and regtest are provable; mainnet is not (existing issue).
4. **Heights.** Provable for 1 <= h <= `HIST_MAX_HEIGHT`. The node admits activation up to `HIST_MAX_HEIGHT`+6 → **gap filed**.
5. **Failure classification.** Fold or bundle failures return halt codes (`stateless_fold.hpp:38-43`). The only `InvalidateBlock` callers are RPC and regtest `DisconnectTip` (`node_context.cpp:2406-2435`).
6. **Conditional on children not argued here.** Witness bundle, release-proof shape, edge values.

### C: Soundness
Claim: if a valid aggregate covers block A, then every block in A's chain satisfies every node rule with the node's post-state.
1. **What the node consumes.** From a verified aggregate the node takes genesis root and id, tip `stateRoot`, tip `hashPow`, height, cumulative work, network and `root(F_1)`. Each is compared against a node-derived value (`abi.rs:137-192`). The VK pins the PI count and the cyclic verifier data.
2. **What the circuit binds.** It recomputes `hashPow` over header words whose roots, base fee and height are welded to the computed transition (prior runs: header table, state, ring, exec, bridge, base fee). Linkage via `hashPrev` chains every earlier block.
3. **Native-only residue.** The residue the circuit does not enforce (payloadRoot, ASERT nBits, MTP/future time, nonempty tx, wire signatures over the committed body) is always enforced natively. Every activated block passes native connect, and coverage only adds a gate (sub-leaf "No proof-only activation path").
4. **Assessment.** The argument closes relative to the node. The residual dependence of proof-only clients on native validators is documented by the spec (INV-EXACTNESS) and is not a node disagreement.

### D: Agreement over the full parameter domain
Claim: for every input the node admits (all heights, all values, all networks it runs), node and circuit agree.
1. **Heights.**
   - Native `nHeight` is an int32 with no consensus cap.
   - Circuit: the history gate caps at 2^24 - 2; the fork fragment at 2^29; the ring slot uses the low bits; `PI_HEIGHT` limbs come from the canonical height bits.
   - **The node admits heights the circuit does not → filed.** Below the cap every width covers.
2. **Fork activation.** Same semantics in C++ and Rust (`fork_id_at_in`) and in the AIR (interval constraints). Only a test schedule (`{(0,0),(1000,7)}`) exercises activation: `fork_domain_model.rs` tests and the forge seam `FORGE_FORK_PAIRS` under `test-fixtures`. Any real activation needs lockstep edits of both literal tables plus a VK rebake, and nothing enforces equality of the C++ and Rust tables except boundary tests.
3. **State capacity.** The spec margin is computed at `HIST_MAX_HEIGHT`. The six-block overshoot from the filed gap is negligible against the 40M-slot margin.
4. **Values.** The amount, fee and limb width domains were covered in prior runs (validtx, coinbase). I did not re-argue them.

## Issues filed
- `/workspace/audits/native-circuit/issues/plausible/node-has-no-native-cap-at-hist-max-height-aggregate-does.md` (Info)

## Unanchored findings
- None.

## Out-of-batch observations (not filed)
- Known, recorded once: the checked-in fold VKs, `verifier-profile.json` and fixtures predate the 23/59/62 recursion-profile raise. Not re-litigated.
- Existing issue, not re-filed: mainnet genesis is absent from the fold genesis table (bears on A and B).
- `SPECIE_FEE_TEST_NODE` (`init.cpp:212-217`) builds a regtest node with `nBaseFeeTargetPayload = 2048`, while the circuit base-fee fragment uses the `TARGET_PAYLOAD_BYTES` constant. This is test-build only and regtest only, so out of scope. If such a binary ever proves blocks, they are unprovable.
- The C++ `fork_schedule_of` default branch returns the regtest schedule for any unknown id, while Rust rejects unknown ids. This is unreachable today (all callers pass `SigningNetworkId`, and the tx paths reject unknown ids). It is a fragility for the "Unknown network ids mapped to a default" failure mode.
- `ConsensusParams::nASERTHalfLife` / `nASERTAnchorHeight` have no default initializer and are unset on regtest. That is harmless because `GetNextWorkRequired` and `RequiredBitsForHeader` short-circuit regtest before reading them. Native-only either way.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under "Agreement over the full parameter domain": `Native height ceiling equals the aggregate's — the node rejects every block above HIST_MAX_HEIGHT natively, so no block activates that the aggregate cannot cover.`
  - Under "Network and fork domain separation agreement": `Genesis-to-network map agreement — the node's chain-type → network_id map and the fold's genesis-id → network map agree for every network the node can run, checked at build or startup.`
- **To `failure-modes.md`**:
  - `Spec-level validity bound (maximum height, maximum count) enforced only in-circuit, with the node approximating it through the coverage window, so up to AGG_LAG blocks beyond the bound activate natively.`
  - `Two independent literal copies of a per-network table (C++ and Rust fork schedules, genesis pins) with no cross-check, drifting when a fork activation or a new network is added.`
- **To `code-locations.md`**:
  - `node/src/chainstate/consensus_graft.cpp` (`ContextualCheckBlockHeader`, `RequiredBitsForHeader`, `GetNextWorkRequired`: where a native height cap would live).
  - `node/consensus/signing_domain.hpp` (`fork_schedule_of` default branch, `SCHEDULE_HEIGHT_MAX`).
  - `prover/validity/src/air/fork_domain_model.rs` (fork-limb derivation spec and `production_pairs`).
  - `prover/fold/specie-fold/src/gadgets.rs:c_hist_height_gate_bits` / `c_hist_append` (the in-circuit height ceiling).
- **To `spec-statements.md`**:
  - `spec.tex:2222` "For block h, the aggregate MUST enforce 1 <= h <= HIST_MAX_HEIGHT" (aggregate-side height bound; only the forkchoice half is extracted).

## Missing from targets
- None new. A static check could not settle the actual production build feature set, because `cmake/Rust.cmake` adds only `simd-avx512` and relies on cargo defaults (`history`). Confirming it needs a build, not missing sources.

## Ambiguities
- Possible spec contradiction: `rule:aggproof` exempts nothing above `HIST_MAX_HEIGHT`, and `rule:forkchoice` says such blocks "cannot activate". I read that as a native rule the node must enforce. If the authors intend the coverage gate alone to enforce it, then the spec's "greatest valid height" is effectively `HIST_MAX_HEIGHT + AGG_LAG` and the spec text should say so.
- For C, "every block a valid proof attests to would be accepted by the node" is false for a proof-only reader, because of the documented native-only residue (`payloadRoot`, ASERT, MTP). I scored C against the node's own acceptance path, where the residue is always re-checked. If the operator intends the stronger reading, the residue is a design-level gap the spec already acknowledges (INV-EXACTNESS) and would need a design-auditor pass rather than a code issue.
