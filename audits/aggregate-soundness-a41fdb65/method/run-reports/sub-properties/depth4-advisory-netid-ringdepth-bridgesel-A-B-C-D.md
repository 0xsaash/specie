# Sub-property Audit Run: depth-4 leaves A-D (advisory coverage, network-id derivation, ring-depth/key correspondence, bridge branch selector)

**Batch**: `security-properties.md` l.50 (Proof-system soundness / Vendored proof-system fork integrity / Upstream advisory coverage); l.91 with child l.92 (Aggregate statement binding / Chain identity and genesis pinning / Network-id derivation from genesis, with Network and signing-domain binding); l.93 (Chain identity and genesis pinning / Ring-depth / key correspondence); l.95 (Bridge and release proof composition in the aggregate / Bridge branch selector derivation).

Static reading only. No toolchain or network. Target: `/workspace/targets/specie/specie/` (archive at a41fdb65). All paths below are relative to that root.

**Items audited** (coordinator ticks these):
- B (Network-id derivation from genesis): argument closes, including child l.92. The fold network PI is not a free parameter. On every step, `c_pin_network_from_genesis` (`prover/fold/specie-fold/src/canonicity.rs:56-97`, called at l.1065) one-hot selects the genesis-table row equal to `id_initial` and forces `network` to that row's constant id. `id_initial` and `network` are carried unchanged across steps (l.1055, l.1063). `network` is welded to the selected block's `PI_NETWORK` (l.1066-1072) and, when `bridge_sel` is set, to the bridge aggregate's network (`gadgets.rs:209-233`). In the block AIR, `PI_NETWORK` and `FD_D` come from the `(network, fork entry)` row whose height range contains `PI_HEIGHT`, on every row (`block_tx24.rs:4119-4174`), and they enter the signing digest as words 8-11 (l.4112-4115). Every in-tree consumer passes the node's own genesis id, and `verify_aggregate_impl` checks both `id_initial == gid` and `network == network_of_genesis(gid)` (`abi.rs:144-176`). No issue filed.
- C (Ring-depth / key correspondence): argument closes for every in-tree verifier path. Two distinct keys are pinned (`FOLD_VK` depth 7, `FOLD_VK_REGTEST` depth 3, `fold_vk.gen.h:14-16, 115-116`). `FoldVkFor(rules_version, ring_depth)` (`node/src/consensus/fold/fold_vk.hpp:52-61`) selects by `rules_version == 1` and by the node's `nRingDepth` from chainparams, never by anything the proof supplies. Any other depth or ruleset returns an empty span, which becomes `VK_UNAVAILABLE` and then `ConfigUnavailable`. `AggproofAccept` rejects that (`node_context.cpp:4202-4214, 4668-4682`). The one known gap is that the key itself does not restrict the genesis/ring-depth pairing. It is already filed as `fold-genesis-table-not-filtered-by-ring-depth` and is not re-filed. No new issue.
- D (Bridge branch selector derivation): argument closes. `bridge_sel = NOT all_zero(block_digest)` (`gadgets.rs:175-176, 220-221`). `block_digest` is the class-muxed `PI_BRIDGE_OP_DIGEST` of the verified block wrapper (`canonicity.rs:819-832`). The block AIR builds it as a Poseidon2 fold from zero, gated on preprocessed `sc1` times the lock/release/register flags (`block_tx24.rs:3818-3828`). The same leaf also feeds the executionRoot accumulator, which is welded to the header (`canonicity.rs:914`). On the no-op branch, registry and nullifier latest equal the entering roots (`gadgets.rs:192`), and the header bridgeRoot is recomputed from them (`canonicity.rs:1138-1143`). Production bakes the bridge-welded fold (`gen_fold_vk.rs:86`, `fold_core.rs:307`). No issue filed.

**Items deferred**:
- A (Upstream advisory coverage: each published advisory against Plonky3 or plonky2 is patched or genuinely unreachable in the production configuration): deferred, for the same reason as every earlier run. `targets/upstream/` does not exist in this container. There is no network, and the tree holds no GHSA/RustSec export and no upstream changelog after the bases. The "each published advisory" quantifier therefore cannot be closed from in-tree evidence, and I do not fill it from memory. In-tree, `prover/validity/vendor/PATCHES.md:48-57` records six dispositions (GHSA-m23j, -3g92, -hj49, -vrmm, -f69f, -vj64). `prover/fold/vendor/PATCHES.md` records none. A re-dispatch needs:
  - (1) the GHSA advisory lists for `Plonky3/Plonky3`, `0xPolygonZero/plonky2` and the two Telos forks, plus RustSec entries for the `p3-*` and `plonky2` crates;
  - (2) the pristine bases `plonky3-telos-cf7bd91` and `plonky2_goldibear-3244adf7`;
  - (3) upstream history after those bases (Plonky3 main and plonky2 main), to map each advisory's fix commit to a file and function;
  - (4) all three placed under `targets/upstream/` as the operator init note says. Then audit A as a single-item batch.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Genesis-to-network table derivation in-circuit` — `id_initial` is forced into the baked table and `network` is the selected row's constant on every step, not only the base step. Closes (`canonicity.rs:56-97`, called unconditionally at l.1065).
- Inside B: `Network carry-forward and per-block weld` — `network == inner_network` on both branches and `network == selected block PI_NETWORK` on every step. Closes (l.1061-1072).
- Inside B (child l.92): `Fork-pair selection from authenticated height` — `FD_SEL` is one-hot over `production_pairs()`, `FD_HB` reconstructs `PI_HEIGHT` on every row, the range slacks are 29-bit, and `PI_NETWORK` and `FD_D` are selected-row constants. Closes (`block_tx24.rs:4119-4174`). Production gating of `fork_pair_table()` (l.1292-1299, `test-fixtures` override) is a ticked sibling.
- Inside B: `Consumer-side network check` — ABI aggregate and history-receipt paths. Closes (`abi.rs:165-176, 222-230`).
- Inside C: `Key lookup source` — the node's chainparams `nRingDepth` (`node_context.cpp:1131-1133`, `init.cpp:504`) and the header's `rulesVersion`. Closes.
- Inside C: `Absent-key behaviour` — an empty span gives `VK_UNAVAILABLE`, then `ConfigUnavailable`, then reject. History receipts return `HISTORY_VK_UNAVAILABLE`, and the daemon `CheckVerifyVk` returns false. Closes.
- Inside C: `Baked key ↔ depth correspondence` — this rests on the bake recipe (`ci/rebake.sh:84-91`, `ci/check_vk_fresh.sh:19-21`), not on metadata inside the key. `fold_vk.json` carries no `ring_depth`. The runtime cross-check exists only under `-prove` (daemon `PreflightVkDigest`). Holds as process evidence. Noted as fragility, not filed (see Notes).
- Inside D: `Digest emptiness ⇔ no bridge op rows` — closes, with a negligible-probability exception: Poseidon2 output all-zero across 12 limbs, which falls under the hardness assumptions.
- Inside D: `No-op branch identity` — closes (`gadgets.rs:179-193`).
- Inside D: `Production fold carries the weld` — closes. The `None` variant is built only in the `--bridge` measurement branch of `gen_fold_vk.rs:63`.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, the issue template, `context/specie/TARGET.md`.
- Audit lists: `security-properties.md` (property paragraph and l.40-99), `missing.md`, `.operator-init-agg.txt`.
- Prior runs as research input: `depth4-advisory-height-carryforward-keypin` (carry-forward table), `depth4-advisory-authheight-basefee-nativepremise` (FD constraints), and the A-deferral history in `depth2-*`.
- Known issue: `fold-genesis-table-not-filtered-by-ring-depth.md`.
- Code read directly:
  - `canonicity.rs` l.1-120 and l.640-1205;
  - `network_pins.rs` (full);
  - `gadgets.rs` l.140-236 and l.585-600;
  - `block_tx24.rs` l.210-250, l.1280-1300, l.2940-2990, l.3237-3380, l.3770-3830, l.4095-4180;
  - `fork_domain_model.rs:283-292`;
  - `signing_domain.rs` l.1-100;
  - `bridge_block24.rs` PI layout l.51-69;
  - `pipeline.rs:904-911, 1030-1043` (grep);
  - `abi.rs:55-250`;
  - `server.rs:120-320`;
  - `vk.rs:320-350`;
  - `gen_fold_vk.rs:40-100`;
  - `fold_core.rs:286-307` (grep);
  - node files: `fold_vk.hpp`, `fold_vk.gen.h` header, `aggregate_verifier.hpp`, `aggregate_verifier_fold.cpp`, `history_receipt_verifier_fold.cpp`, `prover_client.cpp:780-840`, `init.cpp:480-520`, `node_context.cpp` (l.540-560, 1131-1136, 4200-4250, 4360-4400, 4668-4682, 5240-5280), `chainparams.cpp` (l.38-44, 113-123, 205-225), `chainparams.hpp:31-40`;
  - `conformance/{mainnet,regtest}/fold_vk.json`;
  - `node/test/consensus/fold_aggregate_kat_test.cpp` (grep);
  - `ci/rebake.sh` and `ci/check_vk_fresh.sh` (grep).

---

## Argument summary

### B. Network-id derivation from genesis (with child l.92, Network and signing-domain binding)

**Claim (strongest reading).** For every aggregate accepted by any in-tree verifier, the network-id PI (`NET_OFF_CLASSED`, 2 limbs) equals `network_of(id_genesis)`, where `id_genesis` is the aggregate's `id_initial` PI. This holds as a circuit constraint, not as something the verifier must remember to compare. Child: for every covered block at height h, the network id and fork id that the block AIR binds into transaction signature digests are `network_of(id_genesis)` and `fork_id_at(network, h)`. Adversary: a prover choosing every witness, the inner proof and all proof bytes.

**Argument.**
1. *Table is a constant.* `genesis_network_table()` (`network_pins.rs:18-24`) returns Mainnet None, Testnet `b6d0…deac`, Regtest `6ce4…6877`. `c_pin_network_from_genesis` drops None rows, asserts the table is non-empty and well-formed (distinct networks and ids), and bakes each row's 16 id groups and network-id limbs as circuit constants (`canonicity.rs:62-90`). Any edit changes the fold VK, which the node pins by SHA-256.
2. *Selection is sound.* Each `sel` is `add_virtual_bool_target_safe` (boolean-constrained), and `Σ sel = 1` (l.91). For the selected row, `sel·(id_initial[g] − gid[g]) = 0` forces equality on all 16 groups. With distinct ids, exactly one row can be selected for a given `id_initial`, and an `id_initial` outside the table is unsatisfiable. `network[0..2] = Σ sel·net_limb` (l.92-95). So `network = network_of(id_initial)` in-circuit.
3. *Applied every step, carried unchanged.* `c_pin_network_from_genesis` is called unconditionally in the classed builder (l.1065), not under `condition`. `id_initial` is connected to `inner_id_initial` (l.1055) and `network` to `inner_network` (l.1063). On the base branch the inner proof is a dummy, but both values are still pinned by the table at that step. On the base branch `id_initial` also equals block 1's hashPrev (l.1056-1059 with `condition = 0`). So one network is fixed for the whole chain and is a function of the genesis the chain is rooted in.
4. *Per-block weld.* `network[l] = Σ class_sel·class_block.PI_NETWORK[l]` (l.1066-1072). `class_sel` is one-hot (l.689-705), so the verified block wrapper's `PI_NETWORK` equals the fold network.
5. *Block AIR (child l.92).* The constraints at `block_tx24.rs:4119-4174` are emitted without a row selector, so they hold on every row:
   - `FD_SEL` is boolean and one-hot across the `FD_PAIRS` rows of `production_pairs()`. Production gating of `fork_pair_table()` is a ticked sibling.
   - `FD_HB` is a 29-bit recomposition equal to `PI_HEIGHT_lo + 2^16·PI_HEIGHT_hi`.
   - For the selected row: `hb − h_i = FD_E ≥ 0` and, when a next entry exists, `next − 1 − hb = FD_G ≥ 0`. Both slacks are 29-bit, and `2·2^29 + 1 < p` holds by a const assert (l.233-235), so these comparisons cannot wrap.
   - `FD_D` limbs equal the selected row's `f_i` limbs, and `PI_NETWORK` limbs equal the selected row's `net` limbs.
   - Rows are grouped per network, and `next` is the next entry of the same network's schedule (`fork_domain_model.rs:283-292`). Selecting another network's row would force a different `PI_NETWORK`, which step 4 forbids. So the selected row is the entry of `network_of(id_genesis)` active at h.
   - The digest's w0 words 8-11 are `PI_NETWORK` and `FD_D` (l.4112-4115), so every signature binds this pair. `PI_HEIGHT` is welded to the fold's canonical height (`c_bind_height_limbs`, `canonicity.rs:1112-1120`; ticked sibling).
6. *Bridge side.* When `bridge_sel` is set, the bridge aggregate's network and height PIs equal the fold network and the block height (`gadgets.rs:209-233`). The bridge AIR has the same FD fragment (`bridge_block24.rs:2088-2130`).
7. *Consumers.* The node always passes its own genesis:
   - `DeriveAggVerifyInputs` and `VerifyAggregateForAncestor` copy `A->GetAncestor(0)->GetBlockHash()` (`node_context.cpp:4367-4376, 4388-4398`);
   - that hash is asserted equal to the chainparams constant at startup (`chainparams.cpp:193, 225`);
   - the bytes match the fold table, reversed-display (checked: `acde…d0b6` reversed is `b6d0…deac`, and `7768…e46c` reversed is `6ce4…6877`).

   `verify_aggregate_impl` checks `pis[id_initial] == gid` (`abi.rs:144`) and `pis[NET_OFF_CLASSED..+2] == network_of_genesis(gid)` (l.165-176). An unpinned gid gives rc 5. The history-receipt path checks the same network (l.222-230). The daemon verify socket calls the same ABI (`server.rs:153, 298`). Light-serve does no proof verification (grep for `Verify` in `rpc/light_serve.cpp` finds nothing). The release screen takes its network from the node's `SigningNetworkId`, not from an aggregate, so it is outside this item. The node's chain-type mapping (MAIN 1, TESTNET 2, else 3; `chainparams.hpp:31-40`) agrees with `Network` (`signing_domain.rs:14-19`).

**Failure-mode cross-check.**
- Network from a free witness: no. It is a table constant selected by `id_initial`.
- Base case only: no. The pin applies on every step.
- Selector on a gated row only: no. The FD fragment is unconditional.
- Field wrap in the range check: excluded by the const assert.
- Duplicate genesis ids: refused by `genesis_network_table_is_well_formed`, which the builder calls.
- Mainnet fallback: mainnet is None, so it fails closed (rc 5, then `Invalid`). That is a liveness matter, not acceptance.

**Confirmation scenarios.**
- (i) In a throwaway copy, prove a classed fold step with `id_initial = regtest gid` and `network = 2`, and expect the prover to fail.
- (ii) Use the `test-fixtures` `forge_fork_pairs_for_test` to set a block's `PI_NETWORK` to 2 while the fold is regtest, and expect the fold to be unprovable.
- (iii) Call `verify_aggregate_authenticated_pis` with a valid regtest fixture but gid = testnet, and expect rc 5. `fold_aggregate_kat_test.cpp` "wrong_genesis_id" already covers the id half.

### C. Ring-depth / key correspondence

**Claim.** Each ring depth (7: mainnet and testnet; 3: regtest) has its own fold VK. Every verifier that accepts aggregates selects the VK from the node's configured ring depth and the header's ruleset, never from proof-supplied data. With no key for that depth and ruleset, it rejects. Adversary: a peer or prover choosing aggregate bytes, plus a hostile daemon.

**Argument.**
1. *Distinct keys.* `fold_vk.gen.h` embeds `FOLD_VK` (sha `e158…830f`) and `FOLD_VK_REGTEST` (sha `060d…b67e`), generated from `conformance/{mainnet,regtest}/fold_vk.bin`. The fold circuit depends on depth through `q_genesis_at(&c24, ring_depth)` (`canonicity.rs:975-985`), the ring path length (l.848-872) and the slot width (l.1106-1111), so the two VKs are different circuits. A proof from one cannot pass the other's `check_cyclic_proof_verifier_data` (`abi.rs:126-128`).
2. *Selection.* `FoldVkFor(rules_version, ring_depth)` returns:
   - `FOLD_VK` only for `(1, 7)`;
   - `FOLD_VK_REGTEST` only for `(1, 3)` when it is non-empty;
   - otherwise empty.

   Inputs:
   - `ring_depth` is `m_params.GetConsensus().nRingDepth`. That is 7 by default (`chainparams.hpp:59`) and 3 for regtest (`chainparams.cpp:215`). It is checked against coinbase maturity (`chainparams.cpp:113-123`) and is not settable by the peer.
   - `rules_version` is the header's `rulesVersion`. The node rejects anything other than 1 before indexing, and the fold pins it in-circuit (ticked sibling l.75).
   - The proof contributes nothing to key choice.
3. *Callers.*
   - `FoldVerifier` (`aggregate_verifier_fold.cpp:34-37`) uses the selection above and is installed with `RingDepth()` (`init.cpp:504`).
   - History receipts use `FoldVkFor(in.rules_version, RingDepth())` (`node_context.cpp:5262-5264`).
   - Daemon path: the daemon verifies under its own baked key (`server.rs:122-160`). The node checks that key's SHA-256 against `FoldVkFor(RULES_VERSION, m_ring_depth)` on every verify-socket connect and reconnect (`prover_client.cpp:404, 618, 805-817`).
   - The daemon is spawned with the node's depth (`init.cpp:466`), and `PreflightVkDigest` cross-checks the circuit the daemon baked at that depth against the pin.
4. *Absent key.* `FoldVerifier` returns `VK_UNAVAILABLE` (2). `ClassifyAggCoverage` maps 2 to `ConfigUnavailable` (`node_context.cpp:4212-4213`), and `AggproofAccept` rejects that (l.4677-4680). The coverage gate counts only rc 0 as covered (l.553-560). A history-receipt request returns `HISTORY_VK_UNAVAILABLE`. A daemon with a mismatched key is disconnected (`prover_client.cpp:404-412`), and the verdict is then `VERIFIER_UNAVAILABLE`, which also rejects. Every branch fails closed.
5. *Gap, known.* The fold's genesis table is not filtered by depth, so a depth-3 key accepts a testnet-genesis claim. In-tree paths are unaffected because depth and gid come from the same chainparams. Filed as `fold-genesis-table-not-filtered-by-ring-depth` (Info). Not re-filed.
6. *Fragility, not filed.* Which depth a baked key was built at is recorded only by process: `ci/rebake.sh:84-91` runs default depth 7 and `RING_DEPTH=3`, and `ci/check_vk_fresh.sh` re-derives both. `fold_vk.json` has no `ring_depth` field. The node's startup check (`CheckFoldVkDigest`) compares bytes to a digest from the same generated header. The KAT test (`fold_aggregate_kat_test.cpp:268, 289-310`) verifies each fixture under `MakeFoldVerifier(depth)`, but KATs and VKs come from the same bake, so a bake at the wrong depth would still pass it. If the slots were swapped, honest aggregates would be rejected (liveness). Attacker benefit only arises through the known issue above. I record this as a proposed list addition rather than a new issue.

**Known pending (recorded once).** `conformance/*/fold_vk.json` shows `standard_recursion_config_kb (174w/64rw/21ch/sec100)` and outer FRI 54 query rounds / pow 22, which predate the recursion-profile raise (23/59/62). This is known and pending rebake, so no further effort was spent on it.

**Confirmation scenarios.**
- (i) Unit test: `FoldVkFor(1, 5)` and `FoldVkFor(2, 7)` return empty, and `FoldVerifier(5).Verify(...)` returns 2. Then check that `AggproofAccept` returns false for that verdict.
- (ii) Cross-depth negative: verify `conformance/regtest/aggregate_kats/aggregate.bin` under `FOLD_VK` and expect rc 4 (cyclic VD mismatch).
- (iii) Add `ring_depth` to `fold_vk.json` and assert it in `gen_fold_vk.py` against the slot it fills.

### D. Bridge branch selector derivation

**Claim.** In every accepted aggregate, for every covered block:
- (a) `bridge_sel` is a deterministic in-circuit function of the block's bridge-op digest;
- (b) when `bridge_sel = 0`, the registry and nullifier roots leaving the block equal those entering it;
- (c) a block whose trace contains any lock, release or register operation has `bridge_sel = 1`, so the registry/nullifier transition must be the one proven by the bridge aggregate.

Adversary: a prover choosing all witnesses.

**Argument.**
1. *Selector is derived, not witnessed.* `c_bridge_fold_weld` computes `bd_all_zero = AND_i is_equal(block_digest[i], 0)` and `bridge_sel = NOT bd_all_zero` (`gadgets.rs:175-176, 591-600`). `c_bind_bridge_domain` recomputes the same function from the same targets (l.220-221). No boolean witness is introduced. `is_equal`, `and` and `not` are the standard plonky2 gadgets with constrained outputs.
2. *Digest source.* In the classed production fold, `block_digest[j] = Σ class_sel·class_block.PI[PI_BRIDGE_OP_DIGEST + j]` (`canonicity.rs:819-832`). With `class_sel` one-hot, this is the verified block wrapper's PI, under a key fixed by the fold (ticked sibling l.58/59).
3. *Block AIR semantics of the digest* (`block_tx24.rs:3818-3828`):
   - `BDACC = 0` on the first row;
   - on transitions, `next = Poseidon2(BDACC ‖ leaf)` when `g_bdacc = 1`, else `next = BDACC`;
   - `BDACC = PI_BRIDGE_OP_DIGEST` on the last row.

   `g_bdacc = sc1·(SLOCKW + SRELW + SREGW)`, where `sc1` is a preprocessed column (`block_tx24.rs:3306-3310, 3237-3245`) fixed by the class's pinned preprocessed commitment (`canonicity.rs:836-847`). The flags are boolean (l.3335-3337), constant across a segment (l.3364-3366), and exclusive with coinbase (l.3378). `slock`/`sreg` sum into `ISACT` (l.3360), and `srel` implies `sins` (l.3363). So any segment carrying a bridge flag folds exactly one Poseidon2 output into BDACC, and the final digest is all-zero only with negligible probability (12-limb Poseidon2 output equal to zero, under the hardness assumption). A digest of zero therefore means no bridge-op rows.
4. *Flags are tied to the header.* The same `leaf` (with `op_type = sins + … + 3·slock + 3·srel + 5·sreg`, i.e. 3/4/5 because `srel ⇒ sins`, matching native `bridge_op_digest_of_slots` at l.2958-2995) also folds into `DACC` on all active c1 rows (l.3812-3817). `DACC` is the executionRoot PI welded to the header's executionRoot (`canonicity.rs:808-817, 914`). So a header that commits bridge-op leaves forces the flags. A block cannot be presented to the aggregate as bridge-free while its header commits bridge ops. Also, `block_digest` enters the header's bridgeRoot (step 6).
5. *No-op branch is identity.* For each of registry and nullifier (`gadgets.rs:179-193`):
   - `initial` is pinned to the genesis constant;
   - `x_entering = mux(condition, inner_latest, initial)`;
   - `latest = select(bridge_sel, agg_out, x_entering)`.

   With `bridge_sel = 0`, the latest roots are exactly the entering roots, and the agg's in-roots, digest-in and digest-out are unconstrained but unused. With `bridge_sel = 1`, the agg in-roots equal the entering roots, the agg digest-in is 0, the digest-out equals `block_digest` (l.186-199), and the agg network and height equal the block's (`c_bind_bridge_domain`). PI offsets 0/12/24/36/48/60 and 72+ match `bridge_block24.rs:51-69` and the compressed wrap's registration order (`pipeline.rs:904-911, 1041-1043`).
6. *Header tie.* `bridge_root = c_bridge_root(reg_latest, null_latest, block_digest)` is connected to the header's `PW_OFF_BRIDGEROOT` words (`canonicity.rs:1138-1143`), which are inside the in-circuit block id.
7. *Production shape.* Production bakes `Some(&bridge)` (`gen_fold_vk.rs:86`, `fold_core.rs:307`). In the `None` variant, `block_digest` is ignored and bridgeRoot is pinned to 0, so that variant would not enforce (c). It is built only in the `--bridge` measurement branch (`gen_fold_vk.rs:51-73`, which returns before baking) and in tests.

**Failure-mode cross-check.**
- Selector as a free boolean witness: no.
- Identity aggregate consumed while unbound: its outputs are ignored when `bridge_sel = 0`.
- Selector gated on a prover-controlled row: no, because `sc1` is preprocessed.
- A bridge flag on a coinbase segment to dodge the executionRoot fold: excluded by l.3378.
- Release rows counted as plain inserts: `op_type` differs (4 vs 1) in the executionRoot leaf, so the header pins it.

**Confirmation scenarios.**
- (i) Fault injection: in a test build, replace `bridge_sel` with a free `add_virtual_bool_target_safe` and confirm that an existing bridge-lock fold test now accepts a `bridge_sel = 0` witness with unchanged registry root. That shows the derivation is load-bearing. Then restore and confirm the test is unprovable.
- (ii) Prove a block with one lock and a dummy bridge agg, and expect failure at `g_bd_out`.
- (iii) Use `set_forge_preprocessed_cell_for_test` to clear `SC1` on a lock segment's c1 row, and expect the fold to reject at the preprocessed-commitment pin.

### A. Upstream advisory coverage (deferred)

**Claim.** Every advisory published against Plonky3 or plonky2 (upstream and the Telos forks) after the vendored bases (`cf7bd91`, `3244adf7`) is patched in the vendored code or unreachable in the production configuration.

**What can be said in-tree.** `prover/validity/vendor/PATCHES.md:48-57` records six dispositions: m23j patched; 3g92 unreachable; hj49 unreachable (plonky2); vrmm patched; f69f patched; vj64 not applicable. Earlier runs re-checked each against code. I did not re-derive them. `prover/fold/vendor/PATCHES.md` has no advisory section. The completeness half needs the published-advisory set, which is not in the tree. Deferred (see Items deferred for the artifacts needed).

---

**Issues filed**: none. The only gap found in this batch (C, genesis/ring-depth pairing not enforced by the key) is already filed as `issues/plausible/fold-genesis-table-not-filtered-by-ring-depth.md`.

**Unanchored findings**: none.

**Out-of-scope / out-of-batch observations** (not filed):
- The daemon `OP_VERIFY` handler ignores the request's `rules_version` (`server.rs:137, 282`) and always verifies under its single baked key. This is harmless today: the fold pins `rulesVersion = 1` in every header preimage, and `FoldVkFor` returns nothing for other values. If a second ruleset is ever added, the daemon path would not select by ruleset while the in-process path would. Recorded as a fragility only.
- `ABI rc 2` ("VK failed to decode") shares the value `VK_UNAVAILABLE = 2` (`aggregate_verifier.hpp:26-27`). A corrupt embedded VK therefore classifies as `ConfigUnavailable`, which still rejects. This is not an acceptance issue.

**Items to add to enumeration lists** (not applied in this run):
- **To `security-properties.md`** (under l.93): `Baked key depth provenance — each embedded fold VK records the ring depth it was built at and the generator/build asserts it matches the slot (FOLD_VK ↔ 7, FOLD_VK_REGTEST ↔ 3), so key ↔ depth correspondence does not rest on CI recipe alone.`
- **To `security-properties.md`** (under l.91): `Genesis-table selection applied on every step — the network pin is enforced unconditionally per fold step, not only on the base branch, so the carried network cannot drift from id_initial.` (argued here; closes)
- **To `failure-modes.md`**: `Verifier keyed by a parameter the request carries but the backend ignores (daemon OP_VERIFY rules_version), so multi-ruleset selection silently collapses to one key.`
- **To `failure-modes.md`**: `Bridge selector computed from a digest whose accumulator is gated by a prover-controlled (non-preprocessed) row selector, so bridge-op rows can be skipped and the digest left at the empty value.` (checked: not present here, since sc1 is preprocessed)
- **To `code-locations.md`**: `node/src/chainstate/chainparams.cpp` l.38-44, 113-123, 193, 215-225 (genesis hash constants, nRingDepth invariants); `node/src/chainstate/chainparams.hpp:31-40, 59` (SigningNetworkId, nRingDepth default); `node/src/node/node_context.cpp` `ClassifyAggCoverage`/`AggproofAccept` (4202-4214, 4668-4682); `ci/check_vk_fresh.sh`, `ci/rebake.sh:84-91` (key ↔ depth provenance).
- **To `spec-statements.md`**: none new. The argument relied on code. spec.tex l.2392-2396 ("Different ring depths require their corresponding network keys") is cited by the known issue.

**Missing from targets**:
- `targets/upstream/` (pristine `plonky3-telos-cf7bd91`, `plonky2_goldibear-3244adf7`, `plonky3-upstream-main`, `ADVISORIES.md`). The operator init note says it was placed, but it is absent from this container. It is needed for A.
- A GHSA/RustSec export for Plonky3, plonky2 and the Telos forks. Needed for A.

**Ambiguities / uncertainties**:
- B's wording "not supplied independently": both the circuit and the ABI also check the network against the caller's gid. That is redundant with the in-circuit derivation, but harmless. The strongest reading (the circuit alone forces network = f(id_genesis)) holds.
- D's "(c) prover cannot choose the identity branch for a block with bridge operations" is argued relative to the block's *trace and header* (executionRoot and bridgeRoot). Correspondence between the trace and the block *body* is the ticked sibling l.78 (witness-to-body) and the native payloadRoot path. It is not re-argued here.
- C's correspondence between keys and depths rests on CI process. See the proposed list addition.

**Notes**:
- Siblings l.96-99 (bridge-op digest/bridgeRoot binding, op-bound consistency, intra-block sequencing, in-circuit release verification) are touched by D's argument (PI offsets, digest-in = 0 and digest-out = block_digest, the bridgeRoot weld) but are not claimed. A future dispatch should label them.
