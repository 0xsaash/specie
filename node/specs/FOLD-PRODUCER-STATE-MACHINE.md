# Aggregate Producer (node side) — normative specification

This document specifies the required behavior of the node's aggregate producer: the component that drives
Rule-aggproof coverage production and the node side of the boundary to the fold daemon (`specie-proverd`). It
states what a conforming node MUST and MUST NOT do when it produces coverage for a block, adopts relayed
coverage, reorganizes, recovers after a restart, or handles a fault.

The key words MUST, MUST NOT, SHALL, SHOULD, and MAY are requirement levels.

## Scope and boundary

**In scope:** the node's producer driver — its state, its cursor, the aggregate store and
CoinState it owns, how it assembles the per-block witness, how it issues the fold call, and how it reacts to the
result. This is the produce-path companion to `node/specs/CSM-STATE-MACHINE.md` (connect/fork-choice); where they meet
— the coverage gate that withholds an uncovered block — CSM is authoritative for the gate and this document for
its input.

**Out of scope (the prover spec):** everything inside the fold daemon — the baked VK, the fold circuit, the
witness consumption, the daemon's statelessness, its in-circuit weld, and the durable VK cache. Those are
specified in `prover/fold/docs/fold-prover-interface.md`. The two documents cross-reference by section; the
witness-bundle byte layout is defined in the prover spec §5.3 and pinned by
`conformance/witness_bundle_v1.json`.

**Boundary.** The two sides meet at a single call, `FOLD(prev_agg, block, witness_bundle) → (rc, agg)` (§4), and the
`witness_bundle` wire format (§7). The node's side of both is normative here and the daemon's side in
the prover spec; the wire format is pinned by a shared KAT (§7c). The daemon holds no
chain state; the node owns all of it. This document states what the node supplies and expects, not how the
daemon is built.

## Conformance

An implementation conforms if and only if it satisfies every MUST and MUST NOT here. The producer tests under
`test/unit/consensus/` and `test/unit/node/` and the shared `conformance/witness_bundle_*.json` KAT check
conformance. Where this document and the code disagree, one of them is defective.

In the conformance cross-map (§9), ✓ marks a requirement with a direct pinning test and ⚠ a requirement that
no test exercises. Unmarked rows are unclassified.

---

## 1. State the node owns

| state | keyed by | durability | authority for |
|---|---|---|---|
| aggregate store | block hash | durable | which aggregates exist, and their verified-ness (§1b) |
| CoinState (state SMT + ring + registry + nullifier) | — | durable | the ledger state at every connected height; the witness source (§7) |
| active branch `B` | — | derived from the block index | the branch coverage is measured against |

The node MUST NOT keep a mutable coverage-height scalar. The aggregate store is keyed by block hash, never by
height: an aggregate is correct for its block regardless of which branch is active. The node holds no
copy of the fold VK or the daemon's state; those are the daemon's (out of scope).

### 1a. Derived: `cov(B)`

`cov(B)` for the active branch `B` is the highest height `H` such that the aggregate store holds a verified
aggregate for `B`'s block at `H`, contiguously covered from `B`'s base. It is computed by walking `B`'s blocks and
probing the store by block hash, the same branch-aware predicate the coverage gate applies (`OnSameBranch` /
`CoverageForBranch`). The node MUST re-derive `cov(B)` whenever `B` changes (tip advance or reorg); it MUST NOT
carry it as a mutable integer and MUST NOT compute a reorg's new value by arithmetic such as `min(cov, fork_h)`
(§8a).

### 1b. Verified-ness of an aggregate

An aggregate is verified if it was checked by the fold verifier before being stored, either by the peer-relay
path (`VerifyAndStoreAggregate`) or by the producer's own produce-time verify. The node MUST treat only stored,
verified aggregates as coverage or as a fold input, and MUST NOT store or fold on an unverified aggregate. The
verifier is stateless and runs on the daemon's `.verify` socket or in process (`MakeFoldVerifier`); its
internals are out of scope.

---

## 2. Events

| event | node entry point |
|---|---|
| daemon ready (fold call available) | producer driver init (`StartProducerThread`) |
| tip advanced | `DriveProducer` (post-connect) |
| reorg | `DriveProducer` on a branch switch (`UpdateForReorg`) |
| fold completes | the async `FOLD` reply (off `cs_main`) |
| commit | aggregate-store `Write` |
| coverage adopted (relayed / pre-existing self) | store probe during a driver step (§5, ADOPT) |
| restart | producer driver init after node restart |

---

## 3. Disposition polarity

The node MUST classify every `FOLD` result into exactly one of three polarities and act accordingly. This mirrors
CSM §3, restricted to what the producer can observe.

1. **Permanent (rc > 0).** The daemon reports a produce/verify disagreement: the supplied inputs do not
   authenticate against `prev_agg`'s committed roots, or the produced aggregate fails its own verify. Once the
   node's own pre-send checks (§4/§7b) have passed, this is an inconsistency between the node's state and the
   proven state, which is a consensus fault. The node MUST halt production visibly (HALTED, §5) and MUST NOT retry the
   same block indefinitely.

2. **Retriable, non-consensus (rc < 0).** A node-fixable condition, never a verdict. The daemon returns a typed
   reason (prover spec §6.1) and the node handles two sub-cases differently:
   - *transient* (daemon unavailable, caught panic, resource failure): the node MUST re-issue `FOLD` with
     identical arguments. The prover spec guarantees that re-issue is safe.
   - *`BundleDecode`* (codec, version or depth skew in `state_depth` or `ring_depth` (§7c), or a bundle over
     `MAX_BUNDLE_SIZE`): the node's own encoding fault, not a consensus fault. The node MUST NOT halt and MUST
     NOT repeatedly re-issue identical bytes; it MUST surface the reason for a re-encode or version reconcile.

   Decode, version and size errors MUST take `rc < 0`, never `rc > 0`. This is what allows the node to treat
   any `rc > 0` after its pre-send checks have passed as a consensus fault and halt.

3. **Success (rc = 0).** The node MUST durably commit the aggregate (§6/I5) before treating its height as
   covered.

**Never condemn.** No producer result, including a permanent HALTED, MAY mark a block `BLOCK_FAILED_*` or
condemn a branch. A block the node cannot cover is withheld, not condemned: the coverage gate leaves it
unconnected and retriable when coverage arrives from a peer or a repaired producer. `BLOCK_FAILED_VALID`
originates only from CSM connect-time consensus checks (`InvalidBlockFound`), never from the producer. Coverage
is a live availability predicate (CSM §3, not-yet-available), never a verdict.

---

## 4. The node's side of the `FOLD` call

The boundary is one call:

```
FOLD(prev_agg, block_wire, witness_bundle) -> (rc, agg)
```

What the node MUST supply:
- `prev_agg` — `agg(H-1)`, taken only from the aggregate store (§1b); empty for the base step. Specie genesis is height 0; the first fold is height `H==1`, whose `prev_agg` is empty (it
  folds onto the daemon's internal genesis), so there is no `agg(0)` and the node MUST NOT expect or store one.
  The node MUST NOT supply un-vetted bytes from any other source.
- `block_wire` — the 292-B header ‖ producer body for block `H`.
- `witness_bundle` — the Merkle multiproofs the fold consumes, extracted against `R_{H-1}` per §7. The node MUST
  ensure the bundle was extracted against the CoinState whose root equals block `H-1`'s committed `stateRoot`
  (§7b) before issuing the call.

The node MUST handle the reply per §3: commit on `rc=0` (I5). On `rc<0` it branches on the typed reason (I4):
a transient result is re-issued with identical inputs; a `BundleDecode` result is surfaced and re-encoded or
version-reconciled (RECONCILE→ASSEMBLE, or STALLED), never re-issued unchanged and never halted. It halts only on
`rc>0`, and never condemns a block (I6).

**Daemon guarantees.** The node relies on three daemon guarantees, specified in the prover spec
(`prover/fold/docs/fold-prover-interface.md`): (a) `FOLD` is a pure function of its arguments given the VK, so
re-issue is safe and there is no cursor to manage; (b) the daemon verifies the supplied witness in-circuit and
fails closed (`rc>0`) on a bundle that does not authenticate; (c) the daemon returns a typed reason identifying
the failed weld, whose sign obeys §3 (decode/version/size = `rc<0`; root/π disagreement = `rc>0`), never
collapsed to a single code. The node MUST NOT depend on any daemon-held chain state, cursor, or `RESET`/snapshot
operation; a conforming node issues only `FOLD` (produce) and the store's verify (§1b).

The daemon holds no chain state between calls, but it MAY derive per-call intermediate artifacts that are a pure
function of the supplied bundle. For a block without a bridge operation, the daemon builds the identity bridge
aggregate from the node-supplied registry/nullifier roots and its fixed sample proofs, and may memoize it by that
root pair (prover spec §4). This holds no chain state and needs no `RESET`. The node MUST NOT assume the daemon
performs no such per-call derivation.

---

## 5. Producer state machine

The node runs one producer driver. `tip` is the active-chain tip height; `AGG_LAG` the coverage-lag constant.
`H` denotes `cov(B)+1`.

### States
- **COLD** — the fold call is unavailable (daemon starting). No `FOLD`. Daemon readiness and its cost are
  specified in the prover spec; the node does not produce until the call is available.
- **IDLE** — ready; nothing to do (`cov(B) == tip`, or `cov(B)+AGG_LAG ≥ best_header`).
- **ADOPT(H)** — the store already holds a verified `agg(H)` for `B@H`; advance without folding.
- **ASSEMBLE(H)** — the store has no aggregate for `B@H`; extract `witness_bundle@H` atomically against the
  CoinState pinned at `R_{H-1}` (§7b).
- **FOLD(H)** — the fold call for block `H` in flight, off `cs_main`.
- **COMMIT(H)** — durably writing `agg(H)`; only a confirmed write lets `cov(B)` re-derive to ≥ H, then relay.
- **RECONCILE(H)** — a `FOLD` returned `rc < 0` with a `BundleDecode` reason; surface the typed reason and
  attempt a re-encode / version reconcile. If it produces a corrected (different) encoding, re-enter ASSEMBLE(H);
  if no re-encode can change the outcome, go to STALLED. It MUST NOT re-issue identical bytes and MUST NOT HALT.
- **HALTED** — a `FOLD` returned rc > 0 (Permanent, §3). Operator-visible and terminal for this node's
  production; withholds coverage, condemns nothing.
- **STALLED(decode)** — a `FOLD` returned `rc < 0` with a `BundleDecode` reason (codec / version / `state_depth`
  or `ring_depth` skew, or over-`MAX_BUNDLE_SIZE`) that a re-encode / version reconcile could not resolve, e.g. a
  hard `ring_depth`/VK-config mismatch, where the node has one `ring_depth` and re-encoding yields the identical
  bytes. Operator-visible; withholds coverage, condemns nothing. HALTED is a consensus fault (`rc > 0`);
  STALLED is the node's own encoding or configuration fault (`rc < 0`). A decode error MUST never reach HALTED
  (§3). STALLED means the codec, version or build needs fixing; HALTED means the node's state diverged from
  consensus. STALLED exits to ASSEMBLE once the skew is reconciled.

### Transitions (normative)
```
COLD        --ready-->                     IDLE
IDLE        --tip_advanced (cov(B)<tip)-> probe store for B@H
              --held-->                    ADOPT(H)
              --not_held-->                ASSEMBLE(H)
ADOPT(H)    -->                            IDLE          // cov(B) re-derives ≥H; loop finds the next gap
ASSEMBLE(H) --bundle_ready-->              FOLD(H)
ASSEMBLE(H) --bundle_stale-->              ASSEMBLE(H)   // tip moved during extract; re-extract at the new parent
FOLD(H)     --rc=0-->                       COMMIT(H)
FOLD(H)     --rc<0 (transient)-->          FOLD(H)       // re-issue the same (prev_agg,block,bundle) in hand; never re-extract, never a reset
FOLD(H)     --rc<0 (transient, fold call unavailable)--> COLD  // daemon gone: await ready and back off
FOLD(H)     --rc<0 (BundleDecode)-->       RECONCILE(H)  // surface the typed reason; re-encode / version-reconcile
RECONCILE(H) --reconciled-->               ASSEMBLE(H)   // corrected codec/version ⇒ re-emit different bytes (never identical)
RECONCILE(H) --unreconcilable-->           STALLED       // non-condemning; not HALTED; no identical re-issue
FOLD(H)     --rc>0 (permanent)-->          HALTED
STALLED     --skew reconciled-->           ASSEMBLE(H)   // codec/version/config fixed; never a reset
COMMIT(H)   --write_ok-->                  IDLE          // cov(B) re-derives ≥H
COMMIT(H)   --write_failed-->              COMMIT(H)     // node's own fault: retry; persistent -> SYSTEM_ERROR halt
*           --reorg(B')-->                 IDLE          // B:=B'; cov re-derives on B' (§8a); an in-flight FOLD
                                                         //   runs to completion and COMMITs (I7)
*           --restart-->                   COLD          // resume from the store (§8); no re-fold of history
```

The node MUST prove blocks sequentially (`H = cov(B)+1`), one `FOLD` in flight at a time, because the cyclic-IVC
fold requires `prev_agg = agg(H-1)`.

ASSEMBLE is entered only to build or rebuild a bundle. A transient `rc<0` MUST NOT route through ASSEMBLE:
re-extracting can re-pin the view, hit `bundle_stale`, or emit different bytes, which would violate I4's
identical-inputs requirement. The already-assembled `(prev_agg, block, bundle)` for `H` is
immutable once validated against `R_{H-1}` (a later same-branch tip advance does not change block `H` or
`R_{H-1}`), so a transient re-sends it (FOLD→FOLD). ASSEMBLE is entered only for a new or changed bundle:
first assembly, `bundle_stale` during extraction, or a `RECONCILE` re-encode (different bytes by design).

---

## 6. Invariants

- **I1 (store-derived, branch-relative cursor).** The node MUST re-derive `cov(B)` from the durable aggregate
  store against the active branch — never a cached scalar, never decremented by arithmetic. A daemon restart MUST
  NOT move `cov`; a reorg MUST re-derive it. Re-derivation is a correctness property (`cov` is a function of the
  store and the branch); it does not require re-scanning the whole branch per event. An implementation MAY
  memoize per branch epoch and bound the walk to the uncovered suffix, as the `CoverageHeight` /
  `kServeWalkLimit` walk does.
- **I2 (single in-flight, sequential).** At most one `FOLD` in flight; `H` MUST be exactly `cov(B)+1`.
- **I3 (no daemon rollback).** No transition MAY issue a daemon `RESET` or rely on daemon-held chain state. A
  reorg is a node-side branch switch and `cov` re-derivation. The daemon's identity-aggregate memo (§4) is not
  chain state and is permitted.
- **I4 (transient ≠ decode ≠ fault).** A `rc < 0` result MUST NOT reach HALTED — only `rc > 0` MAY (§3/I6). The
  two `rc < 0` sub-cases (typed by the daemon, prover spec §6.1) are handled distinctly: a *transient* `rc < 0`
  (`ProveFailed` resource failure) MUST re-issue the same `FOLD` with the identical `(prev_agg, block, bundle)`
  already in hand, without re-entering ASSEMBLE (§5); this is safe because the daemon is a pure function. A
  `BundleDecode` `rc < 0` MUST be surfaced and re-encoded or version-reconciled (RECONCILE, §5); the node MUST NOT
  re-issue identical bytes and MUST NOT HALT. A `BundleDecode` skew that no re-encode can resolve goes to STALLED
  (non-condemning), never HALTED.
- **I5 (durable-write-before-advance).** `cov(B)` MUST advance past `H` only after `agg(H)` is confirmed durable
  in the store. A failed store write is the node's own fault (disk/IO), retried or halted
  as SYSTEM_ERROR; it MUST NOT mark the block failed and MUST NOT advance the cursor. A store/cursor desync would
  make the gate withhold a connectable chain.
- **I6 (producer faults are liveness-only).** No producer state — HALTED and STALLED included — MAY mark a block
  `BLOCK_FAILED_*` or condemn a branch (§3 never-condemn). Both withhold coverage and wait; neither is a verdict.
- **I7 (an in-flight FOLD always commits).** A `FOLD(H)` that completes after a reorg made `B@H` non-active MUST
  be committed (obeying I5), never discarded or treated as stale. The aggregate is valid for its block, the store
  is hash-keyed, and ADOPT recovers it on a flip-back.
- **I8 (adopt, don't re-fold).** The node MUST treat a verified relayed aggregate and a self-produced one
  identically — both are coverage, both are valid `prev_agg`. It MUST NOT re-fold a height the store already
  covers on the active branch (ADOPT, §5).

---

## 7. Witness bundle — the node's emission

The witness bundle is the one chain-specific artifact the node supplies per block and the one byte-for-byte
shared surface across the boundary. This section specifies what the node MUST emit; how the daemon consumes
it is specified in the prover spec.

### 7a. Contents (by op class, authenticated against `R_{H-1}`)

The bundle has two ordered streams, because the state tree and the bridge trees are touched by different op
sets in different orders. A single stream in `ICoinState::Apply` order cannot represent a block with a bridge op.

1. **State-SMT (S) stream — class-padded AIR segment order.** One `R_{H-1}` path per AIR segment, in canonical segment order:
   coinbase insert, matured-coinbase inserts, transaction segments (including bridge segments), then inactive
   class padding. Segments without a state-tree operation carry an untouched-slot placeholder. The daemon's
   in-circuit state fold consumes this class-padded stream in this order and count. The
   coinbase-only class-128 base step has 1,023 entries, including 1 coinbase placeholder and 1,022 inactive
   padding entries (pinned by `node_producer_env_tests.cpp`).
2. **Bridge (reg/null) stream — `block_tx24` AIR-segment order.** The registry/nullifier multiproofs, ordered as
   the bridge AIR folds them (op-3/op-5 in tx order, then the trailing op-4 — the exact segment order is prover
   §5's and is pinned byte-for-byte by the shared KAT). This is not `Apply` order: `Apply` does not
   contain op-3/op-5, so this stream is neither in `Apply` order nor 1:1 with the S stream. op-4 (release) appears
   in both streams: its S-insert in stream 1, its reg/null multiproof in stream 2.

Blocks without bridge ops carry no bridge entries. The S stream still has one entry per class-padded AIR
segment, while the bridge stream contains only the bridge witness for the block's bridge op. The two stream
counts and orders must not be inferred from one another.

The two streams describe the wire layout and are distinct from the daemon's two AIR folds. The
node emits an R_{H-1} S-path list and a bridge reg/null witness. The AIR has an R_prev membership fold that
reads the prior-root paths and a state-transition fold that reads live siblings reconstructed at prove time
from those paths and the block operations. The live siblings are not a second wire stream. The bridge
wire witness feeds the bridge reg/null weld, not either S fold. The bundle format is pinned byte-for-byte by
the shared KAT; the two AIR folds must not be used to infer two S-path lists.

| component | stream / order | when | per-touched-leaf content | node source |
|---|---|---|---|---|
| state-SMT paths | S — AIR segment order, class padded | every block | `{index, leaf, siblings[STATE_DEPTH]}` per segment, including untouched placeholders | Producer-trailing `R_{H-1}` view (§7b), never the live tip |
| coinbase-ring witness | separate ring field | every block | slot `h % RING_SLOTS`: `{index, leaf_old, siblings[RING_DEPTH]}` + maturing preimages. `q` / `q_new` are not on the wire (header / `prev_agg`) | CoinbaseRing witness |
| registry multiproof | bridge — AIR order | bridge blocks only | touched chain: `{leaf, path, reg_in, reg_out}` | Registry witness |
| nullifier multiproof | bridge — AIR order | release (op-4) blocks only | touched entry: `{path, null_in, null_out}` | Nullifier witness |

**Two independent depths.** The bundle carries paths in two different trees of two different depths:
- `STATE_DEPTH` = 30 — the state-SMT depth. Sets the S-path length `PATH_BYTES = STATE_DEPTH · W12_BYTES`
  (= 1440 B). It is a compile constant, the same on mainnet and regtest.
- `RING_DEPTH` = 7 mainnet / 3 regtest — the coinbase-ring depth. Sets `RING_SLOTS = 2^RING_DEPTH` (128 / 8),
  the ring auth-path length (`siblings[RING_DEPTH]`), and the maturation lookup `h − RING_SLOTS`. This is the
  depth that differs by network.

A regtest/mainnet difference changes the ring section (path length, slot modulus and maturation offset); the
S-path is 30 on both. A decoder MUST size the S-path from its compiled `STATE_DEPTH` (never from
`RING_DEPTH`) and the ring path from `RING_DEPTH` (never 30).

The bundle MUST carry only `R_{H-1}` authentication paths (the post-insertion `R_H`/`Q_H` paths are not sent;
the daemon reconstructs them in-circuit from the `R_{H-1}` paths + the ops applied in each stream's canonical
order (S in class-padded AIR segment order, bridge in AIR order, above); the circuit is the sole `R_H` check, prover spec §6). v1
blocks MUST carry no registry/nullifier components (stream 2 is empty).

**Maturation-preimage obligation.** The coinbase-ring witness for block `h` MUST include slot `h % RING_SLOTS`'s
maturing coinbase preimages `(amount, owner, salt)` — sourced from block `h − RING_SLOTS` (`RING_SLOTS =
2^ring_depth`, the coinbase maturity), which the node has in its block store. The daemon recomputes the
commitment and welds it to `ring.leaf_old`, so no matured coin is minted. This is a distinct node obligation
from the deposit/insert path and is pinned by a maturity-spanning KAT (§7c).

**Size and locality.** Bundle size is `O(class-padded segments × depth)`, bounded by the block's capacity class and
independent of total live-coin count, but it can be several MB: a ~100-byte tx input expands to a
~1.4 KB depth-30 path, so a full class-1024 block reaches `MAX_BUNDLE_SIZE ≈ 25 MB` (prover spec §5.1). The node
emitter MUST produce bundles within `MAX_BUNDLE_SIZE`. The bundle is local to the producer: the node feeds it
to its own fold daemon (loopback or same host), and it is never relayed over p2p; only `prev_agg` (≤ 512 KiB)
and the block bytes are relayed.

The emitter proves against a producer-trailing CoinState at `R_{H-1}`, not the live tip. It
assembles the class-padded S paths, the ring witness and maturation preimages, and any bridge witness before
encoding the versioned bundle (§7b–§7d).

### 7b. Consistency — extract against a pinned snapshot, not by holding `cs_main`

The extraction MUST be atomic against a single root, and MUST NOT hold `cs_main` for the multiproof walk. The
durable engine is leveldb-backed; a full block (~2,000 leaves × 30-deep ≈ 60k point reads) taken under `cs_main`
would be among the worst locks in the system. Therefore:

- Under `cs_main`, O(1): the node MUST pin a consistent read view as of `R_{H-1}` and record its root,
  then release `cs_main`.
- Off `cs_main`: perform the ~60k reads against the pinned view.

The pinned view MUST be `R_{H-1}`, and `H−1` is generally below the tip (coverage lags by up to `AGG_LAG`).
A leveldb snapshot created now (`GetSnapshot()`) pins the KV state as of the live tip (`R_tip`); it does not
reconstruct `R_{H-1}`. An as-of-`R_{H-1}` view comes from one of: a producer-trailing CoinState whose current
root is `R_{H-1}` by construction (it applies `H`'s effects only after `agg(H)` commits, mirroring the
FrontierFollower; the node uses this); a versioned engine that can serve a past root; or a snapshot retained
from when `H−1` was connected. A view of the live tip MUST NOT be used as `R_{H-1}`.

The `cs_main` hold for ASSEMBLE MUST be the O(1) pin, independent of block size. A block below a small reads
threshold MAY extract inline under `cs_main`, but the snapshot path is the default and the one sized for the
worst case. If the tip advanced such that the pinned view is no longer `R_{H-1}`, the node MUST emit
`bundle_stale`, discard the set, and re-assemble against the current parent. It MUST NOT issue a `FOLD` on a
stale bundle. The node's pinned-root check is the primary defense; the daemon's fail-closed weld (prover spec)
is a backstop.

### 7c. Pinning — a shared KAT, the version tag, and sequential bridge execution

The bundle byte layout is defined in the prover spec §5.3; §7d states the node's
conformance duties. §7a defines contents, not an encoding. Both codecs MUST
decode the shared `conformance/witness_bundle_v1.json` `bytes_hex` and re-encode
the same bytes. A codec fixture alone does not test the production emitter.
Conformance evidence must also cover:

- a chain of at least `RING_SLOTS + 1` blocks (nine at regtest ring depth 3),
  so an early coinbase matures and its preimage is emitted (§7a);
- blocks with several bridge operations, up to `MAX_BRIDGE_PROOFS = 32` (`bridge_flag = 2`),
  where earlier operations change the state later ones read, for example
  `[REGISTER, LOCK, LOCK]` and a lock funding a release in the same block, pinned across
  native connect, the node witness emitter and the bridge-block AIR in the fold; and
- negative tests that reject a node emitter supplying paths against the previous block's
  roots for `K >= 2`, and a native connect path that validates against the block's starting
  state or applies operations out of canonical order.

**Version tag.** The version tag MUST carry both `state_depth` and `ring_depth` (§7a). The S-path is
`STATE_DEPTH · W12_BYTES`, the ring path is `RING_DEPTH · W12_BYTES`, and the slot modulus and maturation offset
are `RING_SLOTS = 2^RING_DEPTH`. The ring depth differs by network (7 mainnet / 3 regtest): a regtest
ring-depth-3 bundle MUST NOT parse against a mainnet ring-depth-7 core. `STATE_DEPTH` is 30 on both networks,
but the tag MUST still carry it so a decoder bounds-checks its S-path reads against its own compiled
`STATE_DEPTH`; this also catches a build mismatch. A version or depth skew in either depth MUST be a clean
reject (`BundleDecode`, `rc<0`), never a mis-parse. If a tag cannot carry both depths, both networks' fixtures
MUST be pinned in the KAT instead.

**Sequential bridge execution within a block.** A block's `K` bridge operations
(`0 <= K <= MAX_BRIDGE_PROOFS = 32`) execute strictly in canonical block order: first the contiguous
suffix of bridge transactions (`rule:bridgeposition`: `BRIDGE_LOCK` and `BRIDGE_REGISTER` in
transaction order), then op-4 releases in batch and item order. Starting from
`(R_0, N_0) = (registryRoot_{H-1}, nullifierRoot_{H-1})`, operation `i` authenticates against the roots
`(R_i, N_i)` left by operation `i - 1` and produces `(R_{i+1}, N_{i+1})`, with
`(R_K, N_K) = (registryRoot_H, nullifierRoot_H)`. A registration or lock earlier in the block can
therefore fund a later lock or release in the same block, and two releases in one block with the same
nullifier conflict on `N_i`.

**Native connect and the fold execute the same transition.** Three divergences would split them:

1. **Native connect validates against the running state.** `BridgeState::ApplyBlock` MUST validate and
   apply each bridge operation in canonical block order against the running registry and nullifier
   state. Validating releases against the block's starting state while the bridge-block AIR executes
   sequentially would reject blocks the fold accepts, such as a lock funding a release in the same
   block or a registration followed by a lock.
2. **The node witness emitter emits intermediate-root paths.** For `K >= 2` the emitter MUST step a
   working registry and nullifier view operation by operation and authenticate witness `i` against
   `(R_i, N_i)`, never against `(R_0, N_0)`. Paths against the starting roots make a valid
   multi-operation block unprovable, which stalls aggregate production.
3. **Canonical order and suffix.** Native connect and the emitter MUST both enforce
   `rule:bridgeposition` and apply bridge transactions in transaction order before releases in batch
   and item order. Any other order changes `(R_i, N_i)`, `executionRoot` and `bridgeOpDigest`, and
   native and fold disagree.

### 7d. Witness-bundle wire contract

The byte layout, field encodings, depth tags and non-canonical limb
checks are defined in [the fold prover contract](../../prover/fold/docs/fold-prover-interface.md#53-wire-format) §5.3 and §5.3.1. This
section, together with the Rust codec `prover/fold/specie-fold/src/bundle.rs`, states the rules for
`bridge_flag` in full. The node's emitter and decoder MUST
implement this layout. The contents in §7a do not define an alternative encoding. In particular, the
node MUST validate both depth tags, reject noncanonical `Word12` limbs, bound counts before
allocation and reject trailing bytes. The node's `UnsupportedBridge` error ordinal is reserved for
ABI stability.

**Encoding and decoding of `bridge_flag`.**
- Emitters MUST emit:
  - `bridge_flag = 0` when `K = 0` (no bridge operations);
  - `bridge_flag = 1 ‖ op_tag ‖ witness` when `K = 1`;
  - `bridge_flag = 2 ‖ count(u8) ‖ count × (op_tag ‖ witness)` when `K` is 2 to
    `MAX_BRIDGE_PROOFS` (32), each witness authenticated against its entering roots `(R_i, N_i)`.
- Decoders MUST match `bundle.rs`:
  - `bridge_flag = 0` gives no items and `bridge_flag = 1` one item;
  - `bridge_flag = 2` gives `count` items for `count` from 2 to 32; `count` of 0, 1 or more than 32
    is `CountExceedsBound`. One operation is always `bridge_flag = 1`, so every bundle has exactly
    one encoding;
  - any other flag is `BadFlag`.

The node and fold codecs MUST each decode the `bytes_hex` in
`conformance/witness_bundle_v1.json` and re-encode the same bytes. A second
regtest-depth fixture SHOULD pin `ring_depth = 3` with `n_s = 0`,
`n_matured = 0` and a present ring slot. The node's size cap may differ from
the fold's derived integer cap, but it MUST reject a 40 MiB input before
allocation. The codec fixture does not replace the maturation, multi-operation
intermediate-root, and production emitter checks in §7c.

---

## 8. Restart recovery (node)

On restart the node MUST re-derive `cov(B)` from the aggregate store and resume producing from `cov(B)+1` against
the durable CoinState (§1a/I1). It MUST NOT re-fold history: a full node has already rebuilt the CoinState by
ordinary block execution, and the aggregates below `cov(B)` are already stored. The node stays in COLD until the
fold call is available and then resumes. It does not re-derive coverage by folding from genesis, except on a cold
start with an empty store.

### 8a. Reorg

On a reorg to branch `B'` (fork at height `f`, any depth within the anchored-finality bound), the node MUST set
the active branch to `B'` and re-derive `cov(B')` from the store (I1). It MUST NOT compute `min(cov, f)`: the
store is hash-keyed and may already hold verified aggregates for `B'`'s blocks (relayed while `B'` was a side
branch, or self-produced before an earlier bounce), so `cov(B')` MAY rise above `f`. Those aggregates MUST be
adopted (ADOPT, I8) and the node folds only the uncovered suffix. Restart and a newly joining prover follow the
same rule, with `cov` starting wherever the durable store and CoinState place it.

---

## 9. Conformance cross-map

Each invariant and node-side requirement MUST have a pinning test. The harness is the `aggproof_produce` suite's
mock producer, a stateless mock-FOLD (records calls, scriptable rc, holds no state). Markers are defined under
Conformance; unmarked rows are unclassified.

| requirement | pinning test |
|---|---|
| I1 (re-derive, not `min`) | ✓ reorg sim: side-branch has relayed aggs → after flip, `cov(B')` rises via ADOPT, zero re-folds (mock-FOLD call count). Pinned by `producer_driver_tests::reorg_readopts_relayed_coverage_without_refolding` |
| I2 (sequential, single in-flight) | scripted tip run → FOLD in strict height order, never concurrent |
| I3 (no daemon RESET / no daemon-held chain state) | reorg sim → node emits only FOLD (no reset op exists); the daemon's identity-aggregate memo, a pure function of the bundle, is permitted |
| I4 (transient vs decode vs fault) | *transient*: mock-FOLD rc=−1 (`ProveFailed`) then 0 → same H re-issues the identical bundle (FOLD→FOLD, no re-ASSEMBLE, no re-pin) and succeeds. *decode*: mock-FOLD rc=−1 (`BundleDecode`) → RECONCILE re-encodes to different bytes then folds; a hard-skew mock (re-encode unchanged) → STALLED — never HALTED, never an identical re-issue. *fault*: rc=+1 → HALTED, no advance |
| I5 (durable-write-before-advance) | inject aggregate-store Write failure → cov unchanged, retried; block not failed |
| I6 (never condemn) | ✓ rc>0 at H → block H stays `!BLOCK_FAILED_*`; a later ADOPT connects it. Pinned (both halves) by `producer_driver_tests::permanent_halts_without_advancing` (driver — HALTED, no commit, cov unchanged) + `node_producer_env_tests::producer_halt_withholds_but_never_condemns_then_adopt_recovers` (node — the halt leaves the mined chain untouched: tip + active-block-at-H invariant, a condemn would truncate below H; a seeded relayed ADOPT then re-derives cov past the halted height, never re-folding it) |
| I7 (in-flight FOLD commits) | ✓ reorg while FOLD(H) in flight → `agg(H)` stored by hash; flip-back ADOPTs it. Pinned by `producer_driver_tests::inflight_fold_commits_despite_reorg` (reorg fires inside `FOLD(1)`; agg committed not discarded; flip-back re-drive re-folds nothing) |
| I8 (adopt, don't re-fold) | pre-seed store with `agg(H)` → ADOPT, mock-FOLD not called for H |
| §7b (cs_main hold = O(1) pin) | ⚠ a performance property (`cs_main` held only across the pin; the reads run without it) that a unit assertion cannot express. The lock scope is structural in `NodeProducerEnv::Assemble`; a timing test showing assemble latency independent of block size would pin it |
| §7b (stale bundle caught node-side) | advance tip mid-ASSEMBLE → `bundle_stale`, re-assemble; no FOLD on a stale set |
| §7a/§7b (`R_{H-1}` not tip) | fold a block `H` that lags the tip: paths from the as-of-`R_{H-1}` view fold to `R_{H-1}` and prove; the same leaves proved against the live tip root do not fold to `R_{H-1}` (negative control — pins the tip/`R_{H-1}` confusion, not just a positive fold) |
| §7d (v1 wire codec) | both node and fold decode `conformance/witness_bundle_v1.json` `bytes_hex`; both re-encode to the same hex. A node-only or fold-only round-trip does not satisfy this row |
| §7c (bundle KAT — node emitter) | node emitter output == pinned `conformance/witness_bundle_*.json`, byte-for-byte |
| §7a (maturation preimage) | KAT spans ≥ RING_SLOTS+1 blocks; node emits block `h`'s maturing slot from block `h−RING_SLOTS`; the matured coinbase is provable within the fixture |
| §7c (sequential bridge execution) | (a) A block where a `LOCK` funds a `RELEASE` in the same block (zero prior reserve), and a `[REGISTER, LOCK, LOCK]` block, are valid and provable when the emitter supplies intermediate-root `(R_i, N_i)` paths (`bridge_flag = 2`). (b) For that valid block, a bundle with paths against `(R_0, N_0)` fails to prove but native acceptance stands and the block is never condemned; regenerating the bundle against `(R_i, N_i)` lets the same block prove and fold. (c) A body that breaks `rule:bridgeposition` order (a `v1` transaction after a `v2`/`v3` bridge transaction) is invalid: rejected at connect and unprovable. |
| §7a (two-stream order) | a bridge block's bundle carries the S stream in class-padded AIR segment order and the reg/null stream in `block_tx24` AIR order; putting op-3/op-5 in the S stream, or ordering the S stream any other way, recomputes a different `R_H` and fails to prove (negative control) |
| §7c (version/depth skew — both depths) | a ring-depth-3 bundle fed to a ring-depth-7 core → clean `BundleDecode` (rc<0); a bundle whose `state_depth` tag ≠ the core's compiled `STATE_DEPTH` → clean `BundleDecode`; neither mis-parses |
| §7a (bundle size) | node emitter output ≤ `MAX_BUNDLE_SIZE`; an over-cap bundle is rejected before allocation |
| §3 (rc-sign) | `BundleDecode` → rc<0 (surface for re-encode, no halt, no identical re-issue); root/π disagreement → rc>0 (HALT) |

(The daemon-side checks are in `prover/fold/docs/fold-prover-interface.md` §6 and §7.)

---

## 10. Design rules (node)

1. **One authority per verdict.** The CoinState is the sole authority for chain state (and thus for witnesses);
   the aggregate store is the sole authority for coverage. The node MUST NOT duplicate either in the daemon or
   assume the daemon holds them.
2. **Coverage is availability, never a verdict.** Follows CSM §3. A block is withheld for missing coverage, never
   condemned; coverage may go available→unavailable→available and the node MUST treat it as live state.
3. **The witness bundle is the only interface.** Every cross-boundary behavior the node depends on — the fold
   call and the bundle format (pinned by its KAT), including the sequential intermediate-root registry
   and nullifier semantics (§7c), is stated here or in the prover spec. A conforming node MUST NOT rely
   on any other node↔daemon contract.
