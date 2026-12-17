# Fold prover interface

The fold prover extends the aggregate proof by one block. It holds no chain state: the node sends
the previous aggregate, the block and a witness bundle with every chain-specific value the proof
needs. This page specifies that call, the bundle's wire format, what the prover checks, and its
failure codes. The node side is in `node/specs/FOLD-PRODUCER-STATE-MACHINE.md` (return codes §3,
witness bundle §7, root authentication §7c).

## 1. The call

```
fold(VK; prev_agg, block_wire, witness_bundle) -> agg(H) or a failure reason
```

- `VK`: the baked fold circuit and its constants. It does not depend on the chain and is the only
  state the prover keeps (§7).
- `prev_agg`: the aggregate at height H−1, at most `MAX_AGG_SIZE` (512 KiB). It is the same object
  nodes relay and store. It is absent for the first block.
- `block_wire`: the block, header and body.
- `witness_bundle`: authentication paths and preimages for the state the block touches (§5).

The daemon serves this as `OP_PROVE_BUNDLE`, which calls `specie_fold_prove_bundle`. The return code
is signed: `0` means the aggregate is valid and the node commits it, `rc < 0` means retry, `rc > 0`
means stop producing (§6.1). Because the call holds no state, a failure leaves nothing to undo, and
a retry can send the same inputs again.

The node checks the daemon's protocol version with `OP_PROTO_VERSION` when it attaches and refuses
any version it does not expect. The current version is `FOLD_PROTOCOL_VERSION = 3`. Ordinals 2 and 7
belonged to the retired reset opcodes and stay reserved.

## 2. Core and adapter

There is one prover with two sources of witnesses:

- **The core**, `FoldCore` in `prover/fold/specie-fold/src/fold_core.rs`, implements the call in §1
  and is the only code that touches the circuit. It holds only VK-side data.
- **The adapter**, `FoldProver` in `prover/fold/specie-fold/src/prove.rs`, holds the state trees,
  builds a bundle from each block and passes it to the core. Tests, benchmarks and single-machine
  development use it. Production does not.

The adapter cannot produce a different result from the node path, because it runs the same core
against the same VK, and a bundle it builds wrongly fails to prove. `ci/check_stateless_seam.sh`
fails if `fold_core.rs` reads `self.tree`, `self.ring`, `self.reg`, `self.null` or
`self.matured_buf`.

Proof bytes are not reproducible. The FRI proof-of-work search runs in parallel and returns whichever
valid nonce a thread finds first. Every such nonce verifies, so two runs on identical inputs give
different bytes with the same public inputs. Consensus depends on the public inputs and on
verification under the shared VK, so tests that compare two paths compare `public_inputs` and
verification, never bytes.

## 3. Where state lives

The core holds only data derived from the bake:

| Field | Contents |
|---|---|
| `cyc` | the fold circuit, whose verifier data is the consensus VK |
| `tgts` | per-step target handles |
| `class_sample_proofs` | filler proofs for the block-size classes not used by a block |
| `work_proofs` | proof-of-work target wraps, cached by `nBits` |
| `lock_sample`, `rel_sample`, `reg_sample` | sample proofs for the three bridge operation wraps |
| `reg_genesis`, `null_genesis` | genesis registry and nullifier roots |
| `burn_common` | the fixed burn-envelope circuit data |

Chain state arrives in the bundle:

| State | Bundle contents |
|---|---|
| state tree | an authentication path for every segment |
| coinbase ring | the slot `h % RING_SLOTS`: its old leaf and siblings |
| maturing coinbases | the preimages `(amount, owner, salt)` maturing at this height |
| registry and nullifier trees | the touched entries and paths, on bridge blocks only |

The height comes from the block. The new state root and ring root are the header's claims and are
not in the bundle (§6).

## 4. Bridge aggregate

The fold verifies a bridge aggregate on every block. A block may contain at most one bridge
operation (`MAX_BRIDGE_PROOFS = 1`). The producer refuses a block with more, and the circuit cannot
prove one, because the aggregate's operation digest must equal the block's and a single-operation
aggregate cannot match a digest of two operations.

- **Block with a bridge operation:** the core builds the aggregate from the bridge witness in the
  bundle (§5.3.1).
- **Block without one:** the core uses an identity aggregate that leaves the registry and nullifier
  roots unchanged. It depends on those roots, so the core caches it by the pair
  (`identity_agg_for`).

Before proving, the core checks that the header's `bridgeRoot` equals the root derived from the
aggregate's output registry and nullifier roots and the block's operation digest. A mismatch, for
example a header carrying bridge state from an abandoned fork, fails as `HeaderCanonUnmet` rather
than inside the circuit.

## 5. The witness bundle

The bundle is the one byte format shared by the node, which writes it, and the fold prover, which
reads it.

**Order.** The state-tree entries match the block's proof segments one to one, in the order the
block is applied: `CoinbaseInsert`, then `MaturedCoinbaseInsert`, then the transaction segments
(input deletes, output inserts, bridge segments), then class padding. Every segment carries a path,
including coinbase, bridge and padding segments, not only those that touch a coin.

**Which root the paths prove against.** The block circuit runs two folds over these segments: one
proves each spent leaf is in the parent root R(H−1), the other computes the new root R′ from the
parent root. The second needs the tree as it changes during the block, so its siblings differ from
the parent's wherever two operations share a path prefix. Only the parent-root siblings are sent;
the prover rebuilds the changing ones by replaying the block's operations on a scratch tree.

**Registry and nullifier roots.** Registry and nullifier paths prove against the roots of the
previous block, `registryRoot` and `nullifierRoot` at H−1, never against a root partway through the
block. A later bridge operation in a block therefore does not see an earlier one's update: a lock
cannot fund a release in the same block. With one bridge operation per block this follows
automatically; the format fixes it as the rule.

**Maturing coinbases.** For block `h` the bundle carries the coinbase preimages from ring slot
`h % RING_SLOTS`, and the fold checks them against that slot's old leaf.

**Depths.** State-tree paths have `STATE_DEPTH = 30` siblings on every network. Ring paths have
`ring_depth` siblings: 7 on mainnet, 3 on regtest. The envelope records both, so a bundle built for
the wrong depth is rejected cleanly instead of misread.

### 5.1 Size bound

A bundle larger than `MAX_BUNDLE_SIZE` is rejected before parsing, and each count is checked before
anything is allocated. The bound is derived from the constants:

```
PATH_BYTES      = STATE_DEPTH · W12_BYTES      = 30 · 48     = 1440
LEAF_PREIMAGE   = 2 · W12_BYTES + 8            = 104
MAX_SEGS        = 8 · TOP_SIG_CLASS − 1        = 8 · 1024 − 1 = 8191
RING_PATH_BYTES = RING_DEPTH_MAX · W12_BYTES   = 7 · 48      = 336

MAX_BUNDLE_SIZE = fixed fields
                + 2 · MAX_SEGS · (PATH_BYTES + LEAF_PREIMAGE)          state tree
                + RING_PATH_BYTES + W12_BYTES + MAX_MATURED · LEAF_PREIMAGE   ring slot and maturing coinbases
                + STREAM2_MAX_BYTES                                    one bridge operation (6102)
                + margin
```

`MAX_MATURED` is 256. The state-tree term allows two paths per segment: an insert needs one path,
because the state tree is keyed by index and the path to an empty slot shows both that it is empty
and where it is; a delete needs at most one more for relinking. The registry and nullifier trees
are only in the bridge term. In the largest block class the state term is about 25 MB, and about
12.6 MB with one path per segment.

### 5.2 Bundles are not relayed

A bundle is several times the size of its block: a transaction input of about 100 bytes becomes a
1.4 KB path. That is fine between a node and its own prover, but bundles never go over the peer
network. Peers relay only blocks and aggregates, and each producer builds its own bundles from its
own state.

### 5.3 Wire format

Integers are little-endian. `Word12` is twelve `u32` values (48 bytes); a decoder rejects a value
`≥ p` (`p = 0x7F000001`) as `BundleDecode` rather than reducing it. No list has a length prefix
unless shown, and there is no height field.

Envelope, 7 bytes:

```
MAGIC(4)       = 0x53 0x57 0x42 0x4E    ASCII "SWBN", as bytes, not a u32
VERSION(1)     = 1
state_depth(1)                          must equal STATE_DEPTH (30)
ring_depth(1)                           must equal the network's ring depth (7 mainnet, 3 regtest)
```

Body, immediately after:

```
n_s(u32)       ‖ n_s × S_entry
ring_slot
n_matured(u32) ‖ n_matured × CoinbasePreimage
bridge_flag(u8)
[op_tag(u8) ‖ bridge witness]           when bridge_flag = 1
[count(u8) ‖ count × (op_tag(u8) ‖ bridge witness)]   when bridge_flag = 2
```

```
S_entry          = index(u64) ‖ leaf(Word12) ‖ siblings[state_depth] × Word12
ring_slot        = index(u32) ‖ leaf_old(Word12) ‖ siblings[ring_depth] × Word12
CoinbasePreimage = amount(u64) ‖ owner(Word12) ‖ salt(Word12)
```

- `n_s ≤ MAX_SEGS`, checked before any allocation. `S_entry.leaf` is the leaf in R(H−1): the empty
  slot for an insert, the spent commitment for a delete. Its siblings are the parent-root siblings
  (§5).
- `ring_slot` is present in every bundle, including one with `n_s = 0`. Its `index` must equal
  `h % RING_SLOTS`.
- `n_matured ≤ 256`; it is 0 below height `RING_SLOTS`.
- `bridge_flag` is 0, 1 or 2. With 0 the body ends there; with 1 an `op_tag` and a bridge witness
  follow (§5.3.1); with 2 a `count` from 2 to `MAX_BRIDGE_PROOFS` (32) and that many tagged
  witnesses follow, in block order. One operation is always flag 1, so a bundle has one encoding.
  The version stays 1 in every case. The node side is specified in
  `node/specs/FOLD-PRODUCER-STATE-MACHINE.md` §7d.

Decoding fails, always with `rc < 0`, on: a length over `MAX_BUNDLE_SIZE` (`TooLarge`), a wrong
magic, version or depth (`StateDepthMismatch`, `RingDepthMismatch`), a flag other than 0, 1 or 2
(`BadFlag`), a flag-2 count outside 2 to 32 (`CountExceedsBound`), a tag other than 0, 1 or 2
(`BadBridgeTag`), a non-canonical `Word12`, or bytes left after the end (`TrailingBytes`).

`conformance/witness_bundle_v1.json` holds bytes that both the Rust and the C++ codec decode and
re-encode exactly. Its no-bridge case is built from: `state_depth = 30`, `ring_depth = 7`; one
`S_entry` with `index = 7` and the first limb of `leaf` set to 1; `ring_slot.index = 5` with the
first limb of `leaf_old` set to 9; one preimage with `amount = 50`, `owner` first limb 1, `salt`
first limb 2; `bridge_flag = 0`; all other limbs zero. The `bridge_v3` cases in the same file cover
the three bridge operations.

### 5.3.1 Bridge witness

`op_tag` is 0 for a lock, 1 for a registration and 2 for a release. Each witness has a fixed size,
and every sibling array has 30 `Word12` values (1,440 bytes).

| Record | Fields in wire order | Bytes |
|---|---|---:|
| `RegEntry` | `chain_id(Word12)`, `anchor_state(Word12)`, `mono(u32)`, `balance(u64)`, `next_index(u64)`, `next_value(Word12)` | 164 |
| `RegPath` | `index(u64)`, `RegEntry`, `siblings[30]` | 1,612 |
| `NullPath` | `low_index(u64)`, `low_key(Word12)`, `low_next_value(Word12)`, `low_next_index(u64)`, `siblings[30]` | 1,552 |
| `SlotOpening` | `leaf(Word12)`, `siblings[30]` | 1,488 |
| `RegSplice` | `low(RegPath)`, `new_index(u64)`, `new_siblings[30]`, `prev(SlotOpening)` | 4,548 |
| `NullSplice` | `low(NullPath)`, `new_index(u64)`, `new_siblings[30]`, `prev(SlotOpening)` | 4,488 |

A lock carries a `RegPath`, a registration a `RegSplice`, and a release a `RegPath` followed by a
`NullSplice`. The largest bridge section is a release: 1 + 1 + 1,612 + 4,488 = 6,102 bytes
(`STREAM2_MAX_BYTES`).

The `low` path proves the predecessor entry against the entering registry or nullifier root, R0.
In a splice, `new_siblings` proves the empty `new_index` slot against R1, the root after the
predecessor's next pointer changes, and `prev` opens slot `new_index − 1` against the same R1. The
new registry entry and nullifier key are derived from the block, not sent.

The codecs are `prover/fold/specie-fold/src/bundle.rs` and
`node/src/consensus/fold/witness_bundle.cpp`.

## 6. Trust boundary

A wrong bundle cannot prove a false block; at worst the block fails to prove. The bundle supplies
witnesses, and the circuit ties them to consensus values:

- The block circuit computes the parent state root from the supplied paths as a public input, and
  the fold requires it to equal the root committed in `prev_agg`.
- The aggregate's entering registry and nullifier roots are tied to the running roots inside the
  circuit and so, through `prev_agg`, to the chain.
- The new state root and ring root are the header's claims. The circuit computes them from the
  parent roots and the block's operations in order, and requires them to match. The bundle does not
  contain them, and the core does not apply the block natively.

These ties must not be removed. Before proving, the core also runs native checks so that a bad
input fails with a reason instead of an error inside the prover:

| Check | Compares | Failure |
|---|---|---|
| parent state root | the root rebuilt from a bundle path against the root in `prev_agg` | `SRootMismatch` |
| registry and nullifier | on a block without a bridge operation, the identity aggregate's roots against those in `prev_agg` | `StaleRegNull` |
| ring | the new ring root computed from the slot against the header | `StateRootUnreachable` |
| release (`screen::accept_release_stateless`) | release proof, its public inputs, registered parameters, balance, anchor, nullifier | `StateRootUnreachable` |
| header | proof-of-work, previous block and ring links, `bridgeRoot` | `HeaderCanonUnmet` |
| block trace | the witness trace against the block constraints | `BlockTraceUnsatisfiable` |

The release check reads balances, anchors and nullifiers from the bundle. That is safe because the
circuit separately ties those values to `prev_agg`.

### 6.1 Failure codes

The reasons are `FoldFailReason` in `prover/fold/specie-fold/src/fold_rc.rs`. The sign tells the
node what to do: a negative code is its own error to fix, a positive one is a disagreement that
sending the same inputs again cannot fix.

| rc | Reason | Meaning | Node action |
|---:|---|---|---|
| −10 | `BundleDecode` | the bundle is malformed, oversized or built for the wrong depth | rebuild the bundle and send new bytes; never resend the same bytes |
| −11 | `ProveFailedTransient` | reserved for a transient resource failure; not currently produced | resend |
| 6 | | the output buffer is too small | |
| 10 | `SRootMismatch` | the parent state root differs from `prev_agg` | stop; compare with peers |
| 11 | `StaleRegNull` | registry or nullifier roots differ from the committed ones | stop |
| 12 | `ReleasePiGate` | reserved; a failed release check is reported as 13 | stop |
| 13 | `StateRootUnreachable` | the header's claimed roots cannot be reached, or the release check failed | stop |
| 14 | `BindingFailed` | the proof's cyclic verifier-data binding failed | stop |
| 15 | `ProveFailedDeterministic` | the prover failed in a way a resend cannot fix | stop |
| 16 | `HeaderCanonUnmet` | a header link the circuit would require is broken | stop |
| 17 | `BlockTraceUnsatisfiable` | the block's trace violates its constraints | stop |
| 18 | `BlockWrapOodMismatch` | the block proof fails its out-of-domain check | stop |

A decode error must never take a positive code: the node treats any positive code after its own
pre-send checks as a consensus fault, so a fixable encoding mistake would stop production. A root
disagreement must never take a negative code, or the node would retry a real fork forever.

The older `OP_PROVE` entry, used with the adapter, keeps its own positive-only codes
(`live_opcode_rc`).

### 6.2 Consumers of fold proofs must pin the fold VK

The fold is a cyclic proof: it verifies its previous step against verifier data carried in its own
public inputs, which is a witness, not a constant. That is sound because every consumer checks this
data natively against the pinned fold VK before trusting the proof
(`check_cyclic_proof_verifier_data`, in `specie_verify_aggregate` and in the core). A circuit that
verified a fold proof without that native check would accept any cyclic circuit of the same shape.
Such a circuit must connect the proof's verifier-data inputs to the fold VK as constants.

## 7. Bake cache

The baked circuit is the only thing the prover loses on restart, and a production bake takes over
40 minutes, so it is cached on disk (`prover/fold/specie-fold/src/fold_cache.rs`). There are two
parts, checked differently:

- **The prover key** (about 40 GB) is what the prover needs to produce proofs. It is loaded from the
  cache file and carries no digest of its own. Every proof is checked against the verifier data
  before it leaves the daemon and is verified again by the node, so a corrupt or substituted prover
  key produces proofs that fail, never a false accept.
- **The verifier key** is small. On load its SHA-256 must equal `fold_vk_sha256` in the
  conformance pin (`conformance/mainnet/fold_vk.json`, checked by `ci/check_vk_fresh.sh`). A hash
  stored in the cache would only catch corruption, since a malicious cache could ship a matching
  hash; the conformance pin is maintained separately. On a mismatch the prover refuses to prove.

The cache key is a content hash of the circuit definition and the bake parameters, such as
`ring_depth` and the FRI mode. A key miss means a new bake.

Only production loads are checked against the pin; a development-mode cache has none. Give a
production daemon its own `SPECIE_FOLD_CACHE_DIR`. Loading currently reads the whole file before
building the circuit data, so a host needs about twice the artifact size in memory at startup.


## 8. Designated verifier profile

The baked circuit implements one pinned parameter set (rung 1). Every quantity below is part of
the verification key; changing any of them changes the VK and requires a rebake plus a pin update.

| Quantity | Value |
|---|---|
| Base field | KoalaBear, `p = 2,130,706,433`, two-adicity 24 |
| Challenge extension degree (inner and outer) | 8 |
| Commitment/transcript hash | Width-16 Poseidon2, 8 elements |
| Inner block STARK FRI | Rate 1/16 (log blowup 4), arity 2, 62 queries, 16 grinding bits |
| Recursion FRI (all wrappers and the aggregate) | Rate 1/16, arity 4, 59 query rounds, 22 grinding bits, cap height 4 |
| Permutation-argument repetitions | 23 base-field pairs |
| Inner block circuit | 2^18 rows |
| Block wrapper circuits | at most 2^19 rows (enforced at build) |
| Aggregate fold circuit | 2^17 rows, 587 public inputs |
| Release batch wrapper | 2^15 rows, 49 statement and 57 wrapper public inputs |
| Capacity classes (signatures per block) | 128, 256, 512 |

The soundness figures that follow from this profile (137.74-bit binding permutation term at the
2^19-row wrapper, 139.65–139.97-bit FRI terms on every layer) are computed by
`docs/security/soundness-calc.py` and stated in `docs/papers/specie-soundness-analysis.tex` and
`docs/papers/specie-security.tex`.
