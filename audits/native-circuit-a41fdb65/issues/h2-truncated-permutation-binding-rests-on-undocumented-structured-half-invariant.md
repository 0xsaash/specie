# Word-hash binding rests on an undocumented "structured half" invariant, because h2 is an invertible truncated permutation

**Severity**: Info
**Impact**: No exploit today. Every consensus Word hash is `h2(x, y) = Perm24(x || y)[0:12]` with no feed-forward, so anyone can compute a preimage of any digest, or a collision, when both 12-limb inputs are unconstrained. Today every use site that the circuit opens rather than computes forward constrains one half: a domain tag, zero padding, a fixed seed, or a value that is itself a structured hash output. The design depends on this, but no document states it. A future use site that opens `h2` with both halves free, or a new fold or sentinel check whose input is unconstrained, would let a prover attest a record the node never computed. That is a circuit-accepted block the node rejects.
**Validation Status**: Plausible
**Location**: `node/consensus/poseidon2_w24.hpp:123-132` (`hash_two_n12`); `prover/validity/src/poseidon2_w24.rs:149-154` (`hash_two_n12`); spec `docs/spec/specie-data-structures-spec.tex:175-176` (Def. hash); all Word-hash use sites (state, ring, registry and nullifier trees, exec and bridge-op folds, commitments, tx digest, chain_id fold, vk_commit fold, bridge root, history MMR)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#hash-injectivity-and-domain-separation` (with children leaf-type separation, bare-compression site separation, fold length binding)
**Violates security property:** `security-properties.md#hash-injectivity-and-domain-separation/bare-compression-site-separation`. This is a verification gap and fragility, not a live violation. The sub-property holds today only because of the invariant described below.
**In scope of audit?** Yes

## Description

The spec defines the two-to-one compression as `h2(x,y) := H(x||y)[0:12]`, "with no feed-forward" (`specie-data-structures-spec.tex:175-176`). Both implementations match:

`node/consensus/poseidon2_w24.hpp:123-132`
```cpp
static inline void hash_two_n12(const uint32_t* a, const uint32_t* b, uint32_t* out) {
  uint32_t s[24];
  for (int i = 0; i < 12; i++) {
    s[i] = a[i];
    s[12 + i] = b[i];
  }
  permute24(s);
  for (int i = 0; i < 12; i++)
    out[i] = s[i];
}
```

`prover/validity/src/poseidon2_w24.rs:149-154`
```rust
pub fn hash_two_n12(c: &Consts24, a: &Word12, b: &Word12) -> Word12 {
    let mut input = [F::zero(); W2];
    input[..N2].copy_from_slice(a);
    input[N2..].copy_from_slice(b);
    perm_block(c, &input).1
}
```

The two inputs fill the whole width-24 state, and the output is the first 12 lanes of the permuted state. `Perm24` is efficiently invertible. The S-box `x^3` is a bijection on KoalaBear, because `gcd(3, p-1) = 1` for `p = 2^31 - 2^24 + 1`, and the linear layers are invertible. It follows that:

- **Preimage:** for any target `t` and any `w`, `(x, y) = Perm24^{-1}(t || w)` satisfies `h2(x, y) = t`.
- **Collision:** `Perm24^{-1}(z || w1)` and `Perm24^{-1}(z || w2)` give two distinct input pairs with the same `h2` output.

So `h2` is collision-resistant and preimage-resistant only on inputs where at least one half is constrained. An attacker cannot pick both 12-limb halves freely; they must solve a constrained-input/constrained-output (CICO) problem, which is the standard Poseidon assumption. This is the usual caveat for a truncated-permutation ("pseudo-compression") mode.

None of the following state this requirement: the spec (only "Each use site specifies its exact preimage"), `docs/reject-reasons.md` (which cites "would require a Poseidon2 preimage" for `CommitmentIsEmpty`), or the formal development. `docs/papers/specie-block-validity.tex` treats its collision exclusions (`NoCollisionEvents`, `no_lock_fold_collision`, `NoLeafFieldCollision` …) as cryptographic hypotheses.

## Attack Scenario and Steps

No current site is exploitable. I checked each site where the circuit accepts an opening, or compares a fold output with a sentinel, rather than recomputing forward from authenticated data:

1. **State-tree and ring leaf openings (block AIR).** The opened leaf is the output `o` of the segment's first-row permutation. Its input has lanes 2..11 forced to zero (`block_tx24.rs:3482-3484`, `sc0*(1-sreg)*INO[kk] = 0`). Hitting a chosen leaf (for example the ring leaf `h2(m0, 0)` with a fake second matured coin) is therefore a CICO instance. Merkle paths have fixed depth, so a node cannot be presented as a leaf.
2. **Registry and nullifier low-leaf openings (bridge AIR).** The leaf is `h2(h2(cid, M), h2(nv, [ni, 0^11]))` or `h2(v, h2(nv, [ni, 0^11]))`. The inner right half has 11 zero lanes, and `M` is tagged `DOM_REGISTRY`.
3. **Exec root and bridge-op digest folds.** These have no length binding. Both start from `ZERO12`, and their leaves are `h2([op, txi, idx_lo, idx_hi, …0], right)`, which is structured. A different-length collision, or a fold value equal to the `bd = 0` sentinel that gates the bridge-aggregate weld (`gadgets.rs:175-204`), would need `h2(d, leaf) = ZERO12` with a structured `leaf`. That is CICO.
4. **chain_id fold, vk_commit fold and batch statement digest.** These are seeded with `[CHID, 0..]`, `[VKCM, cap_len, 0..]` and `[BBAT, count, domain, 0..]`. Their final chunks are zero-padded.
5. **History MMR.** The leaf is tagged `HLEF` inside the permutation, nodes and bag steps are `h2(h2(l,r), [TAG, 0^11])`, and the root is seeded with the count.

To make this concrete, a site that would break the invariant looks like this: the circuit opens a Word `L` as `h2(a, b)` with both `a` and `b` witness-free, then uses `a` or `b` as a value (an amount, a key, a commitment). The prover sets `(a, b) = Perm24^{-1}(L || w)` and gets valid-looking random openings. The node never computes these.

**Attack Requirements and Assumptions:**
- Requires a code change that adds such a site. No current site qualifies.
- Inverting Poseidon2 is cheap. It is not a cryptographic break, so the "cannot break Poseidon2" exclusion does not cover this mode-of-use weakness.

## Impact on Users

None today. The risk is to maintainability: the audit's sub-property ("every bare two-to-one compression site is restricted or tagged so a value valid at one site is not accepted at another") holds only through per-site structure that nothing documents or checks. The formal collision-exclusion premises could also be read as covering structurally constructible collisions, which this failure mode warns about: `failure-modes.md`, "Collision-exclusion hypotheses ... cover structural non-injectivity".

## Technical Details / Code Analysis

Sites that compute forward from authenticated data on both sides are safe regardless: the tx digest, commitments, mint commitment, bridge root, coinbase salt and the new ring leaf. Neither side ever needs to invert them. The invariant matters only where the circuit takes witness values as a preimage of a committed Word. Those sites are listed in steps 1–5 above. Each one constrains one half by a tag (`DOM_*` limb 0), zero padding (`[x0, x1, 0^10]`, `[ni, 0^11]`), a fixed seed, or the output of another structured hash.

## Reproduction

None. A static check would be a short script that composes `Perm24^{-1}` from the frozen constants in `poseidon2_w24.rs` and confirms `h2(Perm24^{-1}(t||w)) == t` for random `t, w`. That shows the preimage property is real. No toolchain was available in this container.

## Recommendations

- State in the spec (Def. hash or §domain separation) that `h2` is not collision- or preimage-resistant on unconstrained input pairs. Require every use site where a prover supplies an opening to fix at least one half: a tag, zero padding or a structured hash output. List the sites that rely on this.
- Make the Lean collision-exclusion hypotheses range only over such structured preimages, or document that they assume CICO hardness.
- Optionally, switch to a feed-forward (Jive-style) compression at the next VK rebake. This removes the dependence, at the cost of changing every consensus digest.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
