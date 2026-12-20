# The fold circuit's nBits decode does not enforce 0 < T_dec <= MAX_TARGET, so the aggregate attests PoW only against whatever target the header declares

**Severity**: Info
**Impact**: An aggregate that verifies under the pinned fold VK can cover headers whose decoded target is above the network's MAX_TARGET, which are invalid under Def. nbits. A proof-only consumer therefore cannot read "each covered header satisfies PoW" from the aggregate; only the native node's header validation rejects such headers.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/gadgets.rs` `c_nbits_to_target` (521-575); `prover/fold/specie-fold/src/canonicity.rs` `build_cyclic_ivc_canonicity_classed` (928-960, nBits decode → work-AIR target → `hash <= target`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-of-work-and-cumulative-work-soundness
**Violates security property:** `security-properties.md#aggregate-statement-binding/proof-of-work-and-cumulative-work-soundness/per-block-pow-check-in-circuit`
**In scope of audit?** Yes

## Description

Def. nbits (spec.tex l.1247-1267) says: "Reject if the sign bit 0x00800000 is set or e>32 ... A header MUST have ... a decoded target T_dec satisfying 0 < T_dec <= MAX_TARGET." Def. pow (l.1300) requires `hashPow <= CompactDecode(nBits)` "with a valid target under Def. nbits". Def. chainagg (l.2161) says "Per block the aggregate decodes that header's nBits, checks hashPow <= target and advances cumulative work".

The in-circuit decode `c_nbits_to_target` enforces:
- the sign bit is zero (`b.assert_zero(hi[7].target)`, line 531);
- the exponent is in 1..=32 (one-hot indicator over `NBITS_EXP_MIN..=NBITS_EXP_MAX`, sum connected to one).

It places the 23-bit mantissa correctly (LE byte index `e+m-3`, dropping bytes below zero for e <= 2). It does **not** bound the decoded target by MAX_TARGET, and no other gate in the classed fold does either. The work AIR (`work24.rs`) makes a zero target unprovable (`work*(T+1)+r = 2^256` has no 256-bit solution at T = 0), so the `0 < T_dec` half holds by accident. The `T_dec <= MAX_TARGET` half is not enforced anywhere in the circuit. The fold builder has no MAX_TARGET input: neither `ClassSet` nor `genesis_network_table()` carries one, though the spec's network pin requires one ("A network definition MUST fix ... the exact MAX_TARGET and its compact encoding", l.2394).

The native node does enforce MAX_TARGET (`chainstate/pow.cpp` `CheckProofOfWork`, `bnTarget > powLimit → false`). The external verifier binds `id_latest` to the node's own header, and hashPrev chaining extends that to its ancestors, so the node never accepts such a chain. The gap only affects what the aggregate attests as an object on its own.

## Attack Scenario and Steps

1. Under the testnet/mainnet fold VK (ring depth 7, MAX_TARGET = 2^232), the attacker builds a header chain from the pinned testnet genesis with every `nBits = 0x207fffff` (T ≈ 2^255). That needs about two hashes per block instead of 2^24.
2. They prove each block, the work wrap computes `work = floor(2^256/(T+1)) = 2` per block, and they fold. Every fold constraint is satisfied.
3. A consumer that verifies under the VK, checks `id_genesis`, network and the anchor, and reads height and cumulative work accepts an aggregate of up to 2^24 - 1 blocks whose headers are all invalid under Def. nbits.

**Attack Requirements and Assumptions:**
- Needs a proof-only consumer that treats the aggregate as attesting header PoW validity. In-tree verifiers bind the tip to the node's natively validated header chain and are unaffected.
- The impact overlaps with the documented non-binding of ASERT (spec Remark "Proof coverage", l.1863-1870: "aggregate verification does not establish ASERT"). Even with a MAX_TARGET bound, a prover could use MAX_TARGET on every block (about 2^24 hashes each). The aggregate's cumulative work stays honest: it equals the work actually declared and met, so it cannot be inflated by this gap. Hence Info.

## Impact on Users

No in-tree verifier is affected. The aggregate's self-standing claim is weaker than Def. chainagg/Def. pow read together suggest: it proves `hashPow <= decode(nBits)` for an exponent-banded decode, not a valid PoW header. A light or bridge consumer that uses height or "N valid PoW headers" from a verified aggregate, without fetching and validating headers, can be shown a cheaply forged chain of any length. The spec's settlement-receipt rule ("Aggregate cumulative work alone does not authorize a mint") mitigates this for bridges.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/gadgets.rs` 521-575 (abridged):
```rust
pub fn c_nbits_to_target(b, nbits_lo, nbits_hi) -> Vec<Target> {
    let lo = b.split_le(nbits_lo, 16);
    let hi = b.split_le(nbits_hi, 16);
    b.assert_zero(hi[7].target);                       // sign bit
    ...
    for e in NBITS_EXP_MIN..=NBITS_EXP_MAX { ... is_exp.push((e, ind)); }   // 1..=32
    let sum = b.add_many(is_exp.iter().map(|(_, i)| *i));
    b.connect(sum, one);
    // place mantissa bytes at big-endian index 34 - e - m; skip j > 31
    ...
    pi   // 256 target bits, MSB first -- no comparison with any MAX_TARGET
}
```
`prover/fold/specie-fold/src/canonicity.rs` 928-960: `tgt_pi` is connected bit for bit to `work.statement()[PI_TARGET + s]`. An MSB-first comparator over the in-circuit Blake3 output then asserts `hash <= target`. No other constraint reads `tgt_pi`.

Native, `node/src/chainstate/pow.cpp` `CheckProofOfWork`:
```cpp
if (bnTarget > UintToArith256(consensus.powLimit)) { ... return false; }
```

## Reproduction

None (no toolchain in the container). To confirm, in a throwaway copy: build the classed fold under the dev FRI mode and prove a one-block chain from the pinned testnet genesis under the depth-7 builder, with block 1's header at `nBits = 0x207fffff`. Expect proof generation and `specie_verify_aggregate` with matching inputs (header, cum = 2, height 1) to succeed, while `CheckProofOfWork` with testnet params rejects the header.

## Recommendations

Either add a per-network MAX_TARGET comparison to the fold (select the bound with `net_sel` from `c_pin_network_from_genesis` and reuse the MSB-first comparator against `tgt_pi`), or state explicitly in Def. chainagg and the "Proof coverage" remark that the aggregate does not establish `T_dec <= MAX_TARGET` (alongside ASERT). Proof-only consumers would then know to validate headers themselves.

## Validation Information
