# Linked fold verifier's BLAKE3 header id is CPU-dispatched despite the "portable backend" claim

**Severity**: Info
**Impact**: The aggregate verifier's recomputation of the tip header id (`hashPow`) runs a host-selected BLAKE3 SIMD backend, while the node's own id uses the portable C backend. Host independence of the `rc 5` verdict therefore rests on upstream SIMD-equivalence that is neither documented correctly in-tree nor tested across CPU profiles. Today this is a verification gap, not a demonstrated divergence.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/Cargo.toml:48-50`; `prover/validity/src/header.rs:197-206,227` (`Header::pow_hash`, `blake3_256`); `prover/fold/specie-fold/src/abi.rs:150-153` (`verify_aggregate_impl` tip-id comparison); `node/CMakeLists.txt:8-17` (node C BLAKE3, portable only)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` → Native entry points apply one rule set → Verdict independence from local configuration and host → Host independence
**Violates security property:** `security-properties.md#native-entry-points-apply-one-rule-set/verdict-independence-from-local-configuration-and-host/host-independence`
**In scope of audit?** Yes

## Description
The sub-property requires that CPU-feature dispatch and SIMD-versus-portable backends never change a consensus value or verdict that is computed natively.

The node's C BLAKE3 is pinned to the portable backend. `node/CMakeLists.txt:15-17` compiles it with `BLAKE3_NO_SSE2 BLAKE3_NO_SSE41 BLAKE3_NO_AVX2 BLAKE3_NO_AVX512 BLAKE3_USE_NEON=0`, so every host computes `PowHash` with the same code.

The aggregate verifier is linked into the node as `libspecie_fold`. It recomputes the tip header id in Rust (`hdr.pow_hash(&c24_tip)`, `abi.rs:150`) and rejects with rc 5 if that id differs from the aggregate's `id_latest` public inputs. `pow_hash` calls `blake3::hash` (`header.rs:227`) from the crates.io `blake3` 1.8.5 crate, which `specie-fold` enables with `features = ["pure"]`:

```toml
# prover/fold/specie-fold/Cargo.toml:48-50
# The portable Rust backend avoids exporting C blake3 symbols that collide with the node's own
# blake3 at link time; output is byte-identical.
blake3 = { version = "1", features = ["pure"] }
```

The comment calls this "the portable Rust backend". As I understand the upstream crate, `pure` only removes the C and assembly implementations. On x86_64 the crate still builds its Rust-intrinsic SSE2, SSE4.1 and AVX2 implementations and picks one at run time with CPU-feature detection. I could not confirm this here: the crate source is not in `targets/` (see Reproduction). On a host with SSE4.1, `compress_in_place` for the header preimage (4 + 4 + 292 + 48 bytes, a single chunk) runs `rust_sse41`. On another host it runs `rust_sse2` or portable code. Feature unification does not change this, because `specie-prover`'s plain `blake3 = "1"` merges into the same `pure` build.

So the node computes the header id with one fixed backend, and the verifier it links recomputes the same value with a backend chosen per CPU. The two agree only if upstream's SIMD backends are bit-identical to its portable one. That is standard and tested upstream. No in-tree gate checks it on the shipped CPU profiles: the KAT comparison of C `PowHash` against Rust `pow_hash` runs only on the CI host's dispatch path. The earlier host-independence argument (`runs/sub-properties/verdict-config-mirrors-lean-conformance-children.md`, A step 6) treated `pure` as the portable path, and that step is wrong as stated.

## Attack Scenario and Steps
No concrete attack. To matter, a BLAKE3 Rust SIMD backend would have to differ from portable BLAKE3 on the 348-byte header preimage. Then:
1. An honest prover proves a node-valid block. The circuit's `c_pow_hash_combiner` computes the spec BLAKE3 id, which equals the node's portable C id.
2. A node whose CPU selects the faulty backend recomputes a different `tip_id` in `verify_aggregate_impl`. It returns rc 5, which the node classifies as Invalid (`node_context.cpp` aggregate verdict mapping), so it refuses valid coverage that nodes on other CPUs accept.

**Attack Requirements and Assumptions:**
- Requires a defect in an upstream BLAKE3 SIMD backend. None is known. No attacker capability is involved beyond choosing header bytes.
- This is filed as a verification gap or fragility, not an exploitable bug.

## Impact on Users
None demonstrated. The finding is that a host-independence assumption on a verdict path is undocumented (the in-tree comment says the opposite) and is not tested across the CPU profiles the node and `specie-proverd` ship (baseline, avx2, avx512 on x86_64; generic on aarch64).

## Technical Details / Code Analysis
- `node/CMakeLists.txt:8-17`: the C BLAKE3 library is built from `blake3.c`, `blake3_dispatch.c` and `blake3_portable.c` only, with all SIMD disabled.
- `prover/validity/src/header.rs:197-206`: `pow_hash` builds `DOM_POW_OUTER` BE ‖ LE32(PREFIX_LEN) ‖ `ser[..PREFIX_LEN]` ‖ `pow_digest_bytes` and calls `blake3_256`. Line 227: `blake3::hash(b)`.
- `prover/fold/specie-fold/src/abi.rs:149-153`:
  ```rust
  let c24_tip = specie_prover::poseidon2_w24::Consts24::frozen();
  let tip_id = hdr.pow_hash(&c24_tip).ok_or(5)?;
  if pis[2 * RW + GW..2 * RW + 2 * GW] != id_groups_kb(&tip_id)[..] {
      return Err(5);
  }
  ```
- `specie_verify_history_receipt` takes the same path for its tip and for header ids on the receipt path.

## Reproduction
None. This would confirm or rule it out:
- Fetch blake3 1.8.5 and read `build.rs` and `src/platform.rs` to confirm that `pure` keeps the `rust_sse2`, `rust_sse41` and `rust_avx2` runtime dispatch on x86_64.
- Run the header-id KAT (C `PowHash` against Rust `Header::pow_hash`) on the conformance and refchain headers three times: with the default dispatch, with SIMD detection forced off (for example under an emulator such as `qemu-x86_64 -cpu qemu64`, which has no SSE4.1 or AVX2), and on an AVX2 host. Compare the outputs.

## Recommendations
- Correct the `Cargo.toml` comment: `pure` is not the portable backend.
- Either force the portable path for the verify-side header id (for example a hand-written portable compress, or a crate configuration that disables Rust SIMD), or add a CI check that runs the header-id KAT under each shipped CPU profile and with SIMD detection disabled.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
