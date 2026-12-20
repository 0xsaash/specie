# The prover daemon's production fold bake is checked against the pinned VK only on the durable-cache path, so it skips the check when the cache directory is unset or the ring depth has no pin

**Severity**: Info
**Impact**: In production FRI mode, `specie-proverd` (and any `FoldProver` built in production mode) serves verification on its verify socket under a fold key that was never compared with the pinned fold-VK digest, whenever `SPECIE_FOLD_CACHE_DIR` is unset or the ring depth has no pin. Today the only consumer, `specied`, catches this by hashing the daemon's key against its own pin (`CheckVerifyVk`), so the outcome is fail-closed. The library's own "freshly baked fold fixed point failed the pinned-VK anchor" guard is environment-dependent.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/fold_cache.rs:446-483` (`load_or_bake_fixed_point`), `:39-46` (`pinned_vk_sha256_hex`), `:63-80` (`anchor_or_reject`, `cache_key`); `prover/fold/specie-fold/src/fold_core.rs:306`; `prover/fold/specie-fold/src/server.rs:343-380`; `node/src/node/init.cpp` (the `SPECIE_FOLD_SAMPLE_CACHE` opt-out block); `node/src/consensus/fold/prover_client.cpp:404, 618, 805-818`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning (depth-3 A-D: absent-pin behaviour, runtime FRI mode fixation, static configuration designation, memoized verifier-state keying)
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning/key-pin-enforcement-at-verification/absent-pin-behaviour` (also bears on the sibling `.../pinned-artifact-provenance/bake-input-integrity`)
**In scope of audit?** Yes. The prover daemon is a verifier the node relies on for aggregate verification on `-prove` nodes. The sub-property requires that an absent pin fails closed "rather than ... skipping the check".

## Description

`FoldCore::new` bakes the fold fixed point through `fold_cache::load_or_bake_fixed_point(fri_mode, ring_depth, …)` (`fold_core.rs:306`). The pinned-VK anchor (`anchor_or_reject`) is applied in only two places, both inside the durable-cache branch:
- on a cache hit (`if fri_mode == PROD_FRI_MODE { anchor_or_reject(...) }`, reject and rebake);
- after a fresh bake (`if fri_mode == PROD_FRI_MODE { if let Err(..) = anchor_or_reject(..) { panic!("freshly-baked fold fixed point failed the pinned-VK anchor …") } }`).

The function reaches that branch only when it has a cache `path`:

```rust
// prover/fold/specie-fold/src/fold_cache.rs:461-483 (abridged)
let path = match std::env::var_os("SPECIE_FOLD_CACHE_DIR") {
    None => { eprintln!("specie-fold: durable cache DISABLED (SPECIE_FOLD_CACHE_DIR unset) — baking …"); None }
    Some(dir) => match cache_key(fri_mode, ring_depth) {
        None => { eprintln!("specie-fold: durable cache SKIPPED — no pinned VK for ring_depth={ring_depth} … — baking"); None }
        Some(k) => { … Some(dir.join(cache_file_name(&k))) },
    },
};
let (gate_ser, gen_ser) = fold_serializers(dummy_candidates);
let Some(path) = path else { return bake(); };   // <-- no anchor on this return
```

`cache_key` is `None` exactly when `pinned_vk_sha256_hex(ring_depth)` is `None`, that is, for a ring depth other than 7 or 3 (`fold_cache.rs:39-46, 72-80`). So in production mode:
- **Absent pin** (ring depth without a pin): the bake is returned unanchored. The log line calls it "SKIPPED", and no error is raised.
- **Pin present, cache directory unset**: the bake is also returned unanchored.

The daemon then caches that key (`vk_cached = (*prover).vk_bytes()`, `server.rs:362`) and answers `OP_VERIFY` on its verify socket under it (`serve_verify`, `server.rs:122-160`).

`specied` creates the second case itself when the operator opts out of the sample cache. `init.cpp` sets `SPECIE_FOLD_CACHE_DIR` only in the non-opt-out branch (`is_off(getenv("SPECIE_FOLD_SAMPLE_CACHE"))` → no `setenv`), so the spawned daemon inherits an environment with no cache directory.

Why it is fail-closed today:
1. `ProverClient` runs `CheckVerifyVk` on every verify-socket connect and reconnect (`prover_client.cpp:404, 618`). It hashes the bytes the daemon returns for `OP_VK` (the same `Arc` it verifies with) and compares them with `FoldVkFor(RULES_VERSION, ring_depth)`. It returns false when that pin is empty (`:805-818`). The node also runs `PreflightVkDigest` at startup in production mode.
2. A daemon at an unpinned ring depth is therefore refused (empty pin), and a daemon whose unanchored bake drifted is refused (digest mismatch).

So the library-level guard named "fail-closed anchor" is conditional on an environment variable and on a pin existing. The only effective anchor is the consumer-side check in the node.

## Attack Scenario and Steps

There is no live attack in the target, because the node's consumer-side check catches both cases. Latent scenarios:
1. A bake input drifts from the pinned circuit, for example a class sample from a stale `SPECIE_FOLD_SAMPLE_CACHE` build, a source edit, or a GPU Merkle divergence. The daemon runs with `SPECIE_FOLD_CACHE_DIR` unset (operator opt-out). The daemon starts and serves verification under the drifted key instead of panicking at bake as the code intends. Only `CheckVerifyVk` stops it.
2. A future consumer of the daemon, or of `FoldProver` in-process (a second node process, a tool, a refactor that drops `CheckVerifyVk` or keeps only the self-reported `PreflightVkDigest`), would verify under that unanchored key.

**Attack Requirements and Assumptions:**
- Requires a bake-input drift (not attacker-controlled under the stated adversary) plus a consumer that does not re-check the key bytes. Neither exists in-tree today.

## Impact on Users

None today. The guarantee that a production daemon never runs a fold key other than the pinned one rests solely on the node's `CheckVerifyVk`. The library's own anchor, which `fold_cache.rs` documents as "Accepts a loaded or baked circuit only if its verifier digest equals the pinned digest", silently does not run in two configurations.

## Technical Details / Code Analysis

Anchor sites, both inside the cache branch (`prover/fold/specie-fold/src/fold_cache.rs:485-503`):
```rust
load_or_build_locked(&path, || {
    let (cyc, tgts) = load_cyc_tgts(&path, &gate_ser, &gen_ser)?;
    if fri_mode == PROD_FRI_MODE {
        if let Err(error) = anchor_or_reject(&cyc, ring_depth) { …; return None; }
    }
    …
}, || {
    let (cyc, tgts) = bake();
    if fri_mode == PROD_FRI_MODE {
        if let Err(error) = anchor_or_reject(&cyc, ring_depth) {
            panic!("specie-fold: freshly-baked fold fixed point failed the pinned-VK anchor …");
        }
    }
    …
})
```
`anchor_or_reject` itself fails closed on a missing pin (`NoPinForRingDepth`, `:63-69`), but it is never reached when the pin is missing, because `cache_key` returns `None` first.

## Reproduction

None executed (no cargo in this container). To confirm:
1. In a test-seams build, make one class sample differ from the pinned circuit (for example via a forge seam with `fixtures_pristine()` forced true, or a one-gate source edit). Run `FoldProver::new_with_ring_depth(0, 7)` with `SPECIE_FOLD_CACHE_DIR` unset, and observe that it returns without the "failed the pinned-VK anchor" panic. With the variable set, observe the panic.
2. Run `FoldProver::new_with_ring_depth(0, 5)` with the cache directory set. Observe the "durable cache SKIPPED — no pinned VK" log and no error.
3. Start `specie-proverd <sock> 2 0 5` and observe that it serves `OP_VERIFY`. Connect `ProverClient` with ring depth 5 and observe the refusal (empty pin). This confirms that the consumer is the only anchor.

## Recommendations

- In production mode, apply `anchor_or_reject` on every return path of `load_or_bake_fixed_point`, including the cache-disabled branch. Treat a missing pin as an error (`NoPinForRingDepth`) instead of "SKIPPED".
- Have `specie_fold_prover_new_with_ring_depth` return null for `fri_mode == 0` at an unpinned ring depth.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
