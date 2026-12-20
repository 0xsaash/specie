# The node has no native height cap at HIST_MAX_HEIGHT, but the aggregate caps heights there, so the node activates six blocks the spec forbids and no proof can cover

**Severity**: Info
**Impact**: At heights above `HIST_MAX_HEIGHT` (2^24 - 2), the node activates up to `AGG_LAG` = 6 blocks that `rule:forkchoice` says cannot activate under this rules version. No aggregate can ever attest those blocks, and the chain then halts one block later through the coverage gate instead of at the specified height.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/validation.cpp:21-55` (`CheckBlockHeaderFields` / `CheckBlockHeader`); `node/src/chainstate/consensus_graft.cpp:85-120` (`ContextualCheckBlockHeader`); `node/src/chainstate/chainstate_manager.cpp:100-170` (`AcceptBlockHeader`); `node/src/node/node_context.cpp:4217-4260` (`AggproofVerdict`); in-circuit cap at `prover/fold/specie-fold/src/canonicity.rs:1083-1091` with `gadgets.rs:406-422` (`c_hist_height_gate_bits` / `c_hist_height_bits`) and `gadgets.rs:649-669` (`c_hist_append`, `assert_zero(carry)`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#agreement-over-the-full-parameter-domain` (with `#network-and-fork-domain-separation-agreement`, `#completeness-every-node-accepted-block-is-provable`, `#soundness-circuit-acceptance-implies-node-acceptance`)
**Violates security property:** `security-properties.md#agreement-over-the-full-parameter-domain/height-range-agreement` (the history bound is one of the listed height-dependent schedules). It also bears on `security-properties.md#completeness-every-node-accepted-block-is-provable`.
**In scope of audit?** Yes. The node and the aggregate disagree about which heights are valid: the node accepts blocks no honest prover can prove.

## Description
The consensus spec puts an upper bound on block heights:

> "The greatest valid non-genesis height is `HIST_MAX_HEIGHT` = 2^24 - 2; a higher block cannot activate under this rules version." (`rule:forkchoice`, `docs/spec/specie-data-structures-spec.tex:1583`)
>
> "For block h, the aggregate MUST enforce 1 <= h <= HIST_MAX_HEIGHT" (`spec.tex:2222`)

**Circuit side: enforced.** The classed fold computes `new_height` and passes it to `c_hist_height_bits`. That gadget splits it canonically into 31 bits and asserts bits 24..30 are zero, so h < 2^24. `c_hist_append` then appends the leaf at count h and asserts no carry-out (`assert_zero(carry)`). With h = 2^24 - 1 (all 24 bits set) the carry ripples out, so the circuit admits exactly 1 <= h <= 2^24 - 2. The `history` feature that compiles this in is a default feature of `specie-fold` (`Cargo.toml [features] default = ["history"]`), and the production cmake build keeps the defaults.

**Native side: no equivalent rule.** I found no rejection of a header or block above `HIST_MAX_HEIGHT` on any connect path:
- `CheckBlockHeaderFields`/`CheckBlockHeader` check version, `rulesVersion` and PoW.
- `ContextualCheckBlockHeader` checks ASERT `nBits`, MTP-11 and future time.
- `AcceptBlockHeader` checks genesis, parent and prev-invalid.
- `BlockCommit::Connect` checks no height bound.
- The only uses of `HIST_MAX_HEIGHT` in `node/src` are the history *serving* worker (`DriveHistoryOnce` returns `CapacityExceeded`, which is only logged), `HistoryArchive::Append` (serving), and a startup check on `nAnchorFloorHeight`. None of them gates activation.

**What actually stops activation.** Only the aggregate-coverage gate `AggproofVerdict`. It admits block N > AGG_LAG when a verified aggregate exists at an ancestor of height >= N - AGG_LAG. An aggregate at A = `HIST_MAX_HEIGHT` is provable and verifiable, so it covers N = `HIST_MAX_HEIGHT` + 1 … `HIST_MAX_HEIGHT` + 6. Those six blocks pass native connect and activate. The spec says no block above `HIST_MAX_HEIGHT` may activate, and the circuit can never attest them. Block `HIST_MAX_HEIGHT` + 7 is then withheld forever.

## Attack Scenario and Steps
No attacker is needed; this is a boundary disagreement.
1. The chain reaches height `HIST_MAX_HEIGHT` = 16,777,214. A producer folds and publishes the aggregate at that height (in-circuit h = 2^24 - 2 is allowed).
2. A miner mines block 16,777,215. Native header and body checks pass. `AggproofVerdict` finds the aggregate at 16,777,214 >= N - 6 and the block activates.
3. Blocks up to 16,777,220 activate the same way.
4. No aggregate exists or can exist for any of them: `c_hist_append` carries out at h = 2^24 - 1, and heights >= 2^24 fail the bit gate. Light clients and history-receipt users can never get a proof for these six blocks or a frontier containing them, though full nodes treat them as active.
5. Block 16,777,221 can never activate.

**Attack Requirements and Assumptions:**
- The chain must reach height 2^24 - 2. At the 600 s target spacing that is about 319 years. ASERT ties difficulty to wall-clock time and the future-time rule bounds timestamps, so an attacker cannot reach it meaningfully sooner.
- The spec says the chain must stop there under this rules version, so a halt is intended. The defect is where the halt lands (6 blocks late, with uncoverable activated blocks) and the fact that the bound is enforced by the circuit alone.

## Impact on Users
None near term. Long term, six blocks would be final on every full node yet never attested by any proof. Proof-trusting clients and full nodes would therefore disagree about the tip, and a rules-version upgrade planned around the spec's cap would find six extra activated blocks it must handle. The state-capacity budget (`INV-STATE-CAPACITY`, computed "at HIST_MAX_HEIGHT") is also stated for a height bound the node does not enforce. The overshoot of 6 blocks is negligible against the 40M-slot margin.

This is recorded mainly as a native-rule-with-no-native-channel finding: a spec rule enforced only by the circuit, with the node relying on coverage to approximate it.

## Technical Details / Code Analysis
Circuit cap, `prover/fold/specie-fold/src/gadgets.rs:406-422`:
```rust
/// Gates the height bits as canonical and below 2^24, returning the 24 bits.
pub fn c_hist_height_gate_bits(b: &mut CircuitBuilder<KoalaBear, D, NHO>, bits: &[BoolTarget]) -> [BoolTarget; HIST_PEAKS] {
    assert_eq!(bits.len(), 31);
    c_assert_lt_p_band(b, bits);
    for j in HIST_PEAKS..31 { b.assert_zero(bits[j].target); }
    core::array::from_fn(|i| bits[i])
}
...
pub fn c_hist_height_bits(b: &mut CircuitBuilder<KoalaBear, D, NHO>, height: Target) -> [BoolTarget; HIST_PEAKS] {
    let bits = b.split_le(height, 31);
    c_hist_height_gate_bits(b, &bits)
}
```
`gadgets.rs:649-668` (`c_hist_append`) ends with `b.assert_zero(carry.target);`, so count h = 2^24 - 1 is unsatisfiable. Both are called on `new_height` in the production classed fold (`canonicity.rs:1083-1091`, under `#[cfg(feature = "history")]`).

Native coverage gate, `node/src/node/node_context.cpp:4225-4241`:
```cpp
  const int64_t N = block->nHeight;
  if (N <= specie::consensus::AGG_LAG) { v.exempt = true; return v; }
  const int64_t floor_h = N - specie::consensus::AGG_LAG;
  ...
  if (CoverageForBranch(block) >= floor_h) {
    v.a_height = CoverageForBranch(block);
    v.present = true;
    v.rc = 0;
    return v;
  }
```
There is no `N > HIST_MAX_HEIGHT` reject here or in the header and connect checks quoted above (`validation.cpp:21-55`, `consensus_graft.cpp:85-120`, `chainstate_manager.cpp:100-170`).

The only native consumers of the bound are non-consensus, e.g. `node/src/node/node_context.cpp:4771-4773`:
```cpp
  const uint64_t hc = static_cast<uint64_t>(target->nHeight) + 1;
  if (hc > specie_core::HIST_MAX_HEIGHT + 1)
    return DriveResult::CapacityExceeded;   // history serving only; logged at 607
```

## Reproduction
None yet (no toolchain in the audit container). Confirming test:
- Unit (C++): build a regtest chain index with a synthetic tip at `nHeight = HIST_MAX_HEIGHT`, mark that block as having a verified aggregate (`m_agg_verified_ancestors` + store), and call `AggproofVerdict` on a child at `HIST_MAX_HEIGHT + 1`. Expect `present = true`, whereas the spec requires a reject. Then call `AcceptBlockHeader` for that child and observe that no height-based reject occurs.
- Unit (Rust): build the classed fold with `new_height = 2^24 - 1` and an otherwise honest witness. Expect an unsatisfiable `c_hist_append` carry (`assert_zero`) failure; with `2^24 - 2` it should be satisfiable.

## Recommendations
Add a native consensus rule at header acceptance (`ContextualCheckBlockHeader` or `AcceptBlockHeader`) rejecting any block with `nHeight > HIST_MAX_HEIGHT`, and mirror it in the Rust `state_machine` reference. Add a conformance or parse-boundary vector at heights `HIST_MAX_HEIGHT` and `HIST_MAX_HEIGHT + 1`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
