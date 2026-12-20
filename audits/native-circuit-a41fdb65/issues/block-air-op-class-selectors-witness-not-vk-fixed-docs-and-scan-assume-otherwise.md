# Block AIR op-class selectors are prover-chosen witness columns, but the docs, reject-channel table and determinism scan treat them as fixed by the verifying key

**Severity**: Info
**Impact**: No new exploit is shown. The documented "VK shape" protections and the automated free-witness evidence rest on a premise the production AIR does not have, so a future op-layout freedom (like the already-filed matured-position issue) would not be caught by the evidence cited for soundness.
**Validation Status**: Plausible
**Location**: `prover/validity/src/air/block_tx24.rs:3237-3273` (`BlockAir::preprocessed_trace`), `:3333-3370` (op-class main-trace columns `SLOCKW`, `SRELW`, `SREGW`, `DEL`, `INS`, `MAT`, `ISACT`, `SCB2`), `:3776-3817` (exec-leaf `op_type` built from those columns); `prover/validity/vendor/PLONKY3-MODIFICATIONS.md:19-28` (modification #1); `docs/security/REJECT-REASON-CHANNELS.md:16, 26, 41-42, 46, 65` ("VK shape" channel); `formal/docs/raw-witness-inventory.md:25` ("Structure premise")
**Found by agent:** sub-property-auditor, batch = `security-properties.md` Soundness / {Public-input interpretation agreement, Cross-component consistency, Fixed circuit structure, No ambient context in consensus values}
**Violates security property:** `security-properties.md#soundness-circuit-acceptance-implies-node-acceptance/fixed-circuit-structure` ("selector, op-class and layout columns that determine which constraints apply on each row are fixed by the verifying key rather than chosen by the prover"). This is a verification gap. The literal claim does not hold for op-class columns, and the replacement argument (binding through commitments) is not what the cited evidence checks.
**In scope of audit?** Yes. Scope covers "components that claim to mirror one side ... generated constants and verifier profiles" and the evidence cited for agreement. The sub-property is part of the soundness half of the main property.

## Description

The production block AIR (`BlockWotsAir` over `BlockAir`, wide layout) has a preprocessed table. That table fixes only the row-role layout of each segment: `SC0`, `SC1`, `SM`, `SMLAST`, `PLO`/`PHI` path-bit weights, `FMID`, `IS_SEG1`, `P2`-`P4`, the message-lane schedule `LEXP`/`LFOLD`/`LCMP`, `SGEN`, `SFIN`, and the coinbase marker `SCB` on segment 0. It also holds the WOTS-batch and XMSS row schedules. The only op-dependent cell is `SCB`, and `FoldCore::fold` forces it onto segment 0 alone (`fold_core.rs:828-829`).

Every other op-class selector is a main-trace witness column that the prover chooses per segment, limited only by AIR grammar gates. That covers whether a segment is a delete, an insert, a lock, a release, a registration or a matured insert, plus whether it is active or a second coinbase. The `W` suffix (`SLOCKW`, `SRELW`, `SREGW`) marks these columns as witness.

Three project documents still describe these selectors as fixed by the verifying key:

1. `prover/validity/vendor/PLONKY3-MODIFICATIONS.md` #1 justifies the preprocessed-commitment pin this way: a rogue prover could otherwise ship "the op-structure selectors: sc0/sc1, SCB coinbase, SREL bridge-release, STX2/slock/sreg ... (e.g. mark an ordinary output `SREL=1`, minting coins)". Today `SREL`, `slock` and `sreg` are witness columns. The pin does not stop a prover from setting `SRELW = 1` on an output segment. Other constraints do: the exec-leaf `op_type`, the bridge-op digest welded to the bridge aggregate, and the signed transaction digest.
2. `docs/security/REJECT-REASON-CHANNELS.md` assigns `MalformedNoInputs`/`NoOutputs`, `BridgeLockInvalidOutputs`, `BridgeRegisterInvalidOutputs`, `UnsupportedTxVersion` and `BodyMalformed` to the "VK shape" channel ("the audited operation shape committed by the verifier key"). No operation shape is committed by the key beyond segment count and the segment-0 coinbase. These rules are enforced, if at all, by AIR grammar gates on witness columns.
3. `formal/docs/raw-witness-inventory.md` step 2 ("Structure premise") fixes `ISACT`, `DEL`, `INS`, `MAT`, `SLOCKW`, `SREGW`, `SRELW` and `SCB2` to their honest values on real rows before running the free-witness and determinacy scan. So the scan never analyses op-layout freedom, which is the one place a prover can choose which constraints apply on a real row.

What actually ties op-class to the node is commitment binding:

- `op_type = INS + SCB + SCB2 + 2·MAT + 3·SLOCKW + 3·SRELW + 5·SREGW` enters every exec leaf, and the fold welds the exec-leaf digest to the header `executionRoot` (`canonicity.rs:914`).
- The bridge-op digest is welded to the bridge aggregate (`gadgets.rs:195-201`).
- The input-owner and message digests are shared with the signature constraints.
- The ring leaf is welded to the coinbase and matured commitment PIs.

That binding is sound only if every op-class assignment the grammar admits on real rows gives a commitment set some node-valid body also gives. One known exception is already filed: `block-air-matured-insert-position-unconstrained-exec-root-off-p5`, where matured inserts can be placed after the transactions.

## Attack Scenario and Steps

No new concrete attack is shown. The risk is the evidence gap:

1. A circuit change relaxes or omits a grammar gate on an op-class witness column, for example the ordering gate `stxs * anyrel = 0` at `block_tx24.rs:3413` or the lock-output-count gates.
2. The preprocessed pin still passes, because the table never encoded op-class.
3. The free-witness scan still passes, because its structure premise fixes op-class to honest values.
4. The reject-channel check still passes, because it only checks that each variant is named.
5. A prover can then build a proof whose op layout no node-valid body has, as already happened with matured position.

**Attack Requirements and Assumptions:**
- Prover-level adversary, which is in scope.
- A grammar gate must be missing for the op-class combination in question. Apart from the filed matured-position case, none was found in this run (see Technical Details).

## Impact on Users

None today beyond the already-filed matured-position issue. The concern is assurance: reviewers and the formal and automated evidence treat op shape as VK-fixed, so a regression in op-class gating would reach production unflagged and let an aggregate attest a header no node accepts.

## Technical Details / Code Analysis

The preprocessed trace depends on `ops` only through `SCB` (`block_tx24.rs:3242-3264`):

```rust
for (si, op) in self.ops.iter().enumerate() {
    let base = si * h;
    v[base * PRE + SC0] = F::one();
    v[(base + 1) * PRE + SC1] = F::one();
    ...
    let cb = matches!(op, Op::CoinbaseInsert);
    for r in 0..h { if cb { v[(base + r) * PRE + SCB] = F::one(); } }
    if cb { v[(base + 1) * PRE + SCBC1] = F::one(); }
    ...
}
```

The op-class columns are read from the main trace and constrained only for booleanity, per-segment constancy and mutual exclusion (`block_tx24.rs:3333-3366`):

```rust
let slock = l(SLOCKW); let srel = l(SRELW); let sreg = l(SREGW);
builder.assert_zero(slock.clone() * (slock.clone() - one.clone()));
builder.assert_zero(srel.clone() * (srel.clone() - one.clone()));
...
builder.assert_zero(sdel.clone() + sins.clone() + slock.clone() + sreg.clone() + smat.clone() - ia.clone());
builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SRELW].into() - srel.clone()));
```

They reach the header only through the exec leaf (`block_tx24.rs:3776-3780, 3798-3817`):

```rust
let op_type = sins.clone() + scb.clone() + scb2.clone()
    + AB::Expr::from(F::new(2)) * smat.clone()
    + AB::Expr::from(F::new(3)) * slock.clone()
    + AB::Expr::from(F::new(3)) * srel.clone()
    + AB::Expr::from(F::new(5)) * sreg.clone();
...
builder.when_last_row().assert_zero(l(DACC + i) - pis[3 * N2 + 6 + i].clone());
```

and the classed fold welds that PI to `executionRoot` (`prover/fold/specie-fold/src/canonicity.rs:809-817, 914`).

In this run I spot-checked the gates that stand in for "VK shape":
- Release suffix: `stxs * anyrel = 0`, `block_tx24.rs:3413`.
- Bridge-tx position: `stxs * anybrg * (1 - SLKTX - SRGTX) = 0`, `:3411`.
- Inactive suffix: `:3352-3354`.
- `SCB2` only on segment 1, tied to `has2`: `:3343-3345`.
- `SRELW` implies insert: `:3363`.

All are present. The bridge-block AIR, which has no preprocessed table, derives its row roles from a one-hot `RSEL` that is fully forced by a first-row pin and a shift transition (`bridge_block24.rs:1299-1307`). Its op-class `S_LOCK`/`S_REL`/`S_REG`/`S_NOP` is constant per segment (`:1384-1386`) and enters its leaf (`:1621-1633`), which is welded to the block's bridge-op digest.

## Reproduction

None. To confirm the evidence gap, pick one op-class grammar gate (for example `block_tx24.rs:3413`), delete it in a scratch copy, and run:
- the raw-witness free-witness scan (`prover/validity/tests/pq_w24_constraint_extract.rs` / the inventory driver);
- the preprocessed-pin tests;
- `ci/check_reject_channels.sh`.

The expectation is that all three pass. A real-path check would also have to show that a forged trace using the freed combination passes `check_constraints`.

## Recommendations

- Correct `PLONKY3-MODIFICATIONS.md` #1 and the "VK shape" rows of `REJECT-REASON-CHANNELS.md` so they name the AIR grammar gates and commitment welds that enforce op shape today, or move the op-class selectors back into the preprocessed table if VK-fixing is the intended design.
- Drop the "structure premise" from the free-witness scan for real rows, or add a separate check that enumerates op-class assignments the grammar admits on real rows and confirms each maps to a node-valid exec leaf, ring leaf and signature set.
- Reword the sub-property, or record in the audit, that op-class is bound by commitments rather than by the key.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
