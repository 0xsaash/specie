# The signed fee ceiling covers only one block of base-fee growth, while every transaction stays valid for 2,016 blocks

**Severity**: Info
**Impact**: If the base fee keeps rising for two blocks after a transaction is signed, the transaction cannot be included until the fee falls back. If congestion lasts until expiry, the transaction's leaf has been spent for nothing and its inputs stay frozen for about 2,144 blocks. For an end-of-life sweep, that wastes one of the address's 1,024 reserve leaves.
**Validation Status**: Plausible
**Location**: `wallet/core/include/specie/wallet/fee_model.h:88-96` (`fee_ceiling_for`), `wallet/core/include/specie/wallet/consts.h:35` (`EXPIRY_DELTA_BLOCKS`), callers `wallet/walletd/src/wallet_payment_plan.cpp:162-171`, `wallet/core/src/tx_builder.cpp:111-116,161`, `wallet/core/src/sweep.cpp:39`, `wallet/core/src/consolidation.cpp:76`, `wallet/walletd/src/wallet_bridge_plan.cpp:27-51`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 124/134/137/142 (label A: "Signed transaction content is fixed, reproducible and includable")
**Violates security property:** `security-properties.md#transaction-construction-retry-and-re-broadcast-never-re-sign-a-leaf/signed-transaction-content-is-fixed-reproducible-and-includable/fee-ceiling-and-expiry-keep-the-transaction-includable-until-expiry`
**In scope of audit?** Yes, as a verification gap. No leaf is reused. The effect is a wasted leaf and a long freeze, which bears on "no operation strands funds" only through end-of-life reserve consumption.

## Description
Wallet Rule `wr:rbf` (`#ws-wr-rbf`, `specie-wallet-spec.tex:841-848`) says: "A wallet MUST finalize all transaction terms and select fee_max before calling bind_and_sign, accounting for base-fee growth (including the integer minimum-1 step per block) and any halving-epoch security-fee step prior to expiry_height." The design rationale (`#dt-no-rbf-no-cpfp`) says wallets "must size fee_max and expiry_height conservatively during congestion".

The wallet handles the security-fee part correctly. `security_fee_ceiling` evaluates the rate at `tip + EXPIRY_DELTA_BLOCKS`, and the schedule never decreases. The base-fee part covers one block only:

```cpp
// wallet/core/include/specie/wallet/fee_model.h:88-96
// Reserve one full block of base-fee growth at twice the congestion target.
inline constexpr uint64_t BASE_FEE_CHANGE_DENOM = 8;
inline uint64_t fee_ceiling_for(uint64_t input_count, uint64_t output_count, uint64_t base_fee, uint32_t version = 1) {
  base_fee = std::min(base_fee, uint64_t(A_MAX));
  const uint64_t growth = std::max<uint64_t>(1, base_fee / BASE_FEE_CHANGE_DENOM);
  const uint64_t next = std::min(base_fee + growth, uint64_t(A_MAX));
  return std::max(fee_for(input_count, output_count, FEE_RATE_DEFAULT, version),
                  realized_fee_for(input_count, output_count, next, version));
}
```

Every build path sets `expiry_height = tip + EXPIRY_DELTA_BLOCKS` with `EXPIRY_DELTA_BLOCKS = 2016` (`consts.h:35`; `tx_builder.cpp:97,153,211`; `wallet_rpc_sweeps.cpp:63,206`). Consensus `BaseFeeNext` (`node/src/consensus/base_fee.h:24-67`) raises the base fee by up to `b/8` per block (`MAX_PAYLOAD_BYTES = 2 × TARGET_PAYLOAD_BYTES`, `BASE_FEE_MAX_CHANGE_DENOM = 8`). So:
- For a 1-input, 2-output payment, `vsize = VSIZE_REF`, so `realized_fee = b`. The ceiling is `max(7527, 1.125·b0)` plus the security fee.
- When `b0 ≳ 6,700` (any period of sustained congestion), two consecutive full blocks raise `b` to `1.2656·b0`. That exceeds the ceiling, so the transaction is `FeeCeilingExceeded` at every height until `b` falls back below `1.125·b0`.
- When `b0` is small, the size-based `fee_for` term (7,527 units for this shape) happens to give far more headroom. That is a side effect of `FEE_RATE_DEFAULT = 1` and `vsize ≥ VSIZE_REF`, not a growth model.

Covering truly worst-case growth over 2,016 blocks is not feasible: `(9/8)^2016` saturates at `BASE_FEE_MAX`. So the wording of `wr:rbf` and of the child sub-property ("covers worst-case base-fee growth ... up to expiry") cannot be met as written with a 2,016-block expiry. The wallet resolves the tension by choosing a one-block margin. That choice is undocumented in the operator guide, and `fee_max` is not disclosed as a growth bound to the user.

## Attack Scenario and Steps
This is mainly a congestion hazard, not an attack.
1. While the base fee is high, the user sends (or the background tick auto-sweeps). The ceiling allows one block of 12.5% growth.
2. Demand stays above target for two or more blocks. The transaction is now contingently invalid (`#ws-wr-bind-b-contingent-freeze`). It waits within `fee_max`, and `replay_payments` rebroadcasts it while `tip < expiry`.
3. If the base fee does not return below the ceiling before `expiry_height`, the transaction expires. Its inputs are released only at `expiry + 128` (`release_expired_freezes`, `EXPIRY_RELEASE_MARGIN_BLOCKS`), and the rebuilt spend uses a fresh leaf.

**Attack Requirements and Assumptions:**
- Anyone who can fill blocks above target (spam or a miner) can cause step 2. Keeping the transaction out until expiry requires sustained congestion for about 2,016 blocks, which is expensive.
- A malicious node can already withhold the broadcast, which has the same end result, so this adds little for the node adversary. The node-supplied base fee is bounded only by `BASE_FEE_MAX` (`real_chain_client.cpp:183-200`). Under-reporting it makes the ceiling too low from the start, but that is no worse than withholding.

## Impact on Users
- Payments and consolidations can be delayed for up to about 2,144 blocks, with their inputs frozen. No re-signing happens, so no key is disclosed.
- Every expiry wastes one leaf at each input owner. At an address in its end-of-life reserve (1,024 leaves), every failed sweep spends reserve capacity that `wr:exhaust` sizes for live coins.

## Technical Details / Code Analysis
- Ceiling: `fee_model.h:88-96`, quoted above. Callers: `plan_tx` sets the minimum ceiling and refuses a caller fee below it with `TIGHT_CEILING` (`wallet_payment_plan.cpp:162-171`). `build_autosized` iterates the same function (`tx_builder.cpp:104-119`). Sweeps use `plan_sweep_amounts` (`sweep.cpp:39`), consolidation uses `consolidation.cpp:76`, and bridge locks use `wallet_bridge_plan.cpp:27-51` and `tx_builder.cpp:161`.
- Expiry: `consts.h:35`, `EXPIRY_DELTA_BLOCKS = 2016`.
- Consensus growth: `node/src/consensus/base_fee.h:41-48`, `delta = b·(used−τ)/(τ·8)`, minimum 1, with `used ≤ 2τ`.
- Inclusion check: consensus `validate_inner` requires `realized_fee + sec_fee ≤ fee_max` (`FeeCeilingExceeded`; `#cs-rule-validtx-fee-ceiling`).

## Reproduction
None (no compiler here). A unit test would settle it. Take `b0 = 10,000` and a 1-input, 2-output payment, and compute `fee_ceiling_for(1, 2, b0)`. Apply `BaseFeeNext` twice with `payload_len = MAX_PAYLOAD_BYTES`, then assert `realized_fee_for(1, 2, b2) + sec > fee_max`. A regtest functional test can do the same by mining two full blocks after a `send` and observing the node's `FeeCeilingExceeded` on `rebroadcast`.

## Recommendations
- Either size `fee_max` for a documented number of blocks of maximum growth, with an expiry delta short enough that the bound is meaningful, or shorten `EXPIRY_DELTA_BLOCKS` and document the chosen trade-off against `wr:rbf`.
- Disclose `fee_max` and the growth it tolerates before signing, as `wr:rbf` suggests ("SHOULD disclose both fee components and fee_max").
- For owner sweeps out of the end-of-life reserve, use a larger growth margin, because each failed sweep wastes a scarce reserve leaf.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
