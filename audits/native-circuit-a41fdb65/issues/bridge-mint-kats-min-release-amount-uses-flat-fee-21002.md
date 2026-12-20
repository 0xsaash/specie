# Conformance vector `min_release_amount = 21002` is computed under the retired flat release fee; node and circuit reject a 21002-unit release

**Severity**: Info
**Impact**: A normative conformance vector gives a minimum release amount that both the node and the circuit reject (the true epoch-0 minimum is 21016). Anyone sizing releases from the vector builds blocks nobody can include. There is no node/circuit disagreement: both sides reject. The generator still encodes the flat-fee rule the code abandoned.
**Validation Status**: Plausible
**Location**: `prover/validity/src/bridge_verify.rs:469-530` (`kat_json`, `minamt = F_FEE + FLOOR`); `conformance/bridge_mint_kats.json:8`; production rule `node/consensus/ledger.hpp:174-191` (`release_fee`, `release_net`), `prover/validity/src/state_machine.rs:164-200`; spec `docs/spec/specie-data-structures-spec.tex:847-859` (Def. release)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants`
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/conformance-vectors-and-generated-constants` ("including ... release fee")
**In scope of audit?** Yes. Conformance vectors that claim to mirror the rules are in scope. Failure mode: "Documentation tables disagree with spec or code on values that change accept/reject (bridge-proof limit, release fee, ...)".

## Description
Def. release (spec lines 847-859) sets `release_fee(a,h) = max(F_FEE, floor(2 r_bps[k] a / 10^4))` and requires `net = a - release_fee >= FLOOR`. `ledger.hpp:release_net` and `state_machine.rs:check_release_amount` implement it, and so does the block AIR (RELF with the remainder range check).

The conformance generator `bridge_verify.rs:kat_json` uses the ad-valorem `release_fee` for its samples, but writes the headline field as:
```rust
minamt = F_FEE + FLOOR,          // bridge_verify.rs (format argument)
```
That is `2 + 21000 = 21002`, the minimum under the old flat `F_FEE` fee. `conformance/bridge_mint_kats.json:8` carries `"min_release_amount": 21002`.

At any release height (epoch 0, 8 bps), `gross = 21002` gives `fee = max(2, floor(21002*8/10^4)) = 16`, so `net = 20986 < FLOOR`. `CheckRelease` returns `BelowFee`, and the circuit's FLOOR borrow on net refuses it too. The true minimum is `21016` at 8 bps; node tests `bridge_release_derivation_kat_tests.cpp:81-87` and `bridge_coin_kat_tests.cpp:122` use it. It is 21084 (`MIN_LOCK_AMOUNT`) at the terminal 40 bps.

Nothing reads `min_release_amount`: a repo-wide grep finds only the generator and the JSON. So no code check ties the value to the rule, and the drift sits in a file the README calls "normative for the checks it states".

## Attack Scenario and Steps
Not an attack. A relayer, wallet or independent node implementation takes `min_release_amount` from `bridge_mint_kats.json` as the lower bound for releases. Releases of 21002..21015 units at epoch 0 are rejected at connect (`BadReleaseProof` via `BelowFee`) and cannot be proven. Users' burns of those sizes on the external layer can never be released on Specie under that sizing.

**Attack Requirements and Assumptions:**
- An integrator relies on the vector. No adversary is needed.

## Impact on Users
Wasted burns or stuck releases for integrators who trust the vector. Node and circuit stay in agreement.

## Technical Details / Code Analysis
`prover/validity/src/bridge_verify.rs` (`kat_json`) imports `release_fee, release_net, AGG_LAG, F_FEE, FLOOR` and computes per-sample fees ad valorem. It then emits `"min_release_amount": {minamt}` with `minamt = F_FEE + FLOOR`.

`node/consensus/ledger.hpp:174-191`:
```cpp
inline uint64_t release_fee(uint64_t height, uint64_t gross) {
  uint64_t ad_valorem = (uint64_t)((unsigned __int128)gross * release_fee_bps(height) / 10000);
  return ad_valorem < F_FEE ? F_FEE : ad_valorem;
}
inline bool release_net(uint64_t height, uint64_t gross, uint64_t* out_net, uint64_t* out_fee) {
  ...
  if (gross < fee || gross - fee < FLOOR) return false;
```
The same file's `materialization_samples` (`a: 150`, `a: 10000`) are coin-derivation samples whose net is below FLOOR. They are labelled as derivation samples, not acceptable releases, which is fine as long as readers know that.

## Reproduction
None run. Arithmetic: `floor(21002*8/10000) = 16`; `21002-16 = 20986 < 21000`.

## Recommendations
Emit the minimum from the rule: the smallest `a` with `release_net(AGG_LAG+1, a).is_some()` (21016 at epoch 0), or emit per-epoch minima. Alternatively drop the field. Add a consumer that checks `release_net(h, min) == Some(_)` and `release_net(h, min-1) == None`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
