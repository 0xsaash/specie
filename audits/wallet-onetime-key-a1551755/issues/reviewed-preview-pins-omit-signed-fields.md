# Reviewed-preview pins do not bind the whole signed digest: the payment pin drops expiry and the bridge-lock pin covers only the mint commitment

**Severity**: Low
**Impact**: A `bridgelock` submitted with the reviewed `expected_mint_commitment` can sign a lock whose locked amount, change destination, inputs, fee ceiling and expiry all differ from the reviewed preview. A `send` submitted with the reviewed `expected_txid` can sign a different expiry than the one reviewed. No one-time leaf is reused: each re-plan is a fresh bind-once signature. What is lost is the consent guarantee that the signed message is the reviewed one.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_payment_plan.cpp:259-263` (`preview_pin_digest`); `wallet/walletd/src/wallet_rpc_payment.cpp:86,271-281` (`buildtx` / `send` pin); `wallet/walletd/src/wallet_bridge_plan.cpp:76-82` and `wallet/walletd/src/wallet_rpc_bridge.cpp:116-158` (bridge pin)
**Found by agent:** sub-property-auditor, batch = `security-properties.md` → Transaction construction → Transaction terms finalized before binding → "Approved previews pin the entire signed message" (label B, run `2026-12-20-discovery-preview-payment-id`)
**Violates security property:** `security-properties.md#transaction-construction-retry-and-re-broadcast-never-re-sign-a-leaf/transaction-terms-finalized-before-binding/approved-previews-pin-the-entire-signed-message`
**In scope of audit?** Yes. The sub-property is in the tree. Failure mode `failure-modes.md` line 7 names exactly these two variants ("only the mint commitment, or a digest with expiry forced to a constant"). The finding does not by itself produce leaf reuse (see Impact).

## Description

The sub-property requires that "a reviewed or pinned preview binds the full digest, including expiry and the salts and nonces derived from the leaf actually reserved, so a re-plan that changes any signed field is refused."

walletd offers two reviewed-preview pins for ordinary signing. Neither covers the full signed message:

1. **Payment pin (`buildtx` → `send expected_txid`).** `txidPreview` and the comparison in `send` both use `preview_pin_digest`, which copies the planned transaction, overwrites `expiry_height` with the constant 1, and digests the copy. The real transaction is signed with `expiry_height = tip + EXPIRY_DELTA_BLOCKS` (2016), and `tip` is read again at `send` time. Every other digest field is pinned: inputs, outputs, recipient and change salts (derived from the predicted leaf), fee ceiling, and network and fork id. The `buildtx` help text documents that expiry is not pinned ("confirm re-plans against the then-current tip"). So this deviation is deliberate, but it contradicts the property as worded.

2. **Bridge-lock pin (`bridgelock preview=true` → `bridgelock expected_mint_commitment`).** The pin value is `specie_mint_commitment(chain_id, mint_selector, dest, nonce)`. `a_lock` is not an input to the mint commitment (`node/src/ledger/wallet_abi_shim.cpp:92-107`). Several other signed fields are also outside it:
   - `a_lock`, the locked amount, which is a v2 digest field;
   - the input set;
   - `fee_max`, recomputed from the node-reported base fee at lock time;
   - the change output's owner (the caller-supplied `change_to`) and its amount;
   - `expiry_height`.

   The nonce is derived from the predicted leaf of the first input address. So the pin does detect a leaf change at that address, but nothing else in this list.

## Attack Scenario and Steps

**Bridge lock, agent or automation substitution (main case):**
1. A human reviews `bridgelock 1000000 <chain> 7 <dest> preview=true`. The preview shows `locked_units=1000000`, `fee_units`, `change_units`, `inputs` and `mint_commitment=M`.
2. The approving workflow hands M to an automation (an agent, a script, or the UI confirm step) as the binding approval. The operator guide's approval model is "pin an approved preview".
3. The automation submits `bridgelock 5000000 <chain> 7 <dest> change_to=<other address> expected_mint_commitment=M`. The parameters differ from the reviewed ones because of a bug, a compromised agent, or stale UI state.
4. `plan_bridge_lock` runs at the same tip. Unless another signature has moved that address's next leaf, the first input address's next leaf is unchanged, so the nonce, and therefore M, is unchanged.
5. `expected_mc == derived_mc`, so the pin passes. The wallet signs and broadcasts a lock of 5,000,000 units with change sent to an address the reviewer never saw.

**Bridge lock, state drift without any caller change:** between preview and lock, the node-reported base fee rises, or a larger coin confirms at the same first-input address (`unattended_pool` sorts by amount). The re-plan picks different inputs and a different `fee_max` and change amount, but M is the same. The lock is signed with terms the reviewer did not see.

**Payment, expiry drift:** the preview at tip T shows `expiry_height = T+2016`. The send happens at tip T+k and signs `expiry_height = T+k+2016`. The pin passes.

**Attack Requirements and Assumptions:**
- For the substitution case, the party that submits the final call must differ from the party that reviewed it. That is the workflow the pin exists for (operator guide and `docs/agent-operations.md`: "pin an approved preview"). `bridgelock` requires the operator credential, so this is an integrity gap in the approval workflow, not a privilege escalation.
- The state-drift case needs only an ordinary node (or a lying node, for the base fee) and new coins arriving between review and confirmation.

## Impact on Users

- The `expected_mint_commitment` approval for a bridge lock guards only the destination binding. The locked amount and the change destination can be substituted under the same approval, and redirected change is a direct loss to the user.
- The fee ceiling and inputs can differ from what was reviewed. Because change floats, the realized fee is still set by consensus, so this mostly affects the user's consent rather than their funds.
- For payments, a later-than-reviewed expiry extends how long the inputs stay reserved by at most the review-to-send delay. This is a minor effect.
- No WOTS+ leaf signs two messages: every re-plan goes through `bind_inputs` → `next_leaf_for` → `reserve`.

## Technical Details / Code Analysis

`wallet/walletd/src/wallet_payment_plan.cpp:259-263`:
```cpp
Hash preview_pin_digest(WalletContext& w, const Tx& tx) {
  Tx t = tx;
  t.expiry_height = 1;
  return w.digest(t);
}
```
It is used for both the displayed value (`wallet_rpc_payment.cpp:86`, `txidPreview`) and the check (`wallet_rpc_payment.cpp:271-281`, `TX_PREVIEW_MISMATCH`). The signed digest is computed later in `sign_tx` over the real `tx`, whose `expiry_height` was set by `plan_tx` at the send-time tip.

`wallet/walletd/src/wallet_bridge_plan.cpp:76-82`, the only pinned value for a bridge lock:
```cpp
  Hash derived_commitment{};
  specie_mint_commitment(tx.chain_id.data(),
                         tx.mint_selector,
                         tx.dest.data(),
                         tx.nonce.data(),
                         derived_commitment.data());
```
`wallet/walletd/src/wallet_rpc_bridge.cpp:155-158`:
```cpp
        if (!expected_mc.empty() && expected_mc != derived_mc)
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "BRIDGE_PREVIEW_MISMATCH: the lock's mint_commitment changed since review — re-review before locking");
```
In the same handler (`:96-131`), `a_lock` comes from `req.params[0]`, `change_owner` from `req.params[5]`, and `fee`/inputs from `plan_bridge_lock` at the current tip and base fee (`wallet_bridge_plan.cpp:24-53`). None of these is compared with the preview.

By contrast, the recovery-sweep approval binds the full digest: `review_terms(tx, digest, tip)` hashes `w.digest(tx)` plus slots, amounts and commitments, and `sign_recovery_leaf` refuses any mismatch (`core/src/recovery_sign.cpp:20-34,187-189`). So the codebase already uses the full-digest pattern elsewhere.

## Reproduction

None (no build tools in this container). Tests that would confirm it:
1. walletd unit test: `bridgelock(a_lock=X, preview=true)` → M. Then `bridgelock(a_lock=2X, change_to=<foreign address>, expected_mint_commitment=M)` at the same tip. Expected under the property: `BRIDGE_PREVIEW_MISMATCH`. Predicted actual: the lock is signed.
2. Mock `get_base_fee` to return b at preview and 10b at lock. Expected under the property: refusal. Predicted actual: signed with a higher `fee_max`.
3. `buildtx` at tip T, mine one block, `send expected_txid=<preview>`. Predicted actual: signed with `expiry_height = T+1+2016`.

## Recommendations

- Bridge: pin a full-digest preview ID, as `send` does. Return `txidPreview = w.digest(tx)` from `bridgelock preview=true`, accept `expected_txid`, and compare after `plan_bridge_lock`. Keep `expected_mint_commitment` as an extra check.
- Payment: either include expiry in the pin (return the preview tip and re-plan at that expiry, refusing if `tip + 1 > pinned expiry − margin`), or narrow the sub-property and documentation to say expiry is deliberately unpinned. In both cases, make `TX_PREVIEW_MISMATCH` help text match what is actually pinned.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
