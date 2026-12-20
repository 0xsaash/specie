# A recovery-only installation still presents the evacuated seed's address as a receiving address (`getaddress`, unlock response, desktop Receive screen with QR)

**Severity**: Info
**Impact**: During or after disaster evacuation, the desktop Receive screen of the recovery wallet shows the lost seed's address with a QR code, a Copy button and "You can receive multiple payments at this address". Payers are invited to fund a seed that is being abandoned because its device was lost. Each such coin can then leave only through another operator-confirmed disaster-band batch, from a finite band and possibly under blind-repeat risk. Any party holding the lost device's signing state can also race for it.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_receive.cpp:25-27` (`receive_address` refuses in recovery-only mode) vs `:108-139` (`getaddress` does not); `wallet/walletd/src/wallet_rpc_session.cpp:71-73` (`walletunlock` returns `active_root()`); `wallet/ui/src/screens/Receive.tsx:16,100-121`; `wallet/ui/src/screens/Settings.tsx:303` (the UI is meant to attach to recovery walletd: it hosts `RecoverySweepPanel`); `wallet/docs/restore-trust-model.md:355`
**Found by agent:** sub-property-auditor, batch = security-properties.md line 136 / 138 ("Late-arriving coins remain spendable", "Change and receive addresses are wallet-owned and discoverable")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/funds-are-paid-only-to-addresses-the-wallet-controls-and-will-find/change-and-receive-addresses-are-wallet-owned-and-discoverable` ("receive addresses are not handed out after retirement"); related `#…/retired-and-exhausted-addresses-keep-a-spend-path/late-arriving-coins-remain-spendable`
**In scope of audit?** Yes, but borderline. walletd's `getaddress` is in scope. The Receive screen is UI, included because it is the path that hands an address to payers. The documented design explicitly allows the recovery wallet to "display its current address", so this is a framing and consistency issue, not a code-level bypass.

## Description
A recovery-only installation (`importmnemonic recovery_destination=…`) exists to evacuate a seed whose ordinary signer was lost. Spec `wr:restore` path 2 and `restore-trust-model.md:355` say it "refuses to issue receiving addresses or invoices", and walletd enforces that in `receive_address`:

```cpp
// wallet/walletd/src/wallet_rpc_receive.cpp:25-27
static OwnerRoot receive_address(WalletContext& w, bool request_rotation = false) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: use the independent receiving wallet for new payments");
```

`getaddress` (`:126-138`) does not call `receive_address` and has no recovery-only check. It returns the seed's `active_root()` with the help text "Display the active receiving address", and `at_reserve` is normally false. `walletunlock` likewise returns `address = active_root()`.

The desktop Receive screen loads its address only through `getaddress`. When `at_reserve` is false, it shows the address with a QR code, a Copy button and the text "You can receive multiple payments at this address" (`Receive.tsx:100-121`). Nothing in the UI checks recovery-only status (`grep recovery_only wallet/ui/src` finds only the fixture and the type). The UI is plainly expected to run against recovery walletd: Settings always renders `RecoverySweepPanel`, which quotes `previewrecoverysweep`.

The documentation permits "display its current address", so walletd's behaviour matches the letter. But the UI turns that display into a receive invitation, and the RPC labels it "the active receiving address". The two are inconsistent with "refuses to issue receiving addresses".

## Attack Scenario and Steps
1. The user's signing laptop is lost or stolen. On a new machine the user opens a recovery-only installation and attaches the desktop UI to it to preview recovery sweeps (Settings → Disaster recovery sweep).
2. The user opens Receive (or a payer asks "where do I send?"). The screen shows the lost seed's address `X` with a QR code and "You can receive multiple payments at this address".
3. The payer pays `X`. The coin lands at a seed whose old device, and possibly its leaked signing state, is outside the user's control. To move it, the operator must run another `previewrecoverysweep` / `reviewrecoverysweep` / `signrecoverysweep` round on the recovery console. That consumes one more disaster-band leaf from the 16,384 available, under `REPEAT` collision risk if the journal coverage is unverified. A thief holding the old device and passphrase can try to spend it first with an ordinary leaf.

**Attack Requirements and Assumptions:**
- This is a user-mistake hazard the wallet is specified to prevent ("refuses to issue receiving addresses"), which is in scope. No attacker capability is needed beyond receiving the payment information.
- The UI must be attached to the recovery walletd. The shipped UI anticipates this (recovery panel in Settings).

## Impact on Users
Fresh funds are directed to a seed being abandoned after a device loss. Recovering them costs extra disaster-band leaves and operator console rounds, and they are exposed to whoever holds the lost device. No leaf reuse by the wallet itself.

## Technical Details / Code Analysis
- `wallet/walletd/src/wallet_rpc_receive.cpp:126-138`: `getaddress` → `require_unlocked`, `has_root(active_index)`, then `encode_address(w.net, w.km->active_root())` and `at_reserve`. There is no `recovery_destination()` check, unlike `receive_address` (`:26-27`), which `getnewaddress`, `rotateaddress` and `createinvoice` use.
- `wallet/walletd/src/wallet_rpc_session.cpp:71-73`: `walletunlock` returns `address`.
- `wallet/ui/src/screens/Receive.tsx:16`: `wallet.getaddress()`. `:102-104`: the reserve or "receive multiple payments" notice. `:111`: Copy. `:120`: QR, shown when `!at_reserve`.
- `wallet/core/src/key_manager.cpp` `adopt_recovered`: sets `active_` to the highest touched receive index, so `getaddress` returns an address that payers have already used.

## Reproduction
None (no build here). Regtest: `importmnemonic recovery_destination=<independent addr>` on a fresh datadir with `--recovery-console`, run `rescan`, then `getaddress`. Expected under the documented role: a refusal, or a response clearly marked as not for receipt. Observed by static reading: the address with no recovery marker. A UI test rendering `Receive` against a transport whose `getaddress` succeeds while `getinfo` reports recovery-only shows the QR.

## Recommendations
In recovery-only mode, make `getaddress` (and the `walletunlock` response) either refuse with `RECOVERY_ONLY` or return the address with an explicit `recovery_only: true` and no "receiving" wording. Hide the Receive screen, or replace it with a warning, when the installation is recovery-only.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
