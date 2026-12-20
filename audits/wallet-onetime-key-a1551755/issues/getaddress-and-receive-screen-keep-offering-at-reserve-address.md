# `getaddress` and the desktop Receive screen keep offering a receive address after it has entered its end-of-life reserve

**Severity**: Info
**Impact**: After the active receive address has entered its end-of-life band, the desktop Receive screen still shows it with a Copy button, and `getaddress` still returns it as "the active receiving address". Payments made to it land at an address whose remaining leaves are reserved for sweeps, and each such coin uses up end-of-life reserve capacity.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_receive.cpp:108-139` (`getaddress`), `wallet/core/src/key_manager.cpp:117-120` (`active_receive_at_reserve`), `wallet/ui/src/screens/Receive.tsx:16,21,100-121`, `wallet/ui/src/screens/Receive.test.tsx:29-40`; also `wallet/walletd/src/wallet_rpc_session.cpp:73`, `wallet/walletd/src/wallet_rpc_setup.cpp:166,291` (unlock, create and restore responses return `active_root()` without rotation)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 135 (label D: "Address retirement keeps an end-of-life reserve")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/retired-and-exhausted-addresses-keep-a-spend-path/address-retirement-keeps-an-end-of-life-reserve` ("an address stops being offered for receipts while at least the reserve of unused leaves remains")
**In scope of audit?** Yes, but borderline. walletd's `getaddress` is in scope. The Receive screen is UI, which the audit covers only where it reaches signing or keys. It is included here because it is the desktop path that hands the address to payers.

## Description
`wr:exhaust` item 1 (`#ws-wr-exhaust`) requires the wallet to "Stop handing out an address for new receipts while a reserve of at least R unused leaves remains." walletd retires the receive address lazily, inside `KeyManager::active_receive_address`, which only `getnewaddress`, `rotateaddress` and `createinvoice` call (through `receive_address`, `wallet_rpc_receive.cpp:25-50`).

Other paths return `w.km->active_root()` without that check:
- `getaddress` (`wallet_rpc_receive.cpp:131-137`) returns the active root as "the active receiving address", plus `at_reserve: true` when the cursor is at or past `SWEEP_LEAF_BEGIN`. The help text says it "leaves the active address index unchanged".
- `walletunlock`, `createwallet` and `importmnemonic` return `address = active_root()` (`wallet_rpc_session.cpp:73`, `wallet_rpc_setup.cpp:166,291`).

The desktop Receive screen loads its address with `getaddress` (`Receive.tsx:16`). When `at_reserve` is true it shows a warning and hides the QR code, but still displays the address text with a Copy button (`Receive.tsx:100-121`). A unit test asserts that the Copy button stays (`Receive.test.tsx:29-40`, "keeps the reserve address visible when rotation is refused"). Rotation is offered only through the "New address" button.

A previous run (`runs/sub-properties/2026-12-20-signed-content-retired-paths-destinations-coin-selection.md`, Out-of-batch findings) noted this and did not file it, because agents use `getnewaddress`. The desktop UI does not.

## Attack Scenario and Steps
Not an attack, but a hazard the rule is meant to prevent:
1. The active receive address `X` reaches `SWEEP_LEAF_BEGIN`, for example after the payment that signs leaf 48,127.
2. The user opens Receive → Receiving address. The screen shows `X` with Copy and a warning sentence. The user copies `X` and gives it to a payer, or an integration calls `getaddress` and ignores `at_reserve`.
3. Coins arrive at `X`. They can now leave only through `sweepowner` (CLI only; the desktop UI has no sweep action), one end-of-life leaf per sweep of up to 32 coins.

**Attack Requirements and Assumptions:**
- No attacker is needed. A third party who wants to spend the reserve can already pay a published address. This finding only means the wallet keeps publishing it.

## Impact on Users
Each new receipt at an at-reserve address consumes end-of-life reserve capacity that `wr:exhaust` sizes for coins already there. Desktop-only users cannot move such coins without the CLI. Combined with the filed reserve-consumption issues, this widens the set of coins that end up at retired addresses. No key is reused.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_rpc_receive.cpp:127-137`:
```cpp
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        if (!w.km->has_root(w.km->active_index()))
          throw JSONRPCError(RPC_INVALID_REQUEST, "no active address; run keygen");
        const OwnerRoot owner = w.km->active_root();
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
        r.pushKV("address_index", int64_t(w.km->active_index()));
        r.pushKV("owner_root_hex", HexStr(owner));
        r.pushKV("at_reserve", w.km->active_receive_at_reserve());
```
`wallet/ui/src/screens/Receive.tsx:100-121`:
```tsx
          <p className="notice" style={{ marginBottom: 18 }}>
            {current?.at_reserve
              ? "This address has reached its signing-key reserve. Choose New address for future payments."
              : <>You can receive multiple payments at this address. ...</>}
          </p>
          ...
              <div className="hash" style={{ margin: "8px 0" }}>{current?.address ?? "—"}</div>
              ...
              {current && <Copy text={current.address} />}
          ...
              {current && !current.at_reserve && <Qr value={current.address} size={188} />}
```
`at_reserve` itself is computed from the tree cursor only (`key_manager.cpp:117-120`), so it can also read false while the effective next leaf is already in the reserve (filed as `address-reserve-checks-use-tree-cursor-not-effective-next-leaf`).

## Reproduction
None (no build environment). The existing UI unit test `Receive.test.tsx` "keeps the reserve address visible when rotation is refused" already shows the Copy button on an `at_reserve` address. For walletd: fence the active receive tree to `SWEEP_LEAF_BEGIN`, call `getaddress`, and observe the same address with `at_reserve: true`. `getnewaddress` instead returns the next index.

## Recommendations
- Have `getaddress` rotate (or refuse and point at `getnewaddress`) when the active address is at its reserve, instead of returning it as the receiving address.
- In the Receive screen, hide the address text and Copy button when `at_reserve` is true (as is already done for the QR code), and call `rotateaddress` automatically or require it.
- Return no receive address from `walletunlock`, `createwallet` and `importmnemonic`, or return it only after the same rotation check.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
