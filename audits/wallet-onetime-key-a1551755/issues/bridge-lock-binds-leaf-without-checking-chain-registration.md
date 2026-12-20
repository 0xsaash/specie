# `bridgelock` binds and signs without checking that `chain_id` is registered, so a mistyped or unregistered chain burns a leaf and freezes the inputs until expiry

**Severity**: Info
**Impact**: A bridge lock to a `chain_id` with no registry entry is durably bound, signed and then rejected by every node (`BridgeLockUnregisteredChain`). One ordinary leaf at the first input's address is spent on a transaction that can never confirm, and the inputs stay frozen for about `EXPIRY_DELTA + 128` blocks. The node already exposes `getbridgeregistration`, but the wallet never calls it, contrary to the spec's SHOULD.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_rpc_bridge.cpp:79-136` (`bridgelock`: `parse_word` for `chain_id`/`dest`, then `plan_bridge_lock` and `PreparedSpend::sign`); `wallet/walletd/src/wallet_bridge_plan.cpp` (`plan_bridge_lock`, no registry query); `node/src/rpc/node_rpc.cpp:1440-1474` (`getbridgeregistration`); `wallet/ui/src/screens/Bridge.tsx:31-51` (client-side checks: uint32 chain id, canonical hex dest only)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 139 ("Payment destinations are validated before binding")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/funds-are-paid-only-to-addresses-the-wallet-controls-and-will-find/payment-destinations-are-validated-before-binding` ("every … bridge … destination is … validated before binding")
**In scope of audit?** Yes. Bridge-lock construction and transaction construction are in scope. The consequence is a wasted leaf and frozen inputs, not leaf reuse.

## Description
Wallet spec §Bridge-lock construction item 1 (`specie-wallet-spec.tex:697-702`, `#ws-bridgelock-*`) says: "Where connected to a node, the wallet SHOULD verify that chain_id is registered before signing." Consensus rejects a version-2 lock to an unregistered chain (`BridgeLockUnregisteredChain`, data-structures spec bridge-lock rule (i)).

`bridgelock` checks only that `chain_id` and `dest` are 96-hex canonical Words and that `mint_selector < p` (`wallet_rpc_bridge.cpp:79-115`). It then plans and signs through `PreparedSpend::sign(…, SpendKind::BridgeLock, …)`. Nothing queries the node's registry, although `getbridgeregistration` exists and returns `registered`. The UI checks only the format: `inU32(chainId) && inFieldPrime(mintSelector) && isHex96(dest) && isCanonicalWordHex(dest)` (`Bridge.tsx:51`).

`dest` is a raw 48-byte Word on the destination chain with no checksum. The spec defines no checksummed encoding for it, so the sub-property's "checksum / HRP" wording cannot apply to `dest`. This issue concerns only the chain registration check, which the spec does ask for.

## Attack Scenario and Steps
1. The user mistypes the destination chain id in the Bridge screen, or a stale integration uses a chain id that has been deregistered or not yet registered. `preview` succeeds, because it never consults the registry. The user confirms.
2. `PreparedSpend::sign` reserves the first input address's next leaf (`bind_inputs`, durable), records the inputs in `used_coins`, signs and persists the wire.
3. `broadcast` is rejected by the node with `BridgeLockUnregisteredChain`. The RPC returns "broadcast rejected".
4. The leaf is permanently used. The inputs are refused for every other spend (`COIN_FROZEN`) until `release_expired_freezes` frees them at `expiry + EXPIRY_RELEASE_MARGIN_BLOCKS`.

**Attack Requirements and Assumptions:**
- User mistake or stale configuration. A lying node could also answer `getbridgeregistration` falsely, but the check is still valuable against honest mistakes. It is a SHOULD.
- No funds are lost: the lock never confirms, and the inputs come back after expiry.

## Impact on Users
One wasted ordinary leaf and about two weeks of frozen inputs per mistaken lock. If the registry entry appears before expiry and the persisted wire is rebroadcast, the lock could still confirm later, against a chain the user may not have meant.

## Technical Details / Code Analysis
- `wallet/walletd/src/wallet_rpc_bridge.cpp:109-115`: `br.chain_id = parse_word(...)`, `mint_selector` range check, `br.dest = parse_word(...)`. `parse_word` checks only the hex length, hex digits and `canonical_word`.
- `:136-170`: `plan_bridge_lock` → optional preview → `PreparedSpend::sign` → `prepared.broadcast()`. A rejection throws `RPC_TRANSACTION_REJECTED` after binding.
- `node/src/rpc/node_rpc.cpp:1440-1474`: `getbridgeregistration(chain_id)` returns `registered`.
- `wallet/walletd/src/wallet_spend.cpp` `on_reserved`: inputs are inserted into `used_coins` and persisted before signing.

## Reproduction
None (no build). Regtest: call `bridgelock 2000000 <unregistered chain_id hex> 0 <canonical dest>`. Expect the broadcast to be rejected. Then `listpending` or the binding count shows the leaf consumed, and a later `send` that selects the same coins returns `COIN_FROZEN` until expiry plus the margin.

## Recommendations
Before `PreparedSpend::sign` (and in `preview`), call the node's `getbridgeregistration` and refuse with `BRIDGE_CHAIN_UNREGISTERED` when `registered` is false or the node cannot answer. Show the registration result in the preview, so the user confirms a registered chain.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
