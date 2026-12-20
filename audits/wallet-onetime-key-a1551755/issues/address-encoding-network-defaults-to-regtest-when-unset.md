# walletd encodes receive addresses under a default network (regtest) when `--chain` is unset, and `hrp_for` falls back to the mainnet prefix for an unknown value

**Severity**: Info
**Impact**: A daemon started without `--chain` shows, records and exports `rspc1…` receive and invoice addresses with no check that the node is a regtest node, and the encoder silently maps any out-of-range `Network` value to `spc`. This is the "default to some prefix" behavior that the sub-property forbids. No funds are lost today: every strict decoder rejects the wrong prefix, owners do not depend on the network, and signing is refused on a node of another network.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/main.cpp:88,114,136-143` (default `Network::Regtest`, `--chain` optional); `wallet/walletd/src/wallet_rpc.hpp:48` (`WalletContext::net` defaults to Regtest); `wallet/core/src/address.cpp:87-97` (`hrp_for` fallback `"spc"`), `:117-120` (`encode_address`); `wallet/walletd/src/wallet_rpc_receive.cpp:108-139` (`getaddress`), `:141-168` (`getnewaddress`), `:199-240` (`createinvoice`), `:26-46` (`receive_address`: `require_wallet_network` only inside the rotation callback); `wallet/walletd/src/wallet_rpc_setup.cpp:166,291` (`createwallet` / `importmnemonic` return an address); `wallet/walletd/src/wallet_rpc_session.cpp:73,225` (`walletunlock` address, `exportwatchonly` network); `wallet/core/include/specie/wallet/keychain_manifest.h:33` (manifest `net` defaults to Regtest); `wallet/indexer/src/main.cpp:35-41` (indexer maps any unknown `--chain` string to Regtest)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 141 (label A: "Address encoding is bound to the active network")
**Violates security property:** `security-properties.md#no-operation-strands-funds-the-user-controls/funds-are-paid-only-to-addresses-the-wallet-controls-and-will-find/address-encoding-is-bound-to-the-active-network` ("every encoder that shows, records or exports a receive or change address requires an explicit, known network and fails on an unknown or unset one rather than defaulting to some prefix")
**In scope of audit?** Yes, as a hint-quality deviation from the sub-property. The fund-loss consequence the sub-property guards against is not reachable with current code (see Impact on Users).

## Description

The sub-property needs two things from address encoding: (1) the network is explicit and known, and (2) an unknown or unset network makes encoding fail rather than pick a prefix. The code meets neither as written.

1. **Unset network becomes regtest.** `specie-walletd` initializes `net = Network::Regtest` (`main.cpp:88`) and only overrides it when `--chain=` is given (`main.cpp:136-143`). `--help` documents "network (default regtest)". `WalletContext::net` has the same default (`wallet_rpc.hpp:48`). Every encoder in walletd reads `w.net`, so a daemon started without `--chain` encodes all addresses with `rspc`.

2. **No network check before showing a receive address.** `getaddress`, `getnewaddress`, `createinvoice`, `createwallet`, `importmnemonic` and `walletunlock` encode and return the active receive address without calling `require_wallet_network`. In `receive_address` that check sits only inside the `require_receipt` callback, which runs only when the address rotates (`wallet_rpc_receive.cpp:26-46`). So a daemon with the default network, pointed at a mainnet or testnet node, hands out `rspc1…` addresses and `specie:rspc1…` invoice URIs. The node-network check runs only when the wallet scans, rotates or signs (`wallet_scan.cpp:66`, `wallet_spend.cpp:42`).

3. **Unknown enum value maps to mainnet.** `hrp_for` has a trailing `return "spc";` after a switch over the three enumerators (`address.cpp:87-97`). `encode_address` and `decode_address` both use it. Current producers of `Network` values are `ParseNet` (refuses unknown strings), `u8_to_net` (refuses unknown bytes) and in-code constants, so no current path reaches the fallback. A future caller that casts an unchecked byte, or a new enumerator added without a switch arm, would silently encode under `spc` instead of failing.

4. **Sibling defaults.** `KeychainManifest::net` defaults to `Regtest` (`keychain_manifest.h:33`). Every writer sets it, and the reader refuses a mismatch with `w.net` (`wallet_unlock.cpp:242`), so this is latent. The explorer indexer's `parse_net` maps any unrecognized `--chain` string, for example a typo such as `mainet`, to Regtest (`indexer/src/main.cpp:35-41`). It does not fail, unlike walletd's `ParseNet`. The indexer is out of scope except as a chain-data source, so this is noted only.

## Attack Scenario and Steps

This is a configuration hazard, not an adversary-driven attack:
1. An operator starts `specie-walletd --datadir=/srv/w --node-endpoint=…` against a mainnet node and forgets `--chain=main`. The Tauri shell does not launch walletd, so whoever starts the daemon must pass the flag.
2. `createwallet` or `importmnemonic` succeeds. The network reservation records the seed as regtest for this OS-user installation.
3. `getnewaddress` / `createinvoice` return `rspc1…` and `specie:rspc1…?amount=…`, and the operator publishes them.
4. A payer on mainnet using Specie's `decode_address(Mainnet, …)` gets `INVALID_ADDRESS` and pays nothing. The first `send`, scan or rotation on the daemon throws `NODE_CHAIN_MISMATCH`.

**Attack Requirements and Assumptions:**
- Operator omits `--chain`. No adversary capability is needed.
- Payers use strict decoders. A payer tool that ignored the HRP would pay the same owner on its own chain. Owners are network-independent, so a correctly configured wallet with the same seed would still find that payment.

## Impact on Users

No funds are lost or stranded with current code. The prefix mismatch makes payers' wallets refuse the address, signing on a mismatched node is refused, and a misdirected payment through a lenient decoder still lands at an owner of the same seed. The effects are confusion and a wasted setup: a regtest-reserved seed on that OS-user installation, plus addresses that must be re-issued. The sub-property's stronger guarantee, that an encoder fails on an unset or unknown network, does not hold. Nothing at the encoder layer protects a future caller.

The default also selects regtest policy for everything else in the daemon: demo-seed boot allowed without a flag, `--seed-hex`/`--passphrase` on argv, a peer floor of 0, and coinbase maturity 8. Those are guarded by the node-network check at signing time, and the demo-seed and test-switch hazards are filed separately (`demo-seed-escape-hatch-reachable-on-mainnet`, `test-switches-honored-on-testnet-cleartext-tree-cache-and-weak-kdf`).

## Technical Details / Code Analysis

`wallet/core/src/address.cpp:87-97`:
```cpp
const char* hrp_for(Network net) {
  switch (net) {
  case Network::Mainnet:
    return "spc";
  case Network::Testnet:
    return "tspc";
  case Network::Regtest:
    return "rspc";
  }
  return "spc";
}
```

`wallet/walletd/src/main.cpp:88` and `:136-143`:
```cpp
  specie::wallet::Network net = specie::wallet::Network::Regtest;
  ...
    if (a.rfind("--chain=", 0) == 0) {
      auto n = ParseNet(val("--chain="));
      if (!n) {
        Log("unknown --chain (expected mainnet / testnet / regtest)");
        return 1;
      }
      net = *n;
```

`wallet/walletd/src/wallet_rpc_receive.cpp:26-46` (network check only on rotation) and `:155-163` (`getnewaddress`):
```cpp
static OwnerRoot receive_address(WalletContext& w, bool request_rotation = false) {
  ...
  auto require_receipt = [&] {
    if (!w.chain || !w.tracker || !w.chain->node_network_synced())
      throw ...;
    require_wallet_network(w);
    ...
  };
  const auto previous = w.km->active_index();
  const auto owner = w.km->active_receive_address(require_receipt, request_rotation);
  ...
}
...
        require_keys(w);
        const OwnerRoot owner = receive_address(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("address", encode_address(w.net, owner));
```

`wallet/indexer/src/main.cpp:35-41`:
```cpp
static wallet::Network parse_net(const std::string& s) {
  if (s == "main" || s == "mainnet")
    return wallet::Network::Mainnet;
  if (s == "test" || s == "testnet")
    return wallet::Network::Testnet;
  return wallet::Network::Regtest;
}
```

## Reproduction

None (no toolchain in this environment). To confirm:
- Unit test: `encode_address(static_cast<Network>(3), owner)` currently returns an `spc1…` string. The sub-property requires a throw.
- End to end: `specie-walletd --datadir=/tmp/x --passphrase-file=…` (no `--chain`) against a mainnet node, then `specie-wallet-cli getnewaddress` and `createinvoice 100000`. Both return `rspc1…` with no error, while `send` returns `NODE_CHAIN_MISMATCH`.

## Recommendations

- Make `--chain` mandatory for `specie-walletd`, or treat "unset" as its own state that refuses wallet creation, import, unlock and every address-returning RPC until a network is chosen.
- Replace the `hrp_for` fallback with a throw, or `std::abort`, for an unknown enumerator, and do the same in `node_chain_name` / `NetChain`.
- Call `require_wallet_network` (or a cached node-chain check) before returning a receive address or invoice URI.
- Make the indexer's `parse_net` reject unknown strings as walletd's `ParseNet` does.

## Validation Information
