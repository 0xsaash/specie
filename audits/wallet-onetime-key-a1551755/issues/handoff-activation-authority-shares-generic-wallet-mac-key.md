# Handoff activation authority is MAC'd with the generic wallet-file MAC key, not a dedicated transfer key

**Severity**: Info
**Impact**: No forgery is possible today. The only thing that stops another seed-keyed record from being accepted as an activation authority is that every MAC'd wallet record starts with a different hard-coded 8-byte magic. That convention is not enforced anywhere, so one new record type that breaks it would let a non-retired source mint activation authority and put two active signers on one seed.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/handoff_retirement.cpp:14-59`; `wallet/core/src/wallet_mac.cpp:24-60`; `wallet/walletd/src/handoff_activation.cpp:177-189`; `wallet/walletd/src/installation_storage.cpp:44-66`
**Found by agent:** sub-property-auditor, batch = `security-properties.md` line 87 (Planned handoff moves signing authority without overlap / Handoff authentication keys are domain-separated)
**Violates security property:** `security-properties.md#planned-handoff-moves-signing-authority-without-overlap/handoff-authentication-keys-are-domain-separated` (line 87)
**In scope of audit?** Yes

## Description

The design paper (`#bx-handoff-epoch-keys`) says transfers are authenticated under a dedicated key, `K_xfer = KDF(s, "HANDOFF")`, that is disjoint from the passive-backup key, and that the transfer carries an explicit activation tag. Sub-property line 87 asks for the activation key to be derived "under a domain distinct from passive-backup and other keys".

The code does keep the activation authority separate from the passive backup, because the vault uses `derive_vault_key` (`DOM_VLT`, `bip39[32:64]`). It does **not** give activation its own key, though. The authority is

```
authority = "SPCHNDAU" || fingerprint || net || account || source || destination || transfer_id || MAC
```

and the MAC is `crypto_auth` (HMAC-SHA512-256) under the one wallet-file MAC key, `sha256("SPCHWMAC" || seed(account,0,0))`. The same key MACs every other seed-keyed record:
- `bindings.dat` (`SPCBINDE`), `keys/highwater` (`SPCHWTR1`), the keychain and tree files (`SPCKEYCH`, `SPCTREEF`), and the recovery journal head (`SPCRECHD`);
- `used.dat` and paid invoices (`SPCUSED1`, `SPCINVP1`), the history file (`SPCHIST1`), whose body contains counterparty strings;
- every recovery and freshness marker (`SPCRCVR2`, `SPCVSYN2`, `SPCFENC2`, `SPCFRSH2`, `SPCVFRS2`, `SPCCRTD1`) and the range record (`SPCRNGE2`);
- the receiver handoff request (`SPCHNDRQ`);
- the vault replica file-name tag (`SPCVFILE`).

For account 0 the key is also the same as the installation key (`installation_seed` derives account 0), so it covers the installation record (`SPCINST2`), the device ticket (`SPCDEVC1`) and the record index (`SPCINDX1`) too.

The staged package uses the shared seal key (`"SPCTREEK"`), the same key that encrypts tree files and `bindings.dat`. Its type is separated only by the AAD magic (`SPCHNDST` / `SPCHNDRS`).

Today the domain separation is a convention. Each writer starts its MAC'd bytes with a distinct constant 8-byte magic, and `verify_handoff_authority` demands an exact-length body starting with `SPCHNDAU`. I checked every `wallet_mac_append` / `marker_frame_write` / `write_record` call site in `wallet/core/src` and `wallet/walletd/src`. Each one begins its message with a compile-time constant, and none of those constants is `SPCHNDAU`. So no current record or RPC is a MAC oracle for an activation authority. Nothing enforces the convention: there is no registry, no type-tagged key derivation, and no check that a magic is unique. The paper's own security argument (`#bx-prop-handoff`) assumes a key that is disjoint by construction.

## Attack Scenario and Steps

I have no concrete attack on the current code. This is a verification gap and a design divergence. Here is the failure that the missing key separation leaves open:

1. A future change adds a MAC'd record whose authenticated bytes can begin with caller-influenced data. One example would be a marker whose magic is built from input, as `write_network_marker` already builds its magic by rewriting byte 7. Another would be a record whose MAC covers a payload without its magic.
2. An attacker with local API access (for example, a delegated or observer credential, or an RPC that persists caller-chosen bytes) gets the source wallet to MAC a body equal to `SPCHNDAU || fp || net || account || source || destination || id`, where `id = SHA-256(stage)` for a stage the source has written but **not** retired.
3. `activate_handoff` on the receiver accepts that authority (`handoff_activation.cpp:186-189`). The receiver becomes `Activated` while the source is still `Assigned`/`Activated`. Two installations are then active for the seed, and both select leaves from the same transferred cursors, which reuses WOTS+ leaves.

**Attack Requirements and Assumptions:**
- A future code change must break the magic-prefix convention. Shipped code has no such record.
- The attacker must be able to cause the source to MAC chosen bytes. A seed holder running non-shipped code can always mint the MAC, and that case is out of the threat model.

## Impact on Users

None at present. The risk is fragility: the separation of the one record that grants signing authority depends on an unwritten invariant shared by about 20 record types. A dedicated `K_xfer` would make the activation authority unforgeable from any other wallet file, no matter how other record formats change.

## Technical Details / Code Analysis

`wallet/walletd/src/handoff_retirement.cpp:14-39`:
```cpp
std::vector<uint8_t> authority_body(const VaultScope& scope, const std::string& source,
                                    const std::string& destination, const std::string& id) {
  constexpr std::array<uint8_t, 8> domain{'S', 'P', 'C', 'H', 'N', 'D', 'A', 'U'};
  std::vector<uint8_t> body;
  VectorWriter(body, 0, domain, scope.fingerprint, uint8_t(scope.network), scope.account, source, destination, id);
  return body;
}
...
  auto expected = authority_body(scope, source, destination, id);
  if (authority.size() != expected.size() + WALLET_MAC_LEN)
    return false;
  auto record = authority;
  return wallet_mac_verify_strip(record, seed_for) && record == expected;
```

`wallet/core/src/wallet_mac.cpp:24-49`: one `MAC_DOMAIN` ("SPCHWMAC") serves every caller.
```cpp
constexpr Domain MAC_DOMAIN{'S', 'P', 'C', 'H', 'W', 'M', 'A', 'C'};
constexpr Domain SEAL_DOMAIN{'S', 'P', 'C', 'T', 'R', 'E', 'E', 'K'};
...
void wallet_mac_append(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for) {
  const auto key = derive_record_key(MAC_DOMAIN, seed_for);
  ...crypto_auth(mac, body.data(), body.size(), key.data());
```

`wallet/walletd/src/handoff_retirement.cpp:41-59`: `redeliver_retired_handoff` is the only producer of `SPCHNDAU`. It runs only after `retired_handoff_source` finds a `Retired` record that pins (destination, id) (`installation.cpp:71-90`). This is the property that the shared key makes depend on all other writers behaving.

`wallet/walletd/src/handoff_request.cpp:31-46` MACs the receiver request under the same account key, with the `SPCHNDRQ` prefix and a different length. `wallet/walletd/src/wallet_payments.cpp:35-47` MACs `SPCHIST1 || <tab-separated text including counterparty>`. That is safe only because its constant prefix comes first.

## Reproduction

None. This is a static finding. To confirm the current state, run `grep -rn "wallet_mac_append\|marker_frame_write\|write_record(" wallet/core/src wallet/walletd/src` and check that every MAC'd message starts with a distinct compile-time constant other than `SPCHNDAU`. A regression test could enumerate all known magics and assert that they are unique.

## Recommendations

Derive a dedicated transfer key, for example `derive_record_key("SPCHNDXF", seed_for)` or a KDF over the BIP39 seed with a `"HANDOFF"` label as the paper describes. Use it only for `authority_body` (and, if wanted, for the stage AEAD). Otherwise, document the magic-prefix invariant in `wallet_mac.h` and add a unit test that asserts every MAC'd record magic is unique.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
