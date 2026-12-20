# Signed transaction wires (with WOTS+ signatures) are written to durable storage in cleartext before broadcast, which the wallet spec forbids

**Severity**: Low
**Impact**: A WOTS+ signature that may never be broadcast (the node refused it, or was unreachable) stays in a cleartext file in the data directory, and is also copied into the handoff package. That is the "withheld signature" an attacker needs: if any later failure lets the same leaf sign a second digest, the attacker can combine the two and forge spends from the address.
**Validation Status**: Plausible
**Location**: `wallet/walletd/src/wallet_spend.cpp` (`PreparedSpend::broadcast`), `wallet/walletd/src/wallet_replay.cpp` (`persist_wire`, `load_pending_wires`), `wallet/walletd/src/handoff_replay.cpp` (`collect_handoff_wires`), `wallet/walletd/src/handoff_activation.cpp` (`materialize`)
**Found by agent:** sub-property-auditor, batch = security-properties.md line 20 (Bind-once signer enforces one leaf, one message)
**Violates security property:** `security-properties.md#bind-once-signer-enforces-one-leaf-one-message/signatures-are-never-stored-or-leaked-outside-the-release-path`
**In scope of audit?** Yes

## Description
Wallet spec, §Binding map "Binding operation" (`#ws-bindings-retained-sigs-not-stored`): "Signatures σ MUST NOT be written to durable storage; they are regenerated on demand from the seed and bound dig." The header that implements the signer says the same thing (`wallet/core/include/specie/wallet/binding.h:6`: "Signing is deterministic, so signatures are never stored; they are regenerated on demand").

walletd breaks this rule. After every ordinary, consolidation, sweep or bridge-lock signature, `PreparedSpend::broadcast` serializes the signed transaction, which includes every input's 7192-byte XMSS signature. It writes the result to `<datadir>/pending/<txid>.wire` with `atomic_write` (cleartext, mode 0600, not sealed by the at-rest key), and only then calls `chain->broadcast`. If the broadcast fails or the node drops the transaction, the file stays on disk. `rebroadcast` reloads and re-sends these files. On planned handoff, `collect_handoff_wires` copies them into the staged package, and `materialize` writes them back out as cleartext `.wire` files in the receiver's `pending/` directory.

## Attack Scenario and Steps
This is not a stand-alone leaf reuse. It keeps alive the exact artifact that the spec's withheld-signature analysis (`#ws-withheld-signatures-bounded-race`) treats as dangerous, and keeps it in a form the spec says must not exist:
1. The wallet signs payment P at leaf L of address A. `persist_wire` writes `pending/<txid>.wire`, and the broadcast fails (node offline, or an adversarial node returns an error). The signature has never been public.
2. The file is copied out of the wallet's control in a way the threat model allows: an old disk or snapshot of the data directory, a backup taken by a user-level tool, or the data directory sitting in a synced folder. The adversary can "supply a stale or altered backup or snapshot", and the property also covers restoring an older backup.
3. Later, a second failure lets leaf L sign a different digest. Examples: a Tier-2 restore whose fence does not cover L, or a bug in any other part of the next-leaf argument. The adversary pairs the captured signature with the new one and recovers enough WOTS+ chain values to forge.

**Attack Requirements and Assumptions:**
- Reading the `.wire` file requires the wallet user's file permissions, a copy of the data directory, or the sealed handoff package plus its key. The threat model does not let the adversary read private files directly, so the realistic exposure is through copies and backups of the data directory.
- Exploitation needs a second, independent failure that re-signs leaf L. On its own, this finding makes such a failure worse; it does not cause one.

## Impact on Users
It defeats the defense-in-depth the spec intends: that a σ which was never broadcast exists nowhere except, briefly, in signer memory. With this file on disk, an unbroadcast signature survives crashes, restarts, handoff and copies of the directory. Any later leaf-reuse bug then becomes a forgery without the adversary having to watch the mempool. Users who sync or back up their data directory are most exposed.

## Technical Details / Code Analysis
`wallet/walletd/src/wallet_spend.cpp:197-211`:
```cpp
PreparedSpend::PreparedSpend(WalletContext& w, SignedTx tx) : wallet_(w), signed_tx_(std::move(tx)) {
  if (w.serialize_signed)
    wire_ = w.serialize_signed(signed_tx_);          // signed wire: includes every input's sigma
}

bool PreparedSpend::broadcast() const {
  if (!wire_)
    return false;
  if (!wallet_.signer || !wallet_.signer->recovery_destination())
    persist_wire(wallet_, HexStr(txid()), *wire_);   // durable, BEFORE broadcast
  wallet_.chain->broadcast(*wire_);                  // may throw; file remains
  ...
```
`wallet/walletd/src/wallet_replay.cpp:25-35`:
```cpp
static std::string pending_path(const WalletContext& w, const std::string& txid_hex) {
  return (sfs::path(w.pending_dir) / (txid_hex + ".wire")).string();
}
void persist_wire(const WalletContext& w, const std::string& txid_hex, const std::vector<uint8_t>& wire) {
  ...
  specie::wallet::atomic_write(pending_path(w, txid_hex), wire);   // no at-rest sealing
}
```
`wallet/walletd/src/main.cpp:349` sets `ctx.pending_dir = <datadir>/pending`. Handoff: `wallet/walletd/src/handoff_replay.cpp:114-133` reads every `.wire` into `state.cached_wires`, and `wallet/walletd/src/handoff_activation.cpp:152-153` writes them back out with `persist_wire` on the receiver.

The wires are not needed for safety. `reconstruct_wire` (`wallet_replay.cpp`) can rebuild the identical signed transaction from the binding's replay blob and `resign()` whenever input slots are recorded. The `.wire` cache covers only bindings without input slots (`handoff_replay.cpp:134-137`).

## Reproduction
None (no build environment). To confirm: run walletd on regtest with the node stopped just before `send`, so `broadcast` throws. Then list `<datadir>/pending/`: a cleartext `.wire` file is present. Decoding it with `check_replay_wire` (as `replay_payments` does) gives `signatures_valid == true`, which shows it holds the input signatures. A unit-level variant: point `WalletContext::chain` at a client whose `broadcast` throws, call `PreparedSpend::sign(...).broadcast()`, and assert that the `pending/` directory is empty. The assertion fails today.

## Recommendations
Stop persisting signed wires. Store only the unsigned intent (already in the binding's replay blob, plus input slots) and regenerate σ with `resign` when re-emitting. If a cache is still needed for slot-less legacy bindings, store the unsigned transaction and sign at release time. At minimum, seal the file with the at-rest key, write it only after a successful broadcast, and delete it once the transaction is buried. Remove `cached_wires` from the handoff package in favor of replay intents.

## Validation Information
