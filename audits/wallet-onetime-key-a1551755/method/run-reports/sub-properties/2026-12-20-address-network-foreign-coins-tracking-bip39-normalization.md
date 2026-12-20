# Sub-property Audit Run: address network binding, foreign coins, coin tracking, BIP39 normalization

**Batch**: security-properties.md lines 141, 147, 148, 151 (operator-fixed batch of four leaves)

**Items audited**:
- A (Address encoding is bound to the active network): gap found and filed as `address-encoding-network-defaults-to-regtest-when-unset` (Info). walletd defaults an unset `--chain` to regtest and shows `rspc` receive and invoice addresses without a node-network check, and `hrp_for` falls back to `"spc"`. The fund-loss consequence is closed by the strict decoder, network-independent owners and the signing-time network check.
- B (Coins the wallet did not create cannot spoil a signed transaction): the argument closes for includability. Every attacker-coin class is either excluded or refused before binding. The "address keeps enough leaves" clause fails in ways already filed (`planted-twin-group-over-max-inputs-…`, `third-party-twin-groups-consume-…`, `end-of-life-reserve-fixed-at-1024-…`, `payment-change-lands-in-its-own-end-of-life-reserve-…`). There is one new attacker lever on the last of these (see Argument B.5). Nothing new filed.
- C (Incoming-output volume cannot corrupt coin tracking): the argument closes. Coins are kept one per outpoint and matched by authenticated slot, and every tracking failure fails closed before binding. "Bounded resources" holds only economically: memory and time are linear in attacker spend at ≥ about FLOOR per coin, with no hard cap. Not filed.
- D (Mnemonic and passphrase normalization is identical on every path): the argument closes on every write and compare path. The read path (unlock, export, handoff authentication, same-seed compare via `seed_from_blob`) does not canonicalize. That gap is already filed as `sealed-phrase-not-canonicalized-on-unlock-and-export` and is cited here, not re-filed.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Unset network is refused, not defaulted` — gap (walletd default Regtest; filed).
- Inside A: `Unknown Network value makes the encoder fail` — gap, latent. `hrp_for` returns `"spc"`. No current producer reaches it (filed in the same issue).
- Inside A: `Receive-address display is gated on node network agreement` — gap, folded into the same issue. Only rotation, scan and sign check it.
- Inside B: `Attacker coins are excluded until includable (depth, maturity, complete twin group, placement slot)` — holds.
- Inside B: `Selection never takes a coin whose owner can only sign in the end-of-life or disaster band` — gap, already filed (unfiltered pool). A new attacker lever is noted.
- Inside B: `Twin groups never exceed selection capacity` — gap, already filed (`planted-twin-group-over-max-inputs-…`).
- Inside B: `Automatic signing triggered by foreign coins is bounded by the end-of-life reserve` — gap, already filed (`third-party-twin-groups-consume-…`).
- Inside C: `Each on-chain instance is one tracked entry keyed by outpoint` — holds.
- Inside C: `Spends are matched by authenticated placement slot` — holds.
- Inside C: `Tracker failures fail closed rather than misdirect` — holds.
- Inside C: `Tracker resources have a hard bound` — does not hold as a hard bound. It holds economically (linear in attacker spend). Not filed.
- Inside D: `Every phrase hashed on a write path is canonical` — holds.
- Inside D: `Every phrase hashed on a read path is canonical` — gap, filed earlier.
- Inside D: `One wordlist check (exact ASCII) gates every path` — holds. Front ends accept different input sets, but this fails closed.
- Inside D: `BIP39 passphrase is the same on every path` — holds trivially: always `""`. No path accepts a BIP39 passphrase.
- Inside D (adjacent, not the BIP39 passphrase): `At-rest passphrase bytes are the same on every entry path` — does not hold exactly. `--passphrase-file` trims trailing spaces, and RPC, CLI and keychain do not. Out of scope (lockout only, mnemonic recovers).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `security-properties.md` header and lines 120-160; `context/specie/TARGET.md`, `research.md`, `missing.md`.
- code-locations: `address.h/.cpp`, `keychain_manifest`, walletd `main.cpp` network parsing, `wallet_rpc.hpp::net`, `wots_wallet.hpp` encoder, the `coin_tracker` entries (lines 511-534), `tx_builder` (548-550), consolidation (564-565), sweep (567-572), `binding_sign` (239-242), and the `bip39.h/.cpp` entries.
- spec-statements: `#ws-address-decoder-validation`, the seed-network reservation lines 221 and 463, `#ws-…` BIP39 line 39, `#bip39-header-nfkd-comment`, `#bip39-cpp-nfkd-wipe-comment`, and the equal-commitments-by-slot rule (through the existing issues).
- failure-modes: lines 33, 35, 79, 80 and 81 (network defaults, decoder, encoder default, record network default), plus the planted, twin and reserve entries through the existing issues.
- Code read directly: `wallet/core/src/{address,coin_tracker,tx_builder,sweep,consolidation,bip39,keychain_manifest,binding_sign}.cpp`, `coin.h`, `coin_tracker.h`, `consts.h`; walletd `main.cpp`, `wallet_rpc_receive.cpp`, `wallet_rpc_setup.cpp`, `wallet_rpc_sweeps.cpp`, `wallet_payment_plan.cpp`, `wallet_coins.cpp`, `wallet_spend.cpp`, `wallet_unlock.cpp`, `wallet_restore.cpp`, `wallet_disaster_restore.cpp`, `wallet_rpc_handoff.cpp`, `real_chain_client.cpp::get_block`, `wallet_scan.cpp::wallet_network_issue`, `wallet_boot_secrets.cpp`, `wallet_cli.cpp::ReadLine`; UI `Restore.tsx`, `Onboarding.tsx`; node `block_transition.cpp::BuildBlockOps`, `block_commit.cpp` matured-slot count, `ring.hpp`, `ledger.hpp` reject list; indexer `main.cpp::parse_net`.

## Argument summary

### A — Address encoding is bound to the active network

**Claim (strongest reading).** Every function that turns an owner root into an address string that is shown, recorded or exported takes a network that is explicitly configured and known. It fails on an unknown or unset network instead of choosing a prefix. The adversary is operator mistakes (an unset flag), plus any future or legacy code path that produces a `Network` from data.

**Encoders enumerated** (by grep and by reading every hit):
1. `wallet/core/src/address.cpp:117 encode_address(Network, owner)`. This is the only production encoder. Callers: walletd receive (`getaddress`, `getnewaddress`, `rotateaddress`, `createinvoice`), setup (`createwallet`, `importmnemonic`), session (`walletunlock`), balances (`recovery_destination`, `listcoins`), payment (`gethistory` rows), recovery preview and review, disaster restore, handoff preview (`state.scope.network`, which is `w.vault_scope()`, which is `w.net`, `handoff_state.cpp:62`), main.cpp logs, and the indexer.
2. `node/consensus/wots_wallet.hpp:190 encode_address(owner, hrp)` takes an explicit HRP string and has no production wallet caller.
3. Rust `prover/validity/src/wallet_kdf.rs:266` is the reference and conformance generator only.
4. The UI has no encoder. It displays walletd's strings (grep for `hrp|bech32|tspc|rspc` outside fixtures and tests finds only placeholders).

**Where `Network` values come from.** `ParseNet` (`main.cpp:54-62`) refuses unknown strings, and `--chain` with an unknown value exits. `u8_to_net` (`keychain_manifest.cpp:57-67`) refuses unknown bytes. Struct defaults: `main.cpp:88`, `wallet_rpc.hpp:48` and `keychain_manifest.h:33` are all `Regtest`. I found no `static_cast<Network>` in the wallet. Network bytes in other records (vault identity, handoff, ticket) are written from `w.net` and compared, never turned back into a `Network` for encoding.

**Steps and verdicts.**
- A.1 *Known network.* Holds. Every value is one of the three enumerators.
- A.2 *Explicit network.* **Fails.** An omitted `--chain` gives `Regtest`. This is documented in `--help` but is still a default.
- A.3 *Fail on unknown.* **Fails as written.** `hrp_for` returns `"spc"` after the switch (`address.cpp:96`). It is unreachable from current producers.
- A.4 *Decoder side* (anchor for "no fund loss"). `decode_address` builds the HRP from `w.net` and requires `addr` to start with `hrp + '1'`, with a lowercase check and a checksum over the expanded HRP, so a payer's Specie wallet refuses a wrong-prefix address. All ten decode sites pass `w.net`.
- A.5 *Signing is gated.* `require_sign_freshness` → `require_wallet_network` (`wallet_spend.cpp:42`) compares `node_chain_name(w.net)` with the node's reported chain (`wallet_scan.cpp:270-279`). A regtest-default daemon on a mainnet node therefore cannot sign. Scans and rotation are gated the same way.
- A.6 *Owner independence.* `derive_address_seed` has no network input (`wots_wallet.hpp`; `code-locations.md:22`), so an address mis-encoded for another network still names an owner this seed controls.

**Gap → issue.** A.2 and A.3 contradict the sub-property's wording. Address-returning RPCs also do not run the A.5 check. A.4 to A.6 close the fund-loss path, so the issue is filed at Info: `address-encoding-network-defaults-to-regtest-when-unset`.

**Failure-mode cross-check.** FM 80 (encoder default): present (A.2, A.3). FM 35 (network selection defaults to a test network): present, and is the same root cause. FM 79 (lax decoder): does not apply (A.4). FM 81 (record network field default): the manifest default exists, but every writer sets the field and the reader compares it with `w.net`.

**Tests that would settle it.** `encode_address(static_cast<Network>(3), …)` should throw and currently returns `spc1…`. Running walletd without `--chain` against a mainnet node, `getnewaddress` returns `rspc1…` and `send` returns `NODE_CHAIN_MISMATCH`.

### B — Coins the wallet did not create cannot spoil a signed transaction

**Claim.** An attacker can pay dust, uneconomic, immature (coinbase it mined) or colliding-commitment coins to any published or on-chain-visible owner. Such a coin enters a payment, consolidation or sweep that the wallet binds only if two things hold: (i) the resulting transaction is includable at binding time, and (ii) each input address keeps enough unused leaves to sweep the coins that remain there. The adversary is a payer and a miner. Node lies are out of this leaf's scope, and reorgs deeper than D are treated as the spec's assumption.

**Selection entry points.** Payment uses `plan_tx` (`wallet_payment_plan.cpp:120-216`), either automatic (`TxBuilder::build` / `build_autosized`) or coin control (`resolve_selection`). The others are consolidation (`consolidate` → `ConsolidationPlanner::plan`), `sweepowner` (`select_sweep`), the background `sweep_ready_twins`, the recovery quote (`select_sweep`, per the existing issue), and `bridgelock` (selection through `build_bridge_lock`, same pool guards).

**Steps.**
- B.1 *Depth and maturity.* `CoinTracker::spendable(tip)` returns only commitment groups whose every member is spent or `confirmed(tip, D=6)`. For coinbase, `confirmed` uses `max(g_coinbase_maturity, D)` (`coin.h:107-110`). `g_coinbase_maturity` is set from compiled constants (128, or 8 on regtest) (`main.cpp:314-315`) and matches node chainparams. `resolve_selection` re-checks maturity, depth and twin readiness (`TWIN_NOT_READY`). `select_sweep` skips any group with an unconfirmed member. So immature and shallow attacker coins are never selected. **Holds.**
- B.2 *Placement slot.* `guard_complete_inputs` refuses an input without `coin.slot` (`wallet_spend.cpp:80-91`) before `sign_tx`. Slots come from the payload-root-verified block body (`real_chain_client.cpp:314-347`). Coinbase slots come from `matured_slots[vout]`, and the consensus ring has one lane per coinbase output in order (`block_transition.cpp:95-99`, `ring.hpp`). **Holds.**
- B.3 *Twin completeness.* `exclude_pending` drops incomplete groups. `guard_complete_inputs` requires `live_count == count` per commitment. `TxBuilder::build` keeps groups together. Consensus allows equal commitments at distinct slots (`DuplicateNewCommitment` is defined but unused in `ledger.hpp`) and rejects duplicate input slots, so a complete twin group is includable. **Holds**, apart from the over-capacity case: a group larger than the remaining capacity throws instead of being skipped (`tx_builder.cpp:62-66`, `sweep.cpp:76-77`, `consolidation.cpp:62-63`). That case is already filed: `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation`.
- B.4 *Value includability.* Payments need change ≥ FLOOR + security-fee ceiling (`tx_builder.cpp:85-90`), a fee ceiling ≥ `fee_ceiling_for(n_inputs, 2, base_fee)` (`wallet_payment_plan.cpp:162-170`), and A_MAX capacity. `build_autosized` converges, because input count is monotone in fee and capped at MAX_INPUTS. Uneconomic coins may be taken in a payment (largest-first, no marginal-value test), but the fee ceiling covers them, so the result is still includable. It only costs the user fee. Sweeps drop groups not worth their marginal fee (`sweep.cpp:82-85`). Consolidation carries forward a batch whose sum is below fee + FLOOR. Output-floor checks guard every output. **Holds** for includability.
- B.5 *Leaf sufficiency at the input address.* `bind_inputs` runs `require_spend_leaf` for every input address before `reserve`, so no leaf is burned on a refused selection (`binding_sign.cpp:80-90,112`). But nothing in `plan_tx`, `unattended_pool` or `ConsolidationPlanner` removes coins whose owner's next leaf is in the end-of-life band. **Gap, already filed** as `payment-change-lands-in-its-own-end-of-life-reserve-and-blocks-default-sends`.
  - New lever not in that issue: that issue says only floor bugs let an attacker bring the condition forward. On a transparent chain every retired receive or change address is visible. An attacker can pay one coin, larger than the victim's coins, to any retired address. Largest-first then makes every default `send` fail with `AddressSweepOnly`. A FLOOR-sized coin does the same to `consolidate`: the throw aborts the round, and the plan is deterministic, so later batches never run.
  - Each `sweepowner` that clears the coin burns one end-of-life leaf, so about 1,024 repetitions exhaust that address's reserve. This takes operator action and is strictly weaker than the automatic `third-party-twin-groups-consume-retired-address-end-of-life-reserve`.
  - Not re-filed: same root cause and same fix. Recommend that the validator extend the existing issue.
- B.6 *Reserve sized for remaining coins.* The reserve is fixed at 1,024 leaves, and nothing compares it with the live coin count. **Gap, already filed** (`end-of-life-reserve-fixed-at-1024-leaves-never-checked-against-live-coin-count`). Automatic, foreign-triggered spending of the reserve (`sweep_ready_twins`) is **already filed** (`third-party-twin-groups-consume-…`).
- B.7 *Output collisions.* `guard_output_collisions` refuses outputs equal to a live wallet coin. Wallet output salts are seed-derived (`derive_recipient_salt`) or random, so an attacker cannot pre-plant a collision with a wallet-built output. A planted equal commitment does not invalidate the wallet's transaction, because consensus permits it. **Holds.**

**Residual (not filed).** An attacker who can produce a reorg deeper than D after the victim signs a transaction mixing the attacker's coin with the victim's own coins makes that transaction unincludable. The victim's inputs are then frozen until expiry + 128 blocks (about 2,144 blocks). No leaf is reused. This is the spec's D assumption. A test is to simulate a 7-block reorg removing a selected input's creation and check `release_expired_freezes`.

**Failure-mode cross-check.** The planted, twin and dust entries are covered by B.1–B.4 and the filed issues. "Selection includes a sweep-only owner" is B.5 (filed). "Over-capacity twin group" is B.3 (filed).

### C — Incoming-output volume cannot corrupt coin tracking

**Claim.** For any number of coins, and any number of equal-commitment coins, at one watched owner, each on-chain instance is tracked as its own entry with its own slot. No instance is merged, dropped or evicted. Spends mark exactly the instance spent on chain. Memory and time stay bounded. The tracker never fails in a way that leads the wallet to bind a transaction over a wrong slot, a spent coin or a missing coin, or that blocks signing indefinitely.

**Steps.**
- C.1 *One entry per instance.* `record_output` inserts into `coins_` (a multimap keyed by commitment) unless an entry with the same (height, tx_position, txid, vout) exists (`coin_tracker.cpp:85-118`). Equal commitments from different transactions, different outputs of one transaction, coinbase lanes or releases (synthetic position `txs.size()` and vout after the coinbase outputs, salt from a unique `nf`) are therefore distinct entries. There is no cap and no eviction. `block_hashes_` is trimmed to 2,016 entries, which only affects reorg detection, and a deeper reorg forces a full rescan (`:247-280`). **Holds.**
- C.2 *Slot authenticity.* Output slots and input slots (`in.index`) come from the body verified against `header.payloadRoot` (`real_chain_client.cpp:326-347`). A coinbase slot is set when `matured_slots` arrives at created + maturity, by lane index equal to vout. Consensus enforces `matured_slots.size() == n_matured` with lanes in output order (`block_commit.cpp:210-216`, `block_transition.cpp:95-99`). Reorg of the maturation block resets the slot (`:174-175`). **Holds.**
- C.3 *Spend matching.* An input marks the first unspent earlier coin with an equal commitment and an equal slot (`:131-154`). The real client always supplies `input.slot`, so twins are disambiguated by slot, never by order. Unspend on disconnect is symmetric (`:180-184`). Stale `spent_tx_position` / `spent_input` after unspend is harmless, because the dedupe test also requires `spent == true`. **Holds.**
- C.4 *Fail-closed failure modes.*
  - A malformed foreign output is skipped (`try_commit_of`).
  - A `matured_slots.at` throw would stop ingestion. Only a consensus-invalid body can cause it, and the body is root-checked. Sync then stalls, and signing is refused by `WALLET_SYNCING` (`wallet_spend.cpp:59-66`) rather than misdirected.
  - A coin with no slot is refused (`INPUT_SLOT_REQUIRED`).
  - A twin set that changes between plan and sign is refused (`TWIN_GROUP_INCOMPLETE`).
  - None of these reaches `reserve` (B.2, B.3). **Holds.**
- C.5 *Bounded resources.* There is no hard bound. Each tracked coin costs the attacker at least about FLOOR = 21,000 units (0.021 coin), which the victim receives. Per-coin state is a few hundred bytes. `spendable`, `balance`, `duplicate_commitments`, `unattended_pool` and selection sorts are O(n) or O(n log n) per call. `sweep_ready_twins` runs on every sync tick but returns early unless duplicates exist. One million coins costs the attacker about 21,000 coins paid to the victim. **Holds economically**, recorded as a residual rather than a gap. A test is to ingest 10^6 synthetic outputs to one owner and time `send` planning and `wallet_sync_tick`.
- C.6 *Owner set changes.* `retain_owners` runs only at unlock, with the seed-derived keep set (`wallet_unlock.cpp:145-147`). Restore resets and rescans (`wallet_restore.cpp:277`). Attacker-paid coins cannot remove an owner. **Holds.**

**Failure-mode cross-check.** For "equal commitments collapse to one entry", C.1 holds. For "spend marks the wrong twin", C.3 holds. For "tracker throws on a hostile block and wedges", C.4 holds: the tracker skips foreign outputs and the only throw is consensus-impossible. For "unbounded growth", see C.5.

### D — Mnemonic and passphrase normalization is identical on every path

**Claim.** Every path that turns a phrase into a seed, or compares seeds from phrases, sees the same canonical phrase: single ASCII spaces, wordlist-checked, NFKD (identity for wordlist words), and the same BIP39 passphrase. The paths are create, unlock, import/restore (ordinary, handoff receiver, disaster), same-seed comparison, export and handoff authentication. Documentation of these assumptions also matches the code.

**Steps.**
- D.1 *Single KDF entry.* `bip39_to_seed` is the only phrase-to-seed function. It applies NFKD (utf8proc `STABLE|DECOMPOSE|COMPAT`) to both arguments (`bip39.cpp:186-205`). All production callers are listed below. **Holds.**
- D.2 *Write paths are canonical.*
  - `createwallet` uses `bip39_generate` → `bip39_from_entropy`, which joins with single spaces (`bip39.cpp:100-108`) and seals `'M'||phrase` (`wallet_rpc_setup.cpp:144-157`).
  - `importmnemonic` canonicalizes first (`:260`), then branches to `prepare_receiver` (`'H'||phrase`, seed from the canonical phrase), `prepare_recovery_wallet` (`'R'||phrase`, `wallet_disaster_restore.cpp:123,105-108`), or `restore_from_mnemonic`, which canonicalizes again (`wallet_restore.cpp:108-118`).
  - **Holds.**
- D.3 *Read paths.* `seed_from_blob` validates and hashes the stored bytes verbatim, and `exportmnemonic` returns them verbatim. **Gap, already filed**: `sealed-phrase-not-canonicalized-on-unlock-and-export`. It is safe today only because every writer canonicalizes.
- D.4 *Same-seed comparison.* `restore_from_mnemonic` compares derived seeds (`sealed_match = *installed == master`) and seed fingerprints (`seed_fp_matches`). `prepare_receiver` compares `*existing != seed`. Both inherit D.3 only. **Holds** given D.3.
- D.5 *Wordlist check.* `bip39_to_entropy` does exact ASCII matching against the English list, after splitting with `istringstream >>` (C-locale ASCII whitespace; no `setlocale` or `locale::global` anywhere in the wallet). Every path validates the canonical form before hashing.
  - Front ends differ in what they accept but not in what is hashed. The UI lowercases, splits on JS `\s` (including NBSP and U+3000) and joins with spaces. It accepts only 12 or 24 words. The CLI sends the raw line, and the server rejects uppercase or Unicode whitespace.
  - Both fail closed, and an accepted phrase yields one canonical string. **Holds.**
- D.6 *BIP39 passphrase.* Every call uses the default `""`. No RPC, CLI or UI path accepts a BIP39 passphrase. The UI tells the user so in `Restore.tsx:203-204`. **Holds trivially.**
- D.7 *Documentation.* `bip39.h:6` says NFKD "is the identity" for the ASCII list, and `bip39.cpp:5-6` says NFKD is applied. These are consistent in effect, because validated input is ASCII and NFKD of ASCII is the identity. `bip39.h:34-37` documents the canonicalization hazard accurately. Spec `#ws-…` line 39 says "PBKDF2 over mnemonic and optional passphrase per BIP39". The implementation fixes the passphrase to empty. That is a capability restriction, not a normalization divergence (see out-of-scope observations).

**Failure-mode cross-check.** The "validation vs hash divergence" entry is D.3 (filed). For "NFKD applied on one path only", D.1 holds (single entry). For "case or whitespace accepted differently by front ends", D.5 fails closed.

## Issues filed
- `audits/wallet-onetime-key/issues/plausible/address-encoding-network-defaults-to-regtest-when-unset.md` (Info; A)

## Existing issues rediscovered (cited, not re-filed)
- `sealed-phrase-not-canonicalized-on-unlock-and-export` (D.3)
- `planted-twin-group-over-max-inputs-blocks-sweep-and-evacuation` (B.3)
- `third-party-twin-groups-consume-retired-address-end-of-life-reserve` (B.6)
- `end-of-life-reserve-fixed-at-1024-leaves-never-checked-against-live-coin-count` (B.6)
- `payment-change-lands-in-its-own-end-of-life-reserve-and-blocks-default-sends` (B.5; new attacker lever described above, which the validator should fold in)
- `commitment-keyed-input-reservations-freeze-later-equal-commitment-coins` (twin coin arriving after the wallet's spend is frozen about 2,144 blocks; relevant to C, already filed)

## Unanchored findings
- None. The cross-network leaf-disclosure angle of the regtest default is anchored to the single-signer subtree and is already recorded as an acknowledged limitation in runs 1336 and 1410. An unset `--chain` plus a phrase import, on a host or OS user where the mainnet reservation is absent, gives a second, regtest-domain binding map over the same owners. The default makes that mistake easier but adds no new mechanism.

## Out-of-scope observations
- `--passphrase-file` trims trailing `' '`, `'\r'` and `'\n'` (`wallet_boot_secrets.cpp:52-53`). RPC, CLI `ReadLine` (strips only CR/LF) and the Tauri keychain keep the bytes exactly. A passphrase with trailing spaces set in the UI cannot be unlocked through `--passphrase-file`. There is no Unicode normalization of the at-rest passphrase, so NFC/NFD input-method differences across platforms also lock out. This is lockout only: `walletunlock` with the exact bytes, or the mnemonic, recovers.
- The spec says BIP39 seed derivation uses an "optional passphrase", but the wallet supports only the empty passphrase. The CLI `importmnemonic` help calls its `passphrase` parameter the at-rest passphrase and gives no warning to a user who means a BIP39 passphrase. That user restores the empty-passphrase seed and sees an empty wallet. Funds remain reachable with the original tool.
- `disconnect_block` does not reset `spent_tx_position` / `spent_input` on unspend. This is harmless (see C.3).
- UI restore accepts only 12- or 24-word phrases, while the server accepts 15, 18 and 21. Such phrases restore only through the CLI.

## Items to add to enumeration lists
- **To `security-properties.md`** (under A's parent): "Receive-address display is gated on node network agreement — an address or invoice is not returned while the node's chain differs from or cannot confirm the wallet network."
- **To `security-properties.md`** (under C): "Coin-tracker resources are hard-bounded, or degrade gracefully, under adversarial output volume." This makes C.5 testable separately from the economic argument.
- **To `failure-modes.md`**: "Selection pool includes coins whose owner can only sign in the end-of-life band, so a third-party coin at a retired (on-chain-visible) address blocks default payments or aborts consolidation." This is the attacker variant of the filed payment-change issue.
- **To `failure-modes.md`**: "A daemon network default lets address-returning RPCs run before any node-network check."
- **To `code-locations.md`**: `wallet/walletd/src/wallet_rpc_receive.cpp: receive_address()` lines 26-46 (the network check runs only in the rotation callback); `wallet/indexer/src/main.cpp: parse_net()` lines 35-41 (unknown → Regtest); `wallet/walletd/src/wallet_boot_secrets.cpp: read_passphrase_file()` trailing-space trim (if not already itemized with this detail).
- **To `spec-statements.md`**: none new.

## Missing from targets
- None needed for this batch.

## Ambiguities / uncertainties
- A: does "defaulting to some prefix" cover a documented daemon default (`--help` says "default regtest")? I took the strongest reading (yes). If the operator reads it as "no silent default", the regtest default is documented and the remaining gap is only the unreachable `hrp_for` fallback.
- B: I read "the address keeps enough leaves to sweep its remaining coins" as requiring selection to consider the end-of-life reserve. With that reading, the filed reserve issues are the gaps. I treated reorgs deeper than D as outside the leaf.
- C: "within bounded resources" is satisfied only economically. If the operator wants a hard bound, C.5 should be filed as Info.
