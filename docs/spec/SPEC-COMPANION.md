# Specification companion — design rationale and destination-chain minting

**Non-normative.** Consensus rules live in
[`specie-data-structures-spec.tex`](specie-data-structures-spec.tex). Wallet obligations live in
[`specie-wallet-spec.tex`](specie-wallet-spec.tex). If this document and either specification disagree,
the specification governs.

This companion has two parts:

- **Part I — Design rationale.** Why the consensus rules are shaped the way they are, and what
  reserved wire fields mean today.
- **Part II — Destination-chain minting guide.** Informative verification steps for an external
  payment system that mints against Specie bridge locks.

---

# Part I — Design rationale

## 1. Bridge peg: two claims of different strength

Specie is a reserve layer. Value locks into a per-system Specie-side reserve, circulates on a
coupled external payment system, and releases on proof of remote retirement. Coupling is
permissionless: any system capable of proving retirements inside the frozen release envelope
registers on the same terms as any other. A registered system's `chain_id` is the Word fold of its
five registration parameter Words (`def:registry`, `def:register`), so there is no naming
gatekeeper and no name squatting.

The peg decomposes into two claims of different strength:

- **Loss cap (local, unconditional).** Reserve balances stay non-negative and isolated per
  `chain_id` (`rule:bridgein`, `rule:transition`). Unbacked Specie issuance is structurally
  impossible, and any bridge failure is confined to that system's locked reserve.
- **Peg correctness (system-dependent).** Releases never exceed honest locks only if the external
  payment system's finality holds and its registered release verifier soundly proves remote
  retirements under its committed parameters.

Registration creates a pool that starts at balance zero and fills only with coins voluntarily
locked into it. Registering grants no authority over any existing coin or any other system's
reserve.

## 2. Output floor, base-fee floor, and split fee roles

`FLOOR = 21,000` units (`0.021` coin) is enforced on every output of transactions with two or more
outputs, on the single floating change output of every version-2 bridge lock (`def:bridgelock`,
`rule:validtx`), and on every bridge release's net minted coin (`def:release`). This bounds the
number of live coins at or above `FLOOR` by cumulative supply divided by `FLOOR`.

`FLOOR` does not by itself bound all occupied state slots: coinbase outputs (at most two per block)
and single-output version-1 consolidations or version-3 registrations are exempt from `FLOOR`. A
complete capacity check still enforces explicit slot placement and tree bounds (`def:placement`).

Wallets must select inputs and outputs satisfying the exact conservation equality and output floor;
leftover value cannot be silently dumped into fees (`rule:validtx`, `rule:coinbase`).

`F_FEE = 2` units (`0.000002` coin) serves the opposite role. It is a minimal resource floor rather
than a denomination floor. Bandwidth and verification costs are roughly fiat-stable, so scaling
`F_FEE` with `FLOOR` would make uncongested settlement needlessly expensive at high valuations. The
base fee is normalized to the 1-input, 2-output reference transaction (`VSIZE_REF = 7,527` bytes),
giving realized burned fee `⌊b · vsize / VSIZE_REF⌋` for `b ≥ F_FEE` (`rule:validtx`,
`rule:basefee`). Because the smallest valid transaction (1-input, 1-output consolidation) is
`7,423 < 7,527` bytes, `F_FEE = 2` is the smallest integer floor at which every valid transaction
burns at least 1 unit.

Specie separates congestion pricing from miner revenue (`rule:secfee`, `rule:coinbase`). Burning
`realized_fee` removes the miner incentive to stuff blocks to manipulate `baseFee`. To fund
proof-of-work security as the block subsidy declines without breaking the supply cap, every signed
transaction pays a mandatory ad-valorem `sec_fee = ⌊r_bps[k] · Σ a_in / 10⁴⌋` to the coinbase
(`4 bps` in Eras 0–6, ramping to `20 bps` from Era 11 onward). Taxing gross input value `Σ a_in`
rather than net payment is forced by the UTXO model: change outputs are indistinguishable from
payments at consensus, so any net-payment tax would be evaded by self-transfer splitting.

Bridge releases do not pay dynamic `baseFee` burn; instead they pay `2 × r_bps[k]` (`8–40 bps`,
floor `F_FEE = 2`) directly to the coinbase (`def:release`). That compensates miners for extra
batch-witness propagation and proving work without exposing already-confirmed remote burns to
sudden L1 congestion spikes.

## 3. Hash roles, bare `h₂` restrictions, and dual block commitments

The consensus digest is Poseidon2 width-24 over KoalaBear (`def:hash`). Two standard byte hashes
serve the block-header layer:

- **SHA-256** computes `payloadRoot` using RFC 6962 leaf and internal-node tags (`def:payload`).
- **BLAKE3** computes `hashPow` and block identifiers over the serialized header and its Poseidon2
  PoW digest (`def:powdigest`, `def:pow`). Proof-of-work grinding stays a standard byte hash, while
  the block circuit verifies the outer BLAKE3 call in-circuit.

A block commits to both `payloadRoot` and `executionRoot` (`def:header`, `def:payload`,
`def:execroot`) because they serve different layers. `payloadRoot` commits to the full relayed wire
payload—coinbase, transactions, releases, and batch-witness SHA-256 digests (`def:relayedextra`,
`def:releaseleaf`)—allowing full nodes to authenticate exact wire downloads using standard SHA-256
and later prune large `Π_meta` witness bytes while still recomputing `payloadRoot` from retained
`(b_cnt, witness_digest)` metadata. `executionRoot` is a Poseidon2 Word fold over the block's
state-transition leaves (ops `0..5`), allowing the block proof and bridge-block proof to weld their
shared operations without evaluating SHA-256 inside the transition circuit.

Domain tags separate distinct consensus roles (`sec:domainsep`). The live state tree `S` and the
coinbase maturity ring `Q` are exceptions whose leaves and internal nodes use bare `h₂` outputs;
both trees are fixed-depth and position-addressed, so leaves and internal nodes cannot be confused.

Because `h₂` truncates an invertible 24-lane permutation to twelve lanes, freely chosen inputs
admit collisions by choosing distinct omitted output halves and inverting the permutation. The
consensus specification therefore restricts every `h₂` call to a domain-tagged preimage, a fixed
Merkle depth and position, or a fixed structured preimage.

## 4. Two-limb amounts and conservation

An amount is encoded as two 16-bit limbs inside a Word (`def:amounts`) because a 32-bit unsigned
value does not fit a single 31-bit KoalaBear field element. Range-checking each limb to `[0, 2¹⁶)`
enforces `a ≤ A_max = 2³² − 1` and prevents field wrap in arithmetic sums.

`amount_word(a)` is defined only for `a ≤ A_max`. Native encoders must reject out-of-range amounts
rather than masking upper bits.

Per-transaction conservation is checked as a single exact integer equality:
`Σ a_in − Σ a_out − a_lock − f_reg = realized_fee + sec_fee` (`rule:validtx`), where the two fee
components combine into one surplus on the transaction side. The coinbase equality
`value(cb) = emission(h) + Σ sec_fee + Σ release_fee` (`rule:coinbase`) verifies miner payouts
separately, while `realized_fee` and `REGISTRATION_FEE` are permanently burned.

## 5. One-time WOTS+ leaves under XMSS

An address is the root of a height-16 XMSS tree authorizing `2¹⁶ = 65,536` spends, one WOTS+ leaf
each (`def:wots`). Each leaf is strictly one-time: signing two distinct messages under the same
leaf exposes chain preimages, and because the authentication path is published in the signature, a
compromised leaf renders every remaining coin at that address forgeable.

Consensus enforces one spend per coin, not leaf selection. Preventing leaf reuse is a wallet
obligation (`wr:onetime`): persist a monotonic next-unused-leaf cursor, advance it durably before
releasing a signature, partition leaf ranges across devices, and fence on restore. Two consensus
properties support this discipline: the leaf index `ℓ` is carried in the clear for auditability,
and signing is deterministic in `(ℓ, digest(tx))`, so re-broadcasting an unconfirmed transaction
reproduces the identical signature without consuming another leaf.

The signature construction uses Poseidon2 over KoalaBear, capacity tweaks instead of RFC 8391 XOR
bitmasks, and a sequential chain-end fold instead of a binary L-tree. The 128 base-4 message digits
have checksum `Σ(3 − βᵢ) ∈ [0, 384]`, encoded in five base-4 digits. Recovering a WOTS+ leaf alone
does not authorize a spend; the authentication path must reconstruct the coin's owner root.
Deterministic derivation of `kp_tree` from the address seed is a wallet convention, not enforced by
consensus.

## 6. Explicit placement, coinbase maturity ring, and reorg state

The live coin tree `S` is index-keyed (`def:depth`, `def:placement`). Creating a commitment equal
to an existing live commitment is valid as long as it is placed at a distinct empty slot. This
prevents mempool freeze griefing: an attacker who observes a pending transaction's public change
commitment `C` and front-runs a coin with the same `C` cannot invalidate the victim's transaction,
which simply lands at another empty slot. The attacker's duplicate coin is bound to the victim's
owner root and can be ignored or spent using a separate leaf.

Explicit placement applies to `S` only. Producer slot-allocation policy on `S` (such as reusing
the smallest freed slot before advancing the high-water mark) is local policy; consensus accepts
any placement satisfying P1–P9 (`def:placement`), so `S` carries no consensus allocator state. By
contrast, the bridge registry and nullifier indexed Merkle trees allocate leaves strictly
append-only at their off-root next indices `i_next`, which are checked in-circuit
(`def:bridgeimt`, `def:bridgeallocation`). On a reorganization (`rule:reorg`), nodes must therefore
restore both the bridge tree roots and their `i_next` counters, whereas `S` needs only its prior
tree entries and root.

Coinbase maturity uses a fixed depth-7 ring tree `Q` (`128` slots, `def:ring`) rather than storing
a creation height inside every leaf of `S`. That keeps `S` leaves uniform and lets the block
circuit pop matured coinbases in `O(1)` Merkle openings. A coinbase created at height `h` pops from
slot `h mod 128` into `S` during block `h + 128`; because transactions validate against the parent
state root (`rule:indep`), it is first spendable at height `h + 129`. Coinbase salts are fixed
deterministically from `(height, output_index)` (`rule:cbsalt`) so miners cannot grind coinbase
commitments and matured insertions remain verifiable from height and output order alone.

## 7. Transactions: expiry, input cap, floating change, and bridge suffix order

`expiry_height` (`def:txexpiry`) is the last block height that can include the signed transaction.
While the active tip is at or above that height, the transaction cannot confirm in the next block.
A reorg can lower the tip and make the transaction eligible again. The wallet therefore waits until
its synced active tip reaches `expiry_height + 128` before releasing unspent inputs for a new
transaction under a fresh XMSS leaf (`wr:bind`). The original leaf stays bound.

Transactions carry at most `MAX_INPUTS = 32` inputs and `MAX_OUTPUTS = 32` outputs. Block proving
cost scales with real signatures and real state segments rather than per-transaction caps
(`def:capclass`), while intra-block spend chaining is prohibited (`rule:indep`), so deeper
consolidation proceeds across blocks. The signed digest folds only the real inputs and outputs
(`def:digest`), omitting the last output's amount so floating change absorbs base-fee changes up to
`fee_max` without re-signing.

Every version-2 bridge lock carries a single floating change output (`n_out = 1`) that must satisfy
`change ≥ FLOOR` (`def:bridgelock`, `rule:validtx`). Its lock amount must satisfy
`MIN_LOCK_AMOUNT ≤ a_lock ≤ A_max`, where `MIN_LOCK_AMOUNT = 21,084` units is the smallest gross
amount whose net minted coin after the terminal 40 bps release fee still meets `FLOOR`
(`21,084 − 84 = 21,000`).

Ordinary spends validate in parallel against the parent state root `R_prev` (`rule:indep`), which
keeps mempool admission free of intra-block dependency graphs and simplifies the coin-transition
circuit. Bridge operations are capped at `MAX_BRIDGE_PROOFS = 32` per block and proven by a
dedicated sequential bridge-block circuit (`def:chainagg`, `rule:transition`). Requiring version-2
locks and version-3 registrations to form a contiguous suffix of the block's transaction list
(`rule:bridgeposition`) lets the block circuit slice out the bridge operations cleanly and lets
registrations and locks apply in transaction order before releases—so a same-block registration or
lock is immediately visible to later bridge operations in the same block.

## 8. Proving capacity classes and fee steering

Because the recursive fold verifies fixed block-wrapper verifying keys, blocks cannot take
arbitrary trace heights. Consensus defines three discrete capacity classes
`SIG_CLASSES = {128, 256, 512}` in signature-equivalent units (`def:capclass`), where one WOTS+
signature occupies the same trace height as `SEG_PER_SIG_EQUIV = 8` state segments.

Two closely related load metrics appear in the spec for distinct reasons:

- **Class selection (`L_cap`):** A class-`c` block wrapper admits at most `c` signatures and
  `8c − 1` real segments (`S_real = S_fee + n_matured`). Using
  `L_cap = max(N_sig, ⌊S_real / 8⌋ + 1)` ensures that `S_real = 8c` maps above class `c` rather
  than accepting a block with one segment too many to prove. Automatic matured-coinbase inserts
  (`n_matured`) are included in `S_real` so every natively accepted block fits its proving class.
- **Base-fee steering (`L`):** `baseFee` steers on the higher of payload-byte occupancy (`B / τ_B`)
  and fee-accounted proving occupancy (`L / τ_L`, with `τ_L = 256` and
  `L = max(N_sig, ⌈S_fee / 8⌉)`), deliberately excluding `n_matured` (`rule:basefee`). Automatic
  coinbase maturation therefore cannot push `baseFee` upward on otherwise idle blocks, while
  user-submitted transactions and bridge releases both steer congestion pricing.

## 9. Chain aggregates, conditional bridge bypass, and history accumulator

**Aggregate lag (`AGG_LAG = 6`).** A block at height `N > 6` cannot activate until the node holds
a verified chain aggregate covering height at least `N − 6` on the same branch (`rule:aggproof`).
Lagging by 6 blocks decouples mining latency from recursive proving time and avoids wasting proof
work on shallow tip forks. Missing coverage defers activation without marking the block
permanently invalid, so transient prover delays do not condemn honest chains; at the same time,
there is no native-only fallback, keeping full nodes and proof-trusting clients on the same
provable chain. Aggregate production is permissionless and receives no separate consensus reward.
Releases are invalid at heights `h ≤ 6` (`rule:releaseheight`) because coverage begins once
`h − AGG_LAG ≥ 1`.

**Conditional bridge bypass.** Most blocks carry no bridge operations (`bridgeOpDigest = 0¹²`).
Rather than proving an empty bridge transition on every block, the chain aggregate derives a binary
selector `bridge_sel = (bridgeOpDigest ≠ 0¹²)` deterministically in-circuit (`def:chainagg`). When
`bridge_sel = 0`, the bridge-block proof is bypassed and registry/nullifier roots pass through
unchanged; when `bridge_sel = 1`, the bridge-block proof and any `Π_meta` release proofs must
verify. Because the prover cannot choose `bridge_sel`, soundness rests on zero-preimage resistance
of the 12-limb (~372-bit) Poseidon2-w24 `bridgeOpDigest` fold.

**Proof-attested history accumulator.** Each aggregate step appends the verified block identifier
to a 24-peak Poseidon2 Merkle Mountain Range (`sec:hist`, `def:histappend`, `rule:histappend`),
supporting heights up to `HIST_MAX_HEIGHT = 2²⁴ − 2` (~319 years at 10-minute blocks). This lets
light clients and external payment systems verify `O(log n)` historical block inclusion receipts
(`def:histproof`) against the aggregate tip without downloading the full header chain. Peak
occupancy is determined strictly from the bits of the leaf count `n` rather than testing peaks for
zero, preventing a zero-valued hash from corrupting carry propagation.

## 10. Transparency, difficulty adjustment, and Bitcoin-anchored finality

Specie provides no value or owner confidentiality. Coin openings `(amount, owner, salt)` are
published in the creating transaction; `S` stores commitments for succinct state representation,
not hiding. Amounts and spend graphs are public.

Difficulty adjusts every block under ASERT anchored at block 1 with a 600-second target interval
and 2-day half-life (`def:asert`). Combined with the 11-block median-time-past lower bound
(`rule:headervalid`), there is no fixed retarget window to game.

Fork choice selects the most-work eligible fully valid chain that preserves the node's
Bitcoin-finalized prefix (`rule:btcfinality`, `rule:forkchoice`). A recursive chain aggregate
attests validity and cumulative work, not finality—an attacker with majority hashrate can still
secret-mine a heavier valid chain. Bitcoin anchoring (`def:btcanchor`) addresses deep reorg risk by
recording Specie block identifiers (`OP_RETURN`, 45-byte `SPCA` payload) on Bitcoin mainnet. A node
advances its durable monotonic finality floor `F` only after verifying both `6` Bitcoin mainnet
confirmations and `6` Specie successor blocks on its own natively validated active chain. An anchor
is strictly a fork-choice restriction: it never validates a block, selects an unvalidated branch,
or invalidates a chain when anchor data is unavailable.

## 11. Bridge trust surface, batch releases, and reserved fields

Per release batch (`Π_meta`, up to `MAX_RELEASE_BATCHES = 4` batches and `MAX_BRIDGE_PROOFS = 32`
total bridge operations per block under `rule:bridgeposition`), Specie checks:

- Registration of `chain_id` and parameter binding against the five committed registration Words
  (`rule:bridgein`).
- Verification of the batch release proof under the chain's committed wrap-VK and the frozen
  release envelope (`def:envelope`), binding `chain_id`, `anchored_head`, `burn_contract`,
  `batch_digest`, and `b_cnt`.
- Batch atomicity: all `b_cnt` committed releases appear together in order in one block.
- Sequential no-replay against the chain-separated nullifier tree (`def:nullifierset`), where the
  outer `chain_id` fold isolates nullifiers across registered systems.
- Sequential reserve sufficiency (`balance[chain_id] ≥ a`), per-release gross cap
  `a ≤ MAX_RELEASE_AMOUNT` (`1,000` coins), and net dust bound
  `net = a − release_fee(a, h) ≥ FLOOR` (`def:release`, `rule:bridgein`).

Each release derives `s = h₂(nf, [DOM_BRIDGE_SALT, 0¹¹])` and materializes an ordinary spendable
coin `commit(net, dest_owner, s)`. Replay protection comes from the nullifier tree, not from salt
uniqueness. Bridge operations in a block apply sequentially in canonical order (`rule:transition`):
locks and registrations execute in transaction order before releases, so a same-block registration
or lock is visible to later bridge operations in the same block.

Specie cannot audit the foreign burn accounting behind a registered wrap-VK or verify that the
remote system's `burn → nf` mapping is injective. Those remain per-system risks borne by lockers
who choose to fund that reserve:

- **Nullifier injectivity.** No-replay prevents double release only if one remote burn produces at
  most one `nf`. A buggy foreign contract can at most deplete its own reserve.
- **Verifier audit.** The frozen envelope fixes the outer proof shape (`envelope_version = 1`),
  while each registration commits its own wrap-VK (`release_vk_commit`). Lockers should inspect the
  full five-Word registration record before locking.
- **Fungibility.** All value under one `chain_id` shares one reserve balance.
- **Inbound liveness.** Consensus guarantees bridge-in safety, not inclusion. Censoring miners can
  omit release batches, leaving funds claimable in the reserve until included.

**Reserved wire fields.** The registration record encodes `recovery_rule`, `staleness_window`, and
`envelope_version = 1`, and registry leaves carry `mono` and `last_advance_height` initialized to
zero (`def:registry`, `def:register`). These fields are reserved and inactive: `anchor_state` stays
fixed at `anchor_genesis` (`rule:staticanchor`), `envelope_version` must equal `1`, and
`RELEASE_EPOCH_CAP` is disabled (`UNLIMITED`).

## 12. Node transport and body-retention conventions

`rule:futuretime` makes the local-clock bound (`MAX_FUTURE_BLOCK_TIME = 7,200` seconds) a temporary
activation gate rather than permanent invalidity. Full nodes may also apply a transport framing cap
in addition to the consensus `MAX_PAYLOAD` body limit (`rule:bodysize`).

Nodes retain block bodies needed for synchronization, proof generation, audit, and bridge reads.
Pruned nodes may discard older bodies under local policy; serving historical bodies or proving
historical segments requires an archive that retains them.

---

# Part II — Destination-chain minting guide (informative)

**Not Specie consensus.** Specie attests that a valid version-2 lock occurred and commits to its
`mint_commitment` (`def:bridgelock`, `def:mintcommit`). The external payment system enforces
minting on its own side; Specie consensus does not validate any destination contract.

## Claim contents

A lock claim presented to a destination system carries:

- The `mint_commitment` preimage (`chain_id`, `mint_selector`, `dest`, `nonce`) and locked amount
  `a_lock`.
- Any destination-side authorization required by the external payment system.
- A Specie settlement receipt containing:
  1. A valid Specie chain-aggregate proof attesting tip height `H` and header identifier
     `id_latest`.
  2. Authenticated ancestry linking the lock's block header at height `lock_height` to the
     attested tip at `H` (either the contiguous header segment checked via `hashPrevBlock`, or a
     history inclusion proof against the aggregate's history frontier, `def:histproof`).
  3. The lock block's `bridgeStateRoot` and the ordered list of `k ≤ MAX_BRIDGE_PROOFS` (`32`)
     bridge execution leaves needed to reconstruct `bridgeOpDigest`, together with the lock's
     1-based body index `tx_index`.

Write:

```
lock_word = amount_word(a_lock) = [a_lock_lo, a_lock_hi, 0¹⁰]
pair      = h₂(lock_word, mint_commitment)
leaf      = h₂([3, tx_index, 0¹⁰], pair)
```

The `chain_id` Word is recovered from the claim preimage and verified through `mint_commitment`
(`def:mintcommit`), never from `lock_word`.

## Destination verification steps

Before authorizing a mint, the destination system (or its off-chain settlement verifier):

1. **Checks finality and tip freshness.** Obtains a validating Specie node's Bitcoin-finalized
   height floor `F` (`rule:btcfinality`) and active block identifier at `H`. Requires
   `lock_height ≤ H ≤ F`, `id_latest` equal to that active block identifier, and a burial depth of
   at least `BRIDGE_MATURITY = 128` headers (`H − lock_height ≥ 128`, or the system's stricter
   burial policy). An off-chain settlement service also fetches the tip header at `H`, checks that
   its `hashPow` equals `id_latest`, and requires `tip.nTime ≤ t_now + MAX_FUTURE_BLOCK_TIME`
   (`7,200` seconds) against local Unix time (`rule:futuretime`); a future tip stays pending rather
   than permanently invalid. Aggregate cumulative work alone does not authorize a mint.
2. **Verifies authenticated ancestry.** Confirms that the lock's block header is an ancestor of
   `id_latest` via the supplied header chain or history inclusion proof, and reads its `bridgeRoot`
   (`def:bridgeroot`).
3. **Opens `bridgeRoot`.** Recomputes `bridgeOpDigest = fold(0¹²; leaf_0, ..., leaf_{k-1})` over
   the supplied `1 ≤ k ≤ 32` bridge execution leaves in canonical block order, and verifies
   `bridgeRoot = h₂(bridgeStateRoot, bridgeOpDigest)` (`def:bridgeroot`).
4. **Verifies the lock leaf and claim preimage.** Recomputes `mint_commitment` (`def:mintcommit`),
   `lock_word`, `pair = h₂(lock_word, mint_commitment)`, and `leaf = h₂([3, tx_index, 0¹⁰], pair)`
   (`sec:bridgeexec`), and checks that `leaf` matches one of the revealed leaves folded into
   `bridgeOpDigest`. That single match binds `a_lock`, `chain_id`, `mint_selector`, `dest`, and
   `nonce` to the attested block.
5. **Checks system-local rules and anti-replay.** Verifies that `chain_id` and `mint_selector`
   match the destination system's configuration, verifies any destination signature, and records an
   anti-replay key derived strictly from `pair` (independent of `tx_index` or `txid`):

```
h_st = SHA256(enc(pair) ‖ BRIDGE_TAG)
```

where `enc(pair)` is the canonical 48-byte Word encoding (12 limbs, each 4-byte little-endian) and
`BRIDGE_TAG` is the 12-byte ASCII constant `"SpecieBridge"`. Every consumer on a destination system
must share this exact serialization so the same lock always maps to the same anti-replay key.

## Finality and operational caveats

Once step 1 holds, Specie nodes enforcing the same Bitcoin-finalized prefix will not accept a reorg
that removes the lock. Settlement security still relies on validating nodes converging on that
prefix before finalizing: a deep Bitcoin reorg can undermine agreement on accepted anchors without
automatically lowering an already-established local floor, and resetting an isolated node cannot
reverse assets already minted against its earlier view. The local tip-time check guards off-chain
settlement authorization and does not certify ancestor timestamps or ASERT validity in place of a
validating Specie node.
