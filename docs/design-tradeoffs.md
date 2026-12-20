# Design Trade-offs

Specie is designed as a minimal, STARK-proven proof-of-work reserve chain with consensus-native, permissionless bridges for external spend layers and private digital bearer cash, rather than a general-purpose smart-contract or retail payment network. Several choices that look restrictive against a retail-blockchain checklist are deliberate trade-offs made to keep base-layer security, auditability and decentralization intact over decades.

This document records the main trade-offs, why each was chosen, its residual boundary and where the full analysis lives.

---

## Minimal Reserve & Bridges

### 1. Scriptless reserve chain (no native multisig, timelocks or HTLCs)

- **Trade-off:** Consensus supports only three transaction types (spend, lock, register) plus batched bridge releases—no scripting VM, no native M-of-N multisig, and no timelocks or hashlocks for base-layer atomic swaps.
- **Why:** Keeping the base ledger scriptless makes the entire block transition formally verifiable in Lean 4 and keeps the consensus surface fixed without ongoing governance. Institutional custody in practice uses HSM quorum policies (enforcing approvals before signing with a single XMSS key), and atomic swaps or complex payment flows belong on spend layers rather than the reserve chain.
- **Residual boundary:** Self-sovereign M-of-N custody without an HSM is not supported natively at Layer 1; complex spend conditions and programmable flows belong on external spend layers.
- **References:** [Whitepaper](whitepaper/specie-whitepaper.pdf), [Consensus specification](spec/specie-data-structures-spec.pdf).

### 2. Transparent reserve ledger (no base-layer privacy)

- **Trade-off:** All on-chain amounts, UTXOs and bridge lock/release flows are publicly visible.
- **Why:** Moving payment privacy to external spend layers (for example, bearer coins over a blind uniqueness oracle) keeps the reserve ledger's supply conservation, ad-valorem fee accounting and state-occupancy bounds trivially auditable, formally verified and cheap to prove in a STARK. A transparent reserve layer also avoids the regulatory friction that prevents privacy coins from listing on exchanges.
- **Residual boundary:** Users seeking confidential payments must transact on a private spend layer rather than directly on the reserve chain.
- **References:** [Whitepaper](whitepaper/specie-whitepaper.pdf).

### 3. Permissionless bridges have rate caps, not circuit breakers

- **Trade-off:** Any external spend layer can register without approval. Per-release (`1,000` coins) and per-block (`32` ops / `32,000` coins) caps slow reserve drainage if an external spend layer is compromised, but nothing automatically freezes or reverses its pool.
- **Why:** Zero admin keys and no bridge whitelist mean there is no trusted committee with freeze authority. Instead, consensus enforces strict per-chain reserve isolation (`balance[c] >= 0`): a compromised spend layer can never mint unbacked Specie or touch any other chain's reserve.
- **Residual boundary:** Users and destination-chain operators bear responsibility for evaluating the security of any spend layer they bridge into; a broken spend layer can eventually drain its own locked balance over multiple blocks, and all layers share the per-block bridge operation cap.
- **References:** [Security of the reserve ledger](papers/specie-security.pdf), [Bridge-in trust record](security/bridge-in-trust-record.md).

### 4. 10-minute blocks, large wire signatures and bounded base-layer throughput

- **Trade-off:** Blocks target a 10-minute interval, XMSS signatures are 7,192 bytes each, and blocks fit fixed proving classes of 128, 256 or 512 inputs (sub-1 tx/s ceiling).
- **Why:** The goal of the reserve chain is maximal decentralization, not base-layer throughput. A 10-minute interval and bounded proving classes keep every block provable well within the block time on a single CPU server—no GPUs or centralized proving farms—and limit orphan-rate pressure across global P2P propagation despite larger post-quantum signatures. Retail volume and fast confirmation belong on spend layers.
- **Residual boundary & upgrade path:** The reserve chain is intentionally unsuitable for high-frequency retail payments, though the launch proving classes sit well inside hardware limits and can be expanded via a verification-key roll if base-layer settlement ever needs more headroom.
- **References:** [Whitepaper](whitepaper/specie-whitepaper.pdf), [Consensus specification](spec/specie-data-structures-spec.pdf).

### 5. Dust floor (`0.021` coins) and finite live-state and history bounds

- **Trade-off:** Consensus enforces a `0.021`-coin (`21,000`-unit) dust floor on multi-output transactions, bridge lock change and net bridge releases (with `MIN_LOCK_AMOUNT = 21,084` units), and fixes a $2^{30}$-slot ($\approx 1.07\times 10^9$) live state tree and a 24-peak history accumulator (~319-year ceiling at 10-minute blocks). Micro-sized UTXOs cannot be split on the base layer.
- **Why:** Fixed-depth trees keep the STARK circuits small, fast and formally verifiable without unbounded live UTXO growth. Because spent slots are reused and the dust floor enforces at least `0.021` coins per net new slot, total live coins can never reach $2^{30}$ even at the full 21-million supply cap ($\approx 1.0\times 10^9 < 2^{30}$), eliminating UTXO state-bloat attacks mathematically. Sub-floor balances and micro-payments belong on spend layers.
- **Residual boundary & upgrade path:** Single-output consolidations, chain registrations and coinbase outputs are exempt from the dust floor so small balances can still be swept. While the live coin tree is supply-bounded, the bridge registry and release-nullifier sets grow monotonically (rate-limited by the 32-op/block bridge cap). If Specie is ever valued high enough that `0.021` coins is restrictive for reserve settlement, or centuries from now before the history accumulator fills, both bounds are upgradeable via social consensus and a verification-key roll.
- **References:** [Security of the reserve ledger](papers/specie-security.pdf), [Consensus specification](spec/specie-data-structures-spec.pdf).

---

## Monetary Base & Governance

### 6. Proof of work and pure BLAKE3 hashing

- **Trade-off:** Proof of work consumes energy rather than relying on proof of stake, and pure hash PoW (BLAKE3 over a 292-byte header) will eventually transition from CPUs to GPUs, FPGAs and ASICs rather than remaining CPU-only indefinitely.
- **Why:** Proof of work provides permissionless, objective fork choice from genesis without validator cartels, weak subjectivity or stake concentration, and distributes supply openly with zero premine. Avoiding memory-hard "ASIC resistance" keeps header verification trivial and avoids the recurring failure mode where memory-hard schemes end up dominated by botnets or secret custom hardware anyway.
- **Residual boundary:** Early hash power can be rented or concentrated until organic mining matures; Bitcoin-anchored local finality (Section 11) specifically mitigates deep-reorg risk during the young-chain phase.
- **References:** [Whitepaper](whitepaper/specie-whitepaper.pdf), [Consensus specification](spec/specie-data-structures-spec.pdf).

### 7. Zero premine, no treasury, fixed parameters and no on-chain governance

- **Trade-off:** Monetary schedule, fee rates, dust floor and bridge caps are fixed at genesis with zero premine, no treasury, no admin keys, no DAO and no automated parameter controller. Without a protocol-funded treasury, ecosystem development and marketing bootstrap more slowly than on foundation-funded chains.
- **Why:** Credible neutrality as a reserve asset requires fair launch distribution and the guarantee that no party or committee can alter issuance, seize funds, censor bridges or extract a coinbase tax.
- **Residual boundary:** Any future protocol change (such as fee smoothing or a higher post-quantum proof profile) requires voluntary, off-chain social consensus and node upgrades, as in Bitcoin.
- **References:** [Whitepaper](whitepaper/specie-whitepaper.pdf), [Monetary policy](papers/specie-monetary-policy.pdf).

### 8. Ad-valorem security fee on gross inputs

- **Trade-off:** Every spend pays a 4–20 bps ad-valorem security fee on its gross input value (including change), and bridge releases pay 2× (8–40 bps). Paying a small amount from a large UTXO, or rotating a large cold balance, costs a percentage of the full input; large single transfers can also create high-fee blocks that attract re-mining or private pool rebates.
- **Why:** Specie keeps a fixed 21M supply cap rather than adding perpetual tail emission that dilutes dormant cold storage. Because Specie is a reserve and settlement layer rather than a retail payment rail, retail turnover moves to spend layers while on-chain moves are infrequent reserve adjustments, bridge locks/releases and vault consolidations. The 4 bps rate runs alongside the block subsidy for ~28 years before stepping up toward 20 bps, where 5× annual reserve turnover funds ~1% of supply per year in ongoing mining security.
- **Residual boundary & upgrade path:** Constants (`0.021` coin dust floor, `1,000` coin per-release cap, fee schedule) are fixed at genesis with no on-chain feedback loop. Rolling coinbase fee smoothing is an open pre-launch design question (and a clean soft-fork upgrade even after launch) to mitigate lump-sum fee spikes and pool-rebate incentives.
- **References:** [Monetary policy](papers/specie-monetary-policy.pdf), [Whitepaper](whitepaper/specie-whitepaper.pdf).

### 9. No discretionary miner priority tips

- **Trade-off:** Base congestion fees are burned, and transactions have no optional priority tip to outbid others—mempool and block selection rank transactions by `sec_fee / TxLoad`. A small urgent transfer cannot pay extra to jump ahead of a large reserve movement during congestion.
- **Why:** Prioritizing by ad-valorem security fee aligns block space with high-value reserve settlement without first-price fee auctions or miner-extractable priority markets. Urgent small payments belong on spend layers.
- **Residual boundary:** Small-value base-layer transactions face longer confirmation delays whenever blocks are full of larger reserve moves.
- **References:** [Monetary policy](papers/specie-monetary-policy.pdf), [Consensus specification](spec/specie-data-structures-spec.pdf).

---

## Finality & Proving

### 10. Deferred aggregate proving (`AGG_LAG = 6`) favors safety over liveness

- **Trade-off:** Enforcing nodes refuse to connect height $h$ until the recursive aggregate proof through $h - 6$ is available. If all provers halt or fail to publish proofs, tip advancement pauses.
- **Why:** Requiring continuous aggregate coverage guarantees that light clients and bridge consumers always have a succinct, unbroken validity proof from genesis rather than falling back to unproved history.
- **Residual boundary:** Mitigated by permissionless, single-server CPU proving: only one honest prover is needed, and any miner, pool or independent operator can generate missing proofs without GPUs or specialized hardware.
- **References:** [Consensus specification](spec/specie-data-structures-spec.pdf), [Node specifications](../node/specs/README.md).

### 11. Bitcoin-anchored local finality (reorg risk vs. split risk)

- **Trade-off:** Bitcoin `OP_RETURN` anchoring sets an optional, local, irreversible finality floor on each node. It provides no global Byzantine agreement: under a severe partition or withheld majority fork, two honest nodes could in principle finalize conflicting branches, and there is no governance override.
- **Why:** A maximally decentralized PoW chain cannot rely on a finality committee, yet a young PoW chain faces a real disaster scenario where external hash power reorgs the chain back toward genesis. Anchoring eliminates deep reorgs without introducing a trusted validator set. Random anchors cannot move a node's floor: a node only advances its floor for a block already on its own natively validated active chain with at least 6 Specie confirmations and 6 Bitcoin confirmations.
- **Residual boundary:** Conflicting anchors raise a persistent operator alert without overriding the floor; resolving a true partition requires out-of-band operator coordination and a wipe-and-resync. Spend layers minting against Specie locks must choose confirmation policies appropriate to their own risk tolerance.
- **References:** [Security of the reserve ledger](papers/specie-security.pdf), [Anchor-conflict runbook](security/anchor-conflict-runbook.md).

### 12. Hash-only PQ proof soundness (~69 quantum bits), Poseidon2 maturity and full-node re-execution

- **Trade-off:** While ledger commitments use 372-bit Poseidon2 digests (~124-bit generic quantum collision resistance, capped at 128-bit classical by Poseidon2's round schedule) and XMSS/WOTS+ spend authorization targets 128-bit classical security over a 256-bit expanded message (see [Security of the reserve ledger](papers/specie-security.pdf) for concrete quantum bounds), Fiat–Shamir FRI arguments lose half their soundness bits in the quantum random-oracle model, placing the launch proof profile at ~69 quantum bits (NIST Category 1). Poseidon2 is also younger than SHA-256, and full nodes still download and re-execute every block natively rather than trusting proofs alone.
- **Why:** Staying purely hash-based avoids elliptic curves, pairings and lattice assumptions entirely while keeping single-server CPU proving under five minutes per block. Full-node native re-execution provides defense in depth so the proof system is a succinctness accelerator rather than a single point of failure.
- **Residual boundary & upgrade path:** Because full nodes never trust a proof over native re-execution, a proof forgery cannot steal native coins on full nodes; it only degrades instant proof-trusting light clients back to waiting for finalized re-execution. Moving the proof system to NIST Category 3 or 5 is a rule-preserving verification-key roll that leaves addresses and custody untouched.
- **References:** [Soundness analysis](papers/specie-soundness-analysis.pdf), [Security of the reserve ledger](papers/specie-security.pdf).

---

## Custody & Transaction Model

### 13. Stateful XMSS keys and Banded XMSS recovery

- **Trade-off:** Spend authorization uses stateful hash-based signatures (XMSS over WOTS+ leaves). Reusing a leaf compromises the address key, and each static address has a finite lifetime of $2^{16} = 65{,}536$ leaves—coins sent to an exhausted address cannot be spent.
- **Why:** Hash-only signatures (Poseidon2 over KoalaBear) give retroactive post-quantum custody from genesis without lattice or elliptic-curve assumptions, and verify in at most 565 native permutations inside the monolithic block STARK. To address stateful recovery without adding a second in-circuit verifier, wallets enforce **Banded XMSS**: each address is hard-partitioned into `0–48,127` for normal spends (~131 years at one spend per day, consuming one leaf per transaction across up to 32 same-owner inputs), `48,128–49,151` (1,024 leaves) for planned end-of-life sweeps, and `49,152–65,535` (16,384 leaves) exclusively for human-authorized disaster evacuation to a fresh seed. Planned device moves use a retire-before-export handoff protocol that preserves the existing seed.
- **Wallet design:** Before releasing a signature, the signer durably binds its leaf to the exact transaction. A crash or reorg can then be handled by replaying the original payment. The encrypted vault backs up these bindings. A human or an agent can ask the wallet to preview, send, or replay a payment without ever selecting a leaf.
- **Agent operation:** A lost reply is an ordinary automation failure. The current API lets an agent pin an approved preview and rebroadcast an identified transaction. If a reply is lost and the agent cannot identify the original payment, it must pause for reconciliation. Submitting a new payment could pay the recipient twice.
- **Residual boundary:** First-loss evacuation shares no leaf with the lost normal signer (including unbroadcast transactions), conditional on conformance and human attestation that no unobserved prior recovery signatures exist. A second unobserved loss during an evacuation remains probabilistic (`1/16,384` for a single-batch draw), recovery abandons the old addresses, and live cloning or full-disk state rollback of an active signer remains out of scope.
- **Recovery limit:** A phrase recovers addresses, while the active chain reveals only the signing leaves visible in its history. A backup can authenticate successfully and still omit the last payment. A scan, a forward jump in the leaf counter, and a cooldown reduce exposure, but cannot establish whether an unpublished signature exists. An agent can recognize that uncertainty and pause. It has no additional evidence with which to clear it.
- **References:** [Banded XMSS wallet recovery](papers/specie-banded-xmss.pdf), [Wallet operator guide](../wallet/docs/operator-guide.md), [Wallet specification](spec/specie-wallet-spec.pdf), [Security of the reserve ledger](papers/specie-security.pdf).

### 14. No in-flight fee bumping, no CPFP and non-spendable floating change

- **Trade-off:** Unconfirmed transactions cannot be replaced with a higher fee in the mempool, and floating change outputs cannot be spent until confirmed. Under sustained base-fee spikes, a transaction waits within its signed `fee_max` or expires at `expiry_height`.
- **Why:** Disallowing mempool replacement avoids replacement churn across 7.2 KB signatures and keeps wallet signing strictly one-leaf-per-payment with no competing unconfirmed spends to reconcile. Floating change lets the wallet cap fees cleanly via `fee_max` without re-signing.
- **Residual boundary:** Wallets must size `fee_max` and `expiry_height` conservatively during congestion. If a transaction expires unconfirmed, the wallet can re-spend its unspent inputs under a fresh leaf once its synced tip reaches `expiry_height + 128`.
- **References:** [Wallet specification](spec/specie-wallet-spec.pdf), [Security of the reserve ledger](papers/specie-security.pdf).
