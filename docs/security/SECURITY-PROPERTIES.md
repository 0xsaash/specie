# Specie Security Properties

This document states invariants and security assumptions corresponding to the
[Specie consensus specification](../spec/specie-data-structures-spec.tex). It is informative
and adds no acceptance rule. Protocol terms have the meanings defined in that specification.

Claims involving signatures, proofs or hash binding are conditional on the relevant cryptographic
assumptions and verifier configuration. Formal proof coverage and production correspondence are
tracked in the [reject coverage record](../../formal/docs/reject-coverage.md).

For `INV-SUPPLY`, let $S$ be the live-coin state, $Q$ the unmatured-coinbase ring,
$\operatorname{balance}[c]$ the reserve of registered chain $c$, and $n_{v3}(h)$ the number
of registrations in block $h$.

<a id="inv-supply"></a>
## INV-SUPPLY — Supply

Starting from empty genesis balances, at height $n$,

$$
\sum_S a+\sum_Q a+\sum_c\operatorname{balance}[c]
=\sum_{h=1}^{n}\bigl(\operatorname{emis}(h)-\operatorname{burned}(h)\bigr),
$$

where

$$
\operatorname{burned}(h)
=\sum_{\mathit{tx}\in h}\operatorname{realized\_fee}
+n_{v3}(h)\,\mathrm{REGISTRATION\_FEE}.
$$

The left side counts live coins, unmatured coinbase value and per-chain reserves.
Security fees and release fees transferred to coinbase are not burns.

<a id="security-fee-base"></a>
## Security-fee base — Gross consumed value

The security fee is assessed on the sum of real input amounts. This includes value
returned as change and value moved during consolidation. General self-payment cannot be
identified without linking owners, while subtracting the positional floating output
would let a transaction avoid the charge by routing value through that output. Wallets
therefore calculate and disclose the security fee from gross inputs. The congestion fee
remains a separate, size-based burn.

<a id="inv-provenance"></a>
## INV-PROVENANCE — Provenance

Every occupied live-coin slot originates from a matured coinbase, a valid transaction
output or a verified release. A forward transition removes it only through a valid
spend. Disconnect restores the preceding state.

<a id="inv-fixed-r-independence"></a>
## INV-FIXED-R-INDEPENDENCE — Fixed-parent independence

Every transaction input in a block is authenticated against the same parent state
root. An output created in a block cannot be spent in that block, and no input slot is
consumed more than once in the block.

<a id="inv-state-capacity"></a>
## INV-STATE-CAPACITY — State capacity

Spent slots become reusable in the following block. `CAPACITY` therefore bounds
simultaneous state occupancy, not cumulative insertions.

Let $U$ be terminal issued supply. Multi-output transactions, version-2 bridge lock change
outputs and releases create only `FLOOR`-qualified coins, while a one-output transaction cannot
increase the live coin count. Floor-exempt coinbase outputs introduce at most `MAXCB` lineages at
each non-genesis height. Hence the current parameter budget at `HIST_MAX_HEIGHT` is

$$
\left\lfloor\frac{U}{\mathrm{FLOOR}}\right\rfloor
+\mathrm{MAXCB}\cdot\mathrm{HIST\_MAX\_HEIGHT}
=1{,}033{,}551{,}927<2^{30},
$$

leaving 40,189,897 slots. The artifact generator also requires this margin to exceed
the real-segment budget of one maximum-class block, covering P3's one-block reuse delay.

<a id="inv-exactness"></a>
## INV-EXACTNESS — Exact committed transition

For a node-validated block, the header's `payloadRoot` commits to the canonical
payload items. The proof binds `executionRoot` and the state, ring, registry and
nullifier transitions to the header, covering maturation, transactions, releases
and ring replacement. Registered anchors remain unchanged. Native validation
must check `payloadRoot` against the executed body's payload; the aggregate
proof alone does not establish that binding. A proof-trusting client that verifies only the chain
aggregate therefore relies on native validators, or its own payload check, to bind `payloadRoot`
to the executed body.

<a id="inv-continuity"></a>
## INV-CONTINUITY — Chain and aggregate continuity

Each block enters with its parent’s state, ring, registry and nullifier roots. The
aggregate threads those roots, header identifiers, heights and cumulative work from
the configured genesis values.

<a id="inv-canonicity"></a>
## INV-CANONICITY — Valid greatest-work selection

Among eligible connected prefixes, fork choice ranks exact cumulative work

$$
\operatorname{cum\_work}
=\sum_{h=1}^{n}\left\lfloor\frac{2^{256}}{\operatorname{target}_h+1}\right\rfloor,
$$

where each target is decoded from that header’s `nBits`. Work does not excuse a failed
validity rule.

<a id="inv-bitcoin-finality"></a>
## INV-BITCOIN-FINALITY — Anchored history

After a node accepts a Bitcoin anchor at height $H$, its durable finality floor is at
least $H$ and it never activates a branch that disconnects a block at or below $H$.
Anchor acceptance requires Bitcoin-mainnet inclusion and confirmation, equality
with the node's own natively validated block identifier at $H$, and at least six validated
Specie successors of that block (the active chain extends to height at least $H+6$). Progress of the floor requires
an anchor publisher and Bitcoin visibility; neither is required for block validity.

The publisher and sidecar supply anchor observations, not authority to raise the
floor. The node verifies transaction inclusion and confirmation depth on its
valid, greatest-work Bitcoin-mainnet header chain, checks the commitment against
its own active Specie block at that height, then rechecks both conditions when
raising the floor. It persists the new floor before relying on it. Bitcoin
header verification begins at a configured checkpoint, whose earlier history
the node cannot establish from later headers alone. An anchor does not switch
the active branch, skip native block validation or automatically lower an
established floor after a Bitcoin reorganization.

This is a local guarantee. Cross-chain settlement assumes economically relevant validating
nodes converge on the same native-valid prefix before finalizing it. Equal floor heights alone do not
identify the same history. Finalization additionally requires a minimum Specie depth: the floor
rises to $H$ only once the active chain extends at least six blocks beyond $H$, rechecked
atomically before persistence, with a pending anchor reconsidered as the chain advances. This is
a block-depth eligibility rule, not a wall-clock delay --- a catching-up node satisfies it
immediately on buried history, while a freshly mined tip must first accrue the depth. It bounds
but does not remove the residual: a partition outlasting the depth, or a short finalization race,
can still leave conflicting floors, which is why convergence of the relevant nodes before pinning
remains assumed.

<a id="inv-peg-loss-cap"></a>
## INV-PEG-LOSS-CAP — Per-chain reserve loss cap

A release from chain $c$ debits only $\operatorname{balance}[c]$, which cannot become
negative. Starting from a zero reserve, cumulative gross releases, including
the release fees paid to coinbase, cannot exceed cumulative locks into that
chain on the same branch.

The per-release gross cap is `MAX_RELEASE_AMOUNT = 1,000` coins, including the producer release
fee. With at most `MAX_BRIDGE_PROOFS = 32` bridge operations per block (across up to
`MAX_RELEASE_BATCHES = 4` batch release proofs), any contiguous interval of `N` blocks on one
branch releases at most `N * 32,000` coins gross across all pools. This is not a wall-clock limit,
adds no automatic stop and cannot prevent eventual depletion; a pool holding at most the block
bound can still be drained in a single block.

<a id="inv-no-replay"></a>
## INV-NO-REPLAY — Release no-replay

A chain-separated nullifier key is inserted at most once along a forward branch. Each
accepted insertion proves absence against the carried nullifier state. Only disconnect
can undo an insertion. The registered foreign verifier binds each admissible burn to
its prescribed nullifier.

<a id="transaction-signing-domains"></a>
## Transaction signing domains

Under signature unforgeability and the transaction-hash binding assumptions, a signature for
one configured `(network_id, fork_id)` pair does not authorize the transaction under a different pair.
This does not prevent replay by a chain that deliberately adopts the same pair. Domain changes do not
select the canonical chain or establish finality. Wallet leaf-use accounting must span every domain
sharing an XMSS owner: signing a changed-domain digest requires a fresh leaf.

<a id="wallet-derivation-separation"></a>
## Wallet derivation separation and bridge nonce

Wallet tag Words have a first limb at least `0x424E4345`; leaf and index data Words start below
`2^16`. The address path Word is the exception: at path `(0,0,0)` it equals
`dw(DOM_DRV)`. That equality names the address-seed derivation itself. The wallet rule forbids an
additional `h2(master, dw(t))` tag derivation, which would make the exception an alias if
`t = DOM_DRV`. Other tag derivations use the address seed as their first input, or the second
BIP39 seed half for the vault key. This is a statement about exact hash preimages, subject to the
hash's ordinary binding assumption.

Version-2 lock transactions publish both `dest` and `nonce`; the nonce supplies no destination
confidentiality. The wallet derives it from the first input's address seed **and leaf**, so
separate leaves of one address do not intentionally reuse a nonce. Specie consensus does not
enforce nonce uniqueness. A spend layer whose mint anti-replay key is based on the lock's
`(amount, mint_commitment)` pair must specify how it handles distinct locks with the same pair;
the current wallet derivation prevents a conforming signer from creating that duplicate through
ordinary leaf reuse.

The secret `sk_seed`, the public `kp_tree` (hence every leaf's `kp_seed`), the output and
recipient salts and the vault key all descend from one `base` (or, for the vault key, the second
seed half) under distinct domain tags. Modelling `h2` as a random oracle, equivalently a PRF keyed
by `base`, distinct domain inputs yield independent outputs, so the public randomizer and the
public salts give no advantage in predicting `sk_seed`; sharing `base` does not weaken the secret.
`kp_seed` differs per address because `address_seed` does, preserving the multi-target separation
of the WOTS+ security argument. The BIP39 step is the only lossy reduction in the derivation: the
sixteen `u32` limbs of the two seed halves are each reduced modulo `p < 2^31`, losing about one bit
each, roughly 16 of 512 bits, which does not bound `master`, a 372-bit hash output. The
`address_seed` round-trip through `ser` and `field` is exact (all limbs are canonical).
The vault key `h2(field(bip39[32:64]), dw(DOM_VLT))` keys `h2` on the second seed half as a first
argument; its other uses are as `master`'s second argument and in the unsealed local seed
fingerprint `keys/seed.fp` (`h2(field(bip39[0:48]), field(bip39[48:64] || 0^31 || 0x5D))`, used by
`walletd` for same-seed re-import detection). All three pairings have distinct inputs (a collision
between `vault_key` and `master` or `seed.fp` requires matching structured constants, negligible
for a PBKDF2 output). The first half would have been strictly worse: it already keys `h2` as
`master`'s first argument.

The mnemonic and complete owner history recover funds because creating transactions publish
each coin's opening. They do not prove that an apparently unspent one-time leaf never signed:
an unconfirmed, orphaned or expired transaction can leave no active-chain trace. The durable
binding record supplies that fact; losing a draft known never to have been released is different
from losing a binding for a signature that might still circulate. Seed-only restoration therefore
requires the wallet's restore fence before any new signature.

<a id="inv-registration-immutability"></a>
## INV-REGISTRATION-IMMUTABILITY — Immutable registration parameters

Balance changes and sorted-pointer splices preserve a registered chain’s parameters
and static anchor.

<a id="inv-registry-permanence"></a>
## INV-REGISTRY-PERMANENCE — Forward permanence

Forward transitions never delete registry entries. Disconnect reverses the mutations
of the disconnected block.
