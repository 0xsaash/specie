# Wallet restore: what the wallet trusts its node for

The wallet talks to one node and does not validate blocks itself. This page explains what that
means after a restore from the recovery phrase, and when receiving payments.

## Opening a seed on a second network or device

On a given OS user account, walletd reserves each seed for its first network, across all wallet
directories and wallet accounts. The reservation lives in `~/.specie-wallet-installation`, outside
the data directory. `SEED_NETWORK_MISMATCH` means the seed is already registered for another
network. Use the original network for that seed and a separately generated seed for the other network.

If you copy or move a signing wallet directory without a planned handoff, opening it reports
`DEVICE_TRANSFER_REQUIRED` with the new installation ID. The path, filesystem and directory inode
identify the local directory, and concurrent multi-device enrollment (`enroldevice`) is not
supported in the single-signer launch protocol.

- If the original signer still functions, move signing authority with a verified planned handoff
  (`importmnemonic prepare_handoff=true` → `previewhandoff` → `stagehandoff` → `retirehandoff` →
  `activatehandoff`, described below).
- If the original signer was lost, evacuate funds to a fresh seed through the disaster-recovery
  flow (`importmnemonic recovery_destination=<addr>` → `previewrecoverysweep` → `reviewrecoverysweep` →
  `signrecoverysweep`), importing any passive backup for exact replay of recorded batches and exclusions.
- If you moved or restored your **only** signing wallet on a synced node with no foreign grants,
  lock any wallet processes using the seed and run `importmnemonic` with the original phrase,
  passphrase and `sole_device=true`. The import scans both branches, saves the signing floors,
  and starts the post-restore cool-down. Once it succeeds, the new ticket is primary and earlier
  tickets on this installation are retired. Keep older copies offline. A failed scan leaves the
  new directory ineligible to sign, and any recorded foreign or partial grants refuse reclaim
  with `SOLE_DEVICE_CONFLICT`.

These checks cover one OS user's
installation and ordinary directory copies. A separate installation opening only a mnemonic has
no record of the first installation's network. Rolling back or cloning the entire OS account,
including its installation state, can also remove the evidence used to distinguish copies.

## When a wallet's configured backup vault is missing

If unlock reports that the configured signing-range vault is missing, keep the wallet data
directory intact. Re-importing the same recovery phrase in that directory preserves the device's
signing records and retries the same unlock. It still needs the backup file.

1. If the vault is on an external drive or in a synced folder, reconnect it at its original
   location and wait for the file shown in the unlock error to become available locally.
2. If the file was lost, restore the latest authenticated backup for this wallet to that exact
   path. The default private file is `vault.bin` in the data directory; a selected backup folder
   holds a writer-specific file for this wallet account, network and installation.
3. Retry unlock. The wallet authenticates its backup with a key derived from the seed and merges
   its signing records with the local records. Overlapping claims keep the affected branches frozen.

If every copy of the backup and local state is permanently lost, use the disaster-recovery band
to evacuate remaining funds to a fresh seed.

## Selecting a backup folder

Unlock the wallet and use `vaultsetlocation` in Settings. Selecting a custom directory requires
the wallet passphrase. The wallet verifies its configured backup and saves its own file before
committing the new location in the authenticated local range record.

Each writer replaces only its own file. Unlock and signing merge the available files for this
wallet. Before sending a newly signed transaction to the node, the wallet requires a durable
save of the binding to its configured replica. If the save fails, the inputs remain bound.
Restore access to the folder and use exact rebroadcast once the binding has been backed up.
A successful save confirms a local write. Your sync client determines when other devices see it.

## Signing limits per address

Payments use leaves 0–48,127. A sweep to the wallet's change address can also
use leaves 48,128–49,151. Leaves 49,152–65,535 are reserved for disaster
recovery. Reaching that band stops fresh payment and end-of-life signatures.
An existing grant keeps its recorded indices. Its usable leaves depend on the
purpose of the transaction.

## Spending after a restore

During phrase recovery, importing an authenticated vault can recover its recorded
payments for exact replay. It also keeps their signing leaves reserved. A recent
block hash and an unseen writer sequence cannot establish that the backup
includes the last payment. Importing it does not clear the restore restrictions.

Restore from a recovery phrase through `specie-wallet-cli importmnemonic` (the CLI prompts for the
phrase and the new passphrase; it never takes those values as arguments) or through the same
`importmnemonic` JSON-RPC on `specie-walletd`.

A wallet restored from its recovery phrase alone, without its binding vault, has lost its local
record of which one-time keys it has used (`used.dat`, the bindings and `keys/highwater`). It
rebuilds that record by scanning the blocks of the node it is connected to (`ScanRecoveryView`,
`recovery_scan.h`). Four signals come from that one node, with no cross-check:

| Signal | Source | Protects |
|---|---|---|
| Restore fence | `highest_leaf_used(owner)`: the highest on-chain `leaf_index` per owner | The key cursor must move past every consumed leaf |
| Chain floor | One past the highest confirmed signing leaf seen for the address in this device's ranges | Anti-rollback floor for the leaf cursor |
| Freshness tip | `tip_height()` and `node_network_synced` | Signing only at the network tip |
| Quarantine | `has_pending_spend` (the node's mempool) | Catching an orphaned spend still in flight |

A node that lies about the chain, whether through an eclipse or a fork that leaves out the wallet's
past spends, makes all four read empty at once. The restored wallet could then sign with a leaf the
real chain shows as already used. Reusing a one-time key lets an observer forge a spend, so this
can lose funds.

The `RECOVERY_SETTLE_BLOCKS` cool-down does not help here: it counts blocks on the node's own
reported tip, which a dishonest node can advance at will.

### Why the wallet cannot close this on its own

Closing it would need full block validation, which a light wallet does not do. Two partial checks
do not help:

- **Checking that blocks link by previous hash.** A dishonest node can serve correctly linked
  blocks with the spends removed, and a real alternative fork links correctly too.
- **Lifting the restriction after the cool-down.** The cool-down clock belongs to the node.

The real defences are an independent source (a second node) or an informed decision by the user.

### What the wallet does

1. **It refuses to spend pre-restore coins by default.** A coin from before the restore that the
   vault has not cleared is refused unless the user passes `allow_recovery_risk=true`
   (`guard_withheld_risk` in `wallet_coins.cpp`). This applies after the cool-down too, so the
   node's reported tip cannot get around it.
2. **It says why.** `RECOVERY_WARNING` and the `RECOVERY_RISK_NOT_ARMED` refusal state that the
   fence, floor, tip and quarantine all trust the node, and ask the user to verify independently
   before allowing the spend.
3. **Independent confirmation is up to the user.** Connect the wallet to a fully synced node you
   trust, or compare the recent chain and spend history with another source before spending
   pre-restore coins. A block explorer gives a second view, but not a proof.

Running your own fully synced node gives you an independently validated active chain.
Even that node can lack an unpublished payment or a payment from a discarded fork.
Keep the signing journal and authenticated backups when you replace a device.

### Looking up a payment after a timeout

On a single signing wallet, assign a unique `payment_id` before the first `send`.
Keep it with the approved recipient, amount, fee, selected coins, invoice salt, and
`expected_txid` from the reviewed preview. Reuse the same arguments on every retry.
The wallet records the ID and those terms when it reserves the inputs, before signing.
Reusing the ID with different terms returns `PAYMENT_ID_CONFLICT`.

For example, an operator or agent can look up an order after a timeout with
`specie-wallet-cli getpaymentstatus invoice-42`. The wallet must be unlocked.
The response gives the original transaction ID even if the node is offline.

| Status | What the caller can conclude |
|---|---|
| `recorded` | The wallet reserved the payment. Network or input-slot evidence is incomplete. |
| `unobserved` | The connected node’s current chain and mempool do not show the reserved transaction. |
| `pending` | The connected node reports the transaction in its mempool. |
| `confirming`, `settled` | The wallet observed inclusion. A reorg can change the reported status. |
| `expired`, `replaced` | The wallet observed expiry or a conflicting confirmed spend. Keep the ID with the original transaction. |

For a known ID, retrying `send` retrieves its reservation without submitting another payment.
Use `rebroadcast` with the original transaction ID when exact replay is appropriate.
If a binding lacks the original input slots, a later coin with the same commitment
cannot establish what happened to that payment. The wallet can still report a
mempool or chain sighting. To reconstruct the wire it needs the original slots
and exactly one reserved leaf for each input owner. Missing slots, a missing or
extra owner, or two leaves for one owner make the saved wire the only replay option.

A timeout or an unobserved payment is a reason to check that reservation again.
Issuing a fresh ID would describe a separate payment.

A restored wallet can look up IDs present in its authenticated records. If an ID is
missing, `PAYMENT_ID_HISTORY_INCOMPLETE` means an older backup may have omitted it.
Check the original payment records before deciding what happened. An agent should
return this result to its operator. On an intact wallet, `PAYMENT_ID_UNKNOWN` means
there is no local reservation for the supplied ID.

### Giving an agent observation access

Start `specie-walletd` with `--observer-cookie` to issue a separate credential
at `<datadir>/.observer.cookie`. Give the agent only this file, through its
secret store or a read-only mount. Keep the wallet directory, the operator’s
`.cookie`, and the passphrase outside the agent’s filesystem access. The RPC
permissions apply to the credential the client presents.

An observer can call `getinfo`, `getbalance`, `gethistory`, `getpaymentstatus`
and `listpending`. Balance, history and status by payment ID require an
unlocked wallet. Polling leaves the idle-lock timer alone. A balance or
history query can refresh the wallet scan. The daemon returns HTTP 403 for
a method outside this list and rejects an entire batch containing one.

Point the CLI at the agent’s copy of the cookie to check a payment.

```sh
specie-wallet-cli --rpccookiefile=/run/secrets/specie-observer getpaymentstatus invoice-42
```

Each daemon start with the option issues a new cookie. Refresh the agent’s copy
after a restart. To revoke access, restart the daemon with the option omitted.

### Giving an agent a spending allowance

On the ordinary single-signer wallet, the operator can start `specie-walletd`
with `--delegated-payments=5000000,20000000,86400`. This example allows
5,000,000 base units per payment and 20,000,000 in any rolling 86,400
seconds. A payment uses the recipient amount plus its maximum signed fee.
A payment exactly at either cap qualifies. The wallet rejects an excess
with `DELEGATED_PAYMENT_LIMIT` or `DELEGATED_WINDOW_LIMIT`.

Give the agent the owner-readable `<datadir>/.delegate.cookie` through its
own secret store. It authorizes only `send` and `getpaymentstatus`. Only
the operator can unlock the wallet, manage backups, hand off a device,
quote or perform recovery, rebroadcast, or change the configured caps.
The daemon checks every method in a batch before executing any of them.

Persist the payment ID and authorized terms before calling `send`. The
signer reserves the charge with the payment ID before signing, including
when concurrent calls arrive. A timeout, restart, reorg or lost broadcast
reply leaves that debit in its original window. Retrying the same terms
under the same ID returns the original transaction ID. An incomplete
restored history blocks new identified payments.

The window uses whole seconds on the daemon clock. A charge leaves the
window when its age reaches the configured duration. A clock behind a
recorded charge blocks new delegated payments. To rotate the credential,
restart with the option enabled and replace the agent's copy. To revoke
it, restart with the option omitted. Changing credentials or limits keeps
the signing wallet's existing reservations.

### Preparing the receiving installation for a planned move

Keep the original signer available. On a separate installation, start the wallet
daemon with a fresh data directory on the same network and use its setup mode.
Run the following command against that receiving daemon.

```sh
specie-wallet-cli --named importmnemonic prepare_handoff=true
```

The CLI prompts the operator for the phrase and a new local passphrase. Keep
both out of agent prompts and command arguments. The receiving daemon returns its network, account,
`destination_id` and `receiver_request`. Repeating preparation in the same directory
for the same account returns the same ID and request. The receiver stays locked
across restart, including if its directory is copied.

Confirm the destination ID directly on the receiving device. On the original
wallet, preview the move using that ID and the request from preparation.

```sh
specie-wallet-cli previewhandoff "$destination_id" "$receiver_request"
```

Check the returned network, account, destination ID and `receiver_verified`.
A value of `true` means the request authenticated under this wallet's seed
and matched all three fields. An ID-only preview returns `false`. Anyone with
the phrase can produce a request, so the operator's destination check matters.
Preview requires the installation to have admitted a signer only for this account
and ticket. Closing another signer preserves its entry. An older installation
with unknown signing-account history can continue spending but cannot establish
coverage for a planned move.
The preview checks the current account's signing journal, address floors, payment
holds, and cached payment wires. `cached_payments` counts the checked wires,
including a payment whose broadcast reply was lost. `paid_invoices` counts
known paid output commitments. If an older payment has neither its original
input slots nor its cached wire, preview requires a synced node to verify
that payment has settled. The original remains the signer during review.
Keep it until the replacement has been activated and checked.

To stage the reviewed account on the original wallet, run the following command.

```sh
specie-wallet-cli stagehandoff "$destination_id" "$receiver_request"
```

The result contains the encrypted snapshot in `blob_hex` and its `transfer_id`.
The original keeps one package in `handoff.stage`. To retrieve that exact
package after a restart or a later payment, supply the ID as the third
argument. With two arguments, the wallet stages its current state. Changed
state or a different verified receiver replaces the previous package.
Staging leaves the original signer active. After verifying the destination and
transfer ID, the operator re-authenticates with `retirehandoff` on the source
and delivers the complete result to `activatehandoff` on the prepared receiver.
`specie-wallet-cli` prompts for the passphrase without echo for both calls (and
for `vaultsetlocation` when targeting a custom directory) and refuses a
passphrase on the command line.
The source durably retires before returning the activation authority. If
delivery is interrupted, repeat the same retirement request to retrieve it.
On the receiver, exact redelivery preserves later payments. Unlock the
activated receiver and check its wallet before disposing of the source.

### Reviewing an evacuation batch

After the wallet has scanned the synced node, the operator can request
an unsigned quote for one funded source address and one independently controlled
destination.

```sh
specie-wallet-cli previewrecoverysweep "$source_address" "$destination_address"
```

Check the network, account, source address and every entry in `outputs`.
Each `minimum_units` is the receiving amount at the quoted maximum fee.
`fee_ceiling_units` is the total fee ceiling for this batch.
The wallet rejects destinations it recognizes as its own.
The operator still needs to verify control of the independent destination.

`inputs` lists the selected coin instances. `remaining_inputs` counts all live
instances outside this batch, including `pending_inputs`. A mempool spend
against a member of an equal-commitment group holds the whole group. If a node
read fails or the quoted tip changes, refresh the scan before using the quote.

When every selected input has a distinct known slot, the result includes a
`quote_id` and lists the original `input_slots` in input order. Save the ID
with the batch you reviewed. Pass it as the third argument to check the review
again.

```sh
specie-wallet-cli previewrecoverysweep "$source_address" "$destination_address" "$quote_id"
```

The ID covers the scanned block hash and height, the proposed expiry, coins and
slots, receiving outputs, fee ceiling, and recovery observations and payments
for this source. A new block or a change to any of those details requires a
fresh review. On `RECOVERY_QUOTE_CHANGED`, request a new quote and compare it
before proceeding. An empty batch or one with missing or duplicate slots gives
an estimate without a review ID. Rechecking an ID grants no spending authority.

The quote records newly observed recovery indices. It allocates no new leaf and
broadcasts no transaction. A positive `known_recovery_leaves` count is evidence
of prior recovery use or reservation for that source. A zero count leaves first
use unverified. An ordinary backup can carry a known freeze even when it contains
only one side of the conflicting payment history. Import retains that freeze.

`recorded_payments` lists the journal's v1 payments bound to recovery leaves of the
selected source address on this network. Each entry gives the leaf, transaction
ID, original receiving addresses, expiry height, and observed payment status.
The original addresses can differ from the destination in the current quote.
Check them and the payment status before requesting an exact replay with
`rebroadcast <txid>`. That command checks the wire for the prospective block.
An observation or standalone reservation contributes to `known_recovery_leaves`
without adding a payment. A passive backup can omit later batches.

### Opening a replacement wallet for disaster recovery

Start a fresh local wallet directory with the operator console enabled. Use
`importmnemonic` with the named `recovery_destination` argument and your
secure phrase and passphrase prompts. For example, run
`specie-wallet-cli --named importmnemonic recovery_destination="$destination_address"`. On the daemon terminal, compare
the complete receiving address with the independently backed-up destination
wallet, check the network and account, and enter the displayed `PIN` challenge.

Before recording the destination, the wallet checks both address branches of
account 0, the requested account and every account in the installation record.
It probes at least the first four indices on each branch and continues discovery
past touched addresses. Spent payments and immature rewards count. A phrase
cannot identify every unused address the operator might have derived outside
those accounts or beyond the scan gap. Verify the destination on an independent
receiving wallet. The installation fixes the destination for
all accounts of the seed. Each account uses its own directory. On restart,
`walletunlock` reopens the same recovery-only wallet and `getinfo` displays
its destination. Wait for the tracker to sync or run `rescan` before requesting
a new quote. Copying that directory does not transfer its authority.
The recovery wallet can display its current address. It refuses to issue receiving addresses or invoices, export a vault writer snapshot, or make an ordinary payment or end-of-life sweep.

Use `vaultimport` to add records from an authenticated passive backup. It can
supply an eligible exact replay or identify previously reserved leaves. A new reservation requires a separate terminal confirmation.

### Confirming a recovery review on the operator terminal

To inspect a recovery batch after device loss, start `specie-walletd`
in the foreground on a terminal you control, with
`--recovery-console` in addition to your usual options. Keep that terminal
and the operator cookie outside the agent's access. From a second terminal,
use the operator cookie to request review of a saved quote.

```sh
specie-wallet-cli reviewrecoverysweep "$source_address" "$destination_address" "$quote_id"
```

The daemon displays the full quote on its own terminal. Verify independent
control of every receiving address, the minimum amounts and the fee. Check
the recorded payments for an eligible exact replay before considering another
batch. Use the code shown on that terminal to record your decision.

- Choose `FIRST` only if you know this seed has had no previous or concurrent
  recovery. A quiet chain and a zero count cannot establish that history.
- Choose `REPEAT` in the review if an earlier recovery may have been
  interrupted. It acknowledges a potentially missing reservation. When
  `account_recovery_observed` is true, the review requires that answer even
  if this source's count is zero. On `signrecoverysweep`, `FIRST` and `RESUME`
  are refused without verified local journal coverage; fresh signing requires
  explicit `REPEAT` confirmation on `--recovery-console` and durably retains
  blind-repeat status across later batches, restarts, and handoff checks.

Any other answer cancels. The wallet also cancels on lock or after 90 seconds.
After confirmation it checks the quote again. A changed batch requires a new
review. A successful response identifies the quote and the operator's decision
for this call. It creates no reusable approval, leaf reservation or payment.

### Signing a recovery sweep

After checking the preview, request the exact batch from the operator CLI.

```sh
specie-wallet-cli signrecoverysweep "$source_address" "$destination_address" "$quote_id"
```

The foreground terminal displays the transaction ID, source, destination,
amounts, fee ceiling and expiry. Enter the displayed `FIRST` challenge only
if you know this seed has had no previous or concurrent disaster recovery.
For later batches, `RESUME` requires this installation's intact signing journal
or a destination-bound handoff from a recovery installation that has retired.
Check the full destination on the independently backed-up receiving wallet
each time. The daemon rechecks the quote after you answer.

A new batch reserves one leaf per input address and records its original
transaction and slots before signing. Keep the returned transaction ID.
`broadcast` means the node acknowledged submission. `recorded` means the
reservation exists and delivery still needs checking. Retrying the same
source, destination and quote ID returns that receipt. Check the transaction in `recorded_payments` with `previewrecoverysweep`.
Use `rebroadcast` for eligible exact replay.

If the local recovery journal itself is missing or unusable, the wallet refuses
all fresh signing with `RECOVERY_JOURNAL_UNVERIFIED` and permits only exact
replay of recorded batches. If a usable recovery-only installation has prior
disaster-recovery evidence without matching local coverage (for example after an
earlier recovery device died mid-sweep), the wallet refuses `FIRST` and `RESUME`
with `RECOVERY_BLIND_REPEAT_REQUIRED`. Import any surviving passive backup and
replay eligible recorded batches with `rebroadcast` first. To sweep remaining
unbatched coins, confirm `REPEAT` on the `--recovery-console` foreground
terminal after reviewing the remaining disaster-band leaf count and collision
warning; the signer excludes every known on-chain, mempool, and backup disaster
leaf, draws uniformly from the remaining disaster band, records the new
reservation before signing, and durably preserves blind-repeat status so later
batches also require `REPEAT` and verified recovery handoff stays refused.
Restoring both the operating system's installation record and the wallet
directory from an old snapshot also loses that evidence. Treat that situation
as an interrupted recovery.

For a planned move, prepare a receiver, stage the recovery handoff and retire
the source before activating the receiver. Check the pinned sweep destination
in `previewhandoff`. The receiver retains that destination and recovery-only
role. Unlock a handoff receiver before exact replay so it can authenticate its role.
As with ordinary handoff, the transfer must cover the seed's admitted
signing accounts.

### Reading recovery observations

The `rescan` result includes `observed_recovery_leaves`, the number of distinct
recovery-band indices found on this wallet’s addresses in the scanned chain and
mempool. The signing journal retains earlier observations when a later scan
returns zero. Encrypted vault exports include these reservations, and import takes
the union with local observations. An observed index can rule out a future leaf
choice. Only a complete payment binding can support exact replay.

## Receiving

The same applies to incoming payments, with no confirmation step because nothing is signed.

- **What the wallet checks:** only that each block the node serves has the hash and height the same
  node reported (`verify_block_identity`). That shows the node is consistent with itself, not that
  it is honest. No proof of work, header chain or consensus rule is checked.
- **The exposure:** whoever runs the node, or eclipses it, or sits in the middle when the wallet
  was started with `--allow-insecure-node-rpc`, can serve a made-up chain that pays the wallet.
  After six made-up blocks the payment shows as confirmed. The same node can also hide the
  wallet's real transactions.
- **What limits it:** by default the wallet only accepts a node on the local machine, and refuses
  a remote plaintext endpoint without that flag. A wallet connected to your own fully synced,
  well-connected node is not exposed. Signing is refused while the node is in initial block
  download, while its headers are ahead of its blocks, or while it has fewer than `min_peers`
  connections.
- **What the wallet shows:** `getinfo.node` reports the node's own view of its state (endpoint,
  whether it is local, `initialblockdownload`, blocks, headers, connections, the `min_peers` floor
  and `network_synced`) together with a fixed sentence about what it trusts. The interface shows
  this beside the balance and on the invoice screen.
- **Independent confirmation** works as for restores: if the node is not yours, compare the recent
  chain and payment history with another trusted source before treating a payment as final.
