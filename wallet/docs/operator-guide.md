# Specie wallet operator guide

The desktop wallet and an automated client both ask `specie-walletd` to sign. Each
address has a finite set of one-time signing keys, called leaves. A leaf can authorize
one distinct transaction. The wallet chooses the leaf and records the transaction before
releasing its signature. An operator's job is to preserve that record and to recognize
when a payment's outcome is uncertain.

## Before receiving funds

1. Create the wallet on the intended network. Write down the recovery phrase privately.
   Keep the phrase, wallet passphrase and operator RPC cookie out of agent prompts and logs.
2. In **Settings → Backup location**, choose a folder that survives loss of this machine.
   Check **Auto-save**. For a synced folder, verify from the destination that the encrypted
   vault arrived. A successful local save can precede the remote upload. **Export a copy**
   also produces an encrypted snapshot. A manual copy covers payments up to that export.
3. Use **Receive** to obtain an address or invoice. Receiving consumes no signing leaves.
   A watch-only wallet can display the balance on another device. For an agent observing
   this daemon, enable `--observer-cookie` and provide its `.observer.cookie` through a
   secret store. Keep the data directory and operator cookie inaccessible to the agent.

## Make a payment once

In the desktop wallet, review the recipient, amount, and fee before choosing **Confirm & broadcast**.
After a timeout, open **History**. Where **Resend** is offered for the original payment,
it rebroadcasts the same transaction. Starting a new payment can pay the recipient twice.

### Give an agent a spending limit

Start the ordinary single-signer daemon with, for example,
`--delegated-payments=5000000,20000000,86400`. This authorizes up to
5,000,000 base units per payment and 20,000,000 over a rolling 24 hours.
Both caps include the maximum signed fee. Give the agent its own secret
containing `<datadir>/.delegate.cookie`. Its two methods are `send` and
`getpaymentstatus`. The operator unlocks the wallet and controls the
limits, backups, exact rebroadcasts, handoffs and disaster recovery.

1. Before sending, persist a unique `payment_id` (1–128 bytes) with the recipient,
   integer amount and payment options. Keep any invoice salt. If the operator
   approved a `buildtx` preview, include its `txidPreview` as `expected_txid`.
2. Call `send` with that ID and those terms. Save the returned transaction ID.
   A reservation consumes the allowance before signing. Payments awaiting a
   reply or confirmation still count. `DELEGATED_PAYMENT_LIMIT` and
   `DELEGATED_WINDOW_LIMIT` indicate which cap prevented a new reservation.
3. After a timeout, restart or reorg, call `getpaymentstatus` with the original ID.
   Retry `send` with the same ID and terms to retrieve the existing receipt (`status: recorded`);
   retrying returns the recorded txid without rebroadcasting, so use `rebroadcast` if the
   original transaction still needs network delivery.
   A changed request under a reserved ID returns `PAYMENT_ID_CONFLICT`.
   On `PAYMENT_ID_HISTORY_INCOMPLETE`, take the original records to the operator.
   A new ID authorizes another payment. The operator can use `rebroadcast` for
   eligible exact replay of the original transaction.

Rotate access by restarting the daemon with the allowance enabled and
replacing the agent's cookie. Revoke it by omitting the option on restart.
A cookie change, a lost reply or a reorg preserves the original charge until
its window ends. Use `specie-wallet-cli help send` for payment parameters.

## When the chain changes or a backup is needed

| What you see | What to do |
|---|---|
| An outgoing payment disappears after a reorg or drops from the mempool | Look up the original transaction. It can still confirm while valid. Keep its inputs reserved and use exact replay if eligible. After consensus expiry the wallet can release still-unspent inputs at the synced tip `expiry_height + 128`. Confirm that a replacement is still owed before paying again. |
| A configured vault is missing, or a backup write failed | Keep the data directory intact. Reconnect the configured folder or restore its latest authenticated copy to the path walletd reports. Preserve all replicas if several devices are enrolled. Reconcile the original payment before attempting another. |
| A normal signing device was lost | Preserve the phrase and surviving encrypted backups. A synced scan discovers funds. For a first disaster recovery, prepare a separate wallet with a backed-up fresh seed, verify its receiving address and use the operator terminal for `FIRST` only if no prior or concurrent recovery took place. |
| A disaster sweep was interrupted | An intact recovery installation or a retired recovery handoff can continue with `RESUME`. A passive backup can supply recorded batches for eligible exact replay. If the latest journal was lost, fresh signing returns `RECOVERY_BLIND_REPEAT_REFUSED`. Report unresolved funds to the operator. |
| You are moving the signer to another machine | Prepare the receiver, verify its destination ID, stage the current snapshot, retire the source and activate the receiver with the retirement result. Keep the source records through successful activation. Concurrent enrolled wallets have a separate range-grant procedure. |

For payment statuses and step-by-step recovery, see [Wallet restore and node trust](restore-trust-model.md).
For initial setup, see [Creating a wallet](../../README.md#creating-a-wallet).
