# Specie wallet operator guide

The desktop wallet and an automated client both ask `specie-walletd` to sign. Each
address has a finite set of one-time signing keys, called leaves. A leaf can authorize
one distinct transaction. The wallet chooses the leaf and records the transaction before
releasing its signature. An operator's job is to preserve that record and to recognize
when a payment's outcome is uncertain.

## Before receiving funds

1. Create the wallet on the intended network. Write down the recovery phrase privately.
   Keep the phrase, wallet passphrase, and RPC cookie out of agent prompts and logs.
2. In **Settings → Backup location**, choose a folder that survives loss of this machine.
   Check **Auto-save**. For a synced folder, verify from the destination that the encrypted
   vault arrived. A successful local save can precede the remote upload. **Export a copy**
   also produces an encrypted snapshot. A manual copy covers payments up to that export.
3. Use **Receive** to obtain an address or invoice. Receiving consumes no signing leaves.
   To show a balance to another device or agent, use a watch-only wallet. Giving a client
   the signing wallet's RPC cookie grants access to the daemon.

## Make a payment once

In the desktop wallet, review the recipient, amount, and fee before choosing **Confirm & broadcast**.
After a timeout, open **History**. Where **Resend** is offered for the original payment,
it rebroadcasts the same transaction. Starting a new payment can pay the recipient twice.

For an agent using the current RPC interface:

1. Call `buildtx` with the recipient and amount in integer base units. For an invoice,
   keep its salt with the payment details. Present the preview for approval and retain
   its `txidPreview` with the approved request.
2. Call `send` once with those same details, including the invoice salt if supplied,
   and pass `txidPreview` as `expected_txid`. Record the returned transaction ID.
   On `TX_PREVIEW_MISMATCH`, obtain and review a new preview before asking to sign.
3. If the connection drops before the reply, record the outcome as **unknown**. Inspect
   `gethistory` and `listpending`. If you can identify the original transaction and
   it is eligible for replay, use `rebroadcast` with its transaction ID. An empty
   pending list does not establish that the request failed. If the outcome is still
   ambiguous, pause and tell the operator which payment needs reconciliation.

The current RPC has no caller-supplied payment ID for looking up a lost reply.
The preview value pins what the wallet may sign. Keep the actual transaction ID for
tracking the broadcast. Use `specie-wallet-cli help <method>` for parameters and units.

## When the chain changes or a backup is needed

| What you see | What to do |
|---|---|
| An outgoing payment disappears after a reorg or drops from the mempool | Look up the original transaction. It can still confirm while valid. Keep its inputs reserved and use exact replay if eligible. After consensus expiry the wallet can release still-unspent inputs at the synced tip `expiry_height + 128`. Confirm that a replacement is still owed before paying again. |
| A configured vault is missing, or a backup write failed | Keep the data directory intact. Reconnect the configured folder or restore its latest authenticated copy to the path walletd reports. Preserve all replicas if several devices are enrolled. Reconcile the original payment before attempting another. |
| Only the phrase or an older vault survives | A synced scan can find coins. It cannot reveal a signature that was never published. A genuine vault can also predate the last signature. Preserve surviving records and follow the recovery procedure for your device configuration. An agent should stop on a recovery warning and report it to the operator. Leave `allow_recovery_risk` unset for unattended payments. |
| You are moving the signer to another machine | Preserve the current vault and signing records before the move. Keep the old signer stopped during a sole-device handoff. If another signer will remain active, follow the current enrollment procedure for disjoint signing ranges. |

For device-specific steps, including a missing vault and sole-device recovery, see
[Wallet restore and node trust](restore-trust-model.md). For initial daemon setup, see
[Creating a wallet](../../README.md#creating-a-wallet).
