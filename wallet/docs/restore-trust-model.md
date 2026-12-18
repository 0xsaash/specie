# Wallet restore: what the wallet trusts its node for

The wallet talks to one node and does not validate blocks itself. This page explains what that
means after a restore from the recovery phrase, and when receiving payments.

## When an enrolled wallet's vault is missing

If unlock reports that the configured signing-range vault is missing, keep the wallet data
directory intact. Re-importing the same recovery phrase in that directory preserves the device's
signing records and retries the same unlock. It still needs the vault.

1. If the vault is on an external drive or in a synced folder, reconnect it at its original
   location and wait for `vault.bin` to become available locally.
2. If the file was lost, restore the latest available `vault.bin` backup for this wallet to the
   path shown in the unlock error. By default this is the wallet data directory. If you selected
   a backup folder, its path is recorded in `vault.location` in the data directory.
3. Retry unlock. The wallet authenticates the vault with a key derived from the seed and merges
   its signing records with the local records. Overlapping claims keep the affected branches frozen.

If every copy of the vault is permanently lost, recovery of this enrolled wallet is unresolved.
The phrase alone cannot reconstruct the ranges assigned to other devices. Keep the data directory
and signing records intact.

## Spending after a restore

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
| Chain floor | The scan's spent set: distinct confirmed spend transactions | Anti-rollback floor for the leaf cursor |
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
   (`guard_withheld_risk` in `wallet_rpc.cpp`). This applies after the cool-down too, so the
   node's reported tip cannot get around it.
2. **It says why.** `RECOVERY_WARNING` and the `RECOVERY_RISK_NOT_ARMED` refusal state that the
   fence, floor, tip and quarantine all trust the node, and ask the user to verify independently
   before allowing the spend.
3. **Independent confirmation is up to the user.** Connect the wallet to a fully synced node you
   trust, or compare the recent chain and spend history with another source before spending
   pre-restore coins. A block explorer gives a second view, but not a proof.

A wallet connected to your own fully synced node is not exposed. The risk applies only to spending
a pre-restore coin after a phrase-only restore against a node you do not control.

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
