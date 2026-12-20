# Operating Specie with automated agents

This guide covers safe, least-privilege patterns for automated clients and AI agents that
observe or interact with `specie-walletd`, `specied`, and `specie-miner`. For contributors
editing this repository, see [AGENTS.md](../AGENTS.md).

## Core boundary

Keep every secret and every irreversible recovery decision with the human operator:

- **Never** put a recovery phrase, wallet passphrase, operator wallet `.cookie`, or node
  `.cookie` into agent prompts, command-line arguments, tool logs, or agent-readable
  directories.
- **Never** grant an agent filesystem access to a wallet data directory (`seed.enc`,
  `bindings.dat`, `keys/`, `.cookie`) or its configured backup folder.
- **Keep irreversible actions human-only:** wallet unlock, backup location changes,
  planned handoff (`stagehandoff`, `retirehandoff`, `activatehandoff`), disaster recovery
  (`FIRST` / `RESUME` / `REPEAT` on `--recovery-console`), resolving Bitcoin-anchor
  conflicts (`clearanchoralert`), and overriding `PAYMENT_ID_HISTORY_INCOMPLETE`.

## Wallet (`specie-walletd`)

`specie-walletd` runs as a single-signer installation and issues two separate,
method-whitelisted role cookies on loopback (`127.0.0.1`). Both rotate on every daemon
restart and are checked on every request, including every element of a JSON-RPC batch.

### 1. Read-only observation (`--observer-cookie`)

Start `specie-walletd` with `--observer-cookie` and deliver `<datadir>/.observer.cookie`
to the agent through a secret store (without exposing `<datadir>`):

```sh
specie-wallet-cli --rpccookiefile=/run/secrets/specie-observer getbalance
specie-wallet-cli --rpccookiefile=/run/secrets/specie-observer getpaymentstatus order-42
```

Allowed methods: `getinfo`, `getbalance`, `gethistory`, `getpaymentstatus`, `listpending`.
An observer cannot sign, unlock, change backup locations, or export vault snapshots.

### 2. Capped spending (`--delegated-payments`)

To grant an agent an operator-bounded spending allowance, start `specie-walletd` with
`--delegated-payments=<per_payment>,<per_window>,<window_seconds>` (amounts in base units;
1 coin = 1,000,000 base units):

```sh
specie-walletd --chain=testnet --datadir=$HOME/.specie-walletd \
  --node-cookie=$HOME/.specie/testnet/.cookie \
  --delegated-payments=5000000,20000000,86400
```

This writes `<datadir>/.delegate.cookie`, restricted to **`send`** and
**`getpaymentstatus`**. Both caps include the recipient amount plus the maximum signed
fee, and are charged durably under the signer lock before any signature is released.

Agent payment loop:

1. **Persist a unique `payment_id`** (1–128 bytes) together with recipient, integer amount,
   and any invoice salt before calling `send`. If the operator approved a `buildtx`
   preview, pass its `txidPreview` as `expected_txid`.
2. **Submit `send`** with that `payment_id` and save the returned transaction ID.
3. **On timeout, disconnect, restart, or reorg**, call `getpaymentstatus <payment_id>`
   before doing anything else. Do **not** invent a new `payment_id` for the same order—a
   new ID authorizes a second payment.
4. **Retrying `send` with the exact same `payment_id` and terms** returns the recorded
   receipt (`status: recorded`) without signing again and **without rebroadcasting**. If
   the transaction still needs network delivery, escalate to the operator for
   `rebroadcast`.

How an agent must handle wallet errors:

| Error | Meaning | Required agent action |
|---|---|---|
| `DELEGATED_PAYMENT_LIMIT` / `DELEGATED_WINDOW_LIMIT` | Per-payment or rolling-window cap reached (pending and unconfirmed reservations still count). | Stop; report cap reached to operator. |
| `PAYMENT_ID_CONFLICT` | The `payment_id` is already bound to different terms. | Stop; inspect local order records and do not retry with mutated parameters. |
| `PAYMENT_ID_HISTORY_INCOMPLETE` | Wallet was restored without complete payment-ID history; an older backup may have omitted this ID. | Stop and escalate to operator with original order records. |
| `RECOVERY_ONLY` / `DEVICE_TRANSFER_REQUIRED` / `HANDOFF_*` | Wallet installation is in recovery, copy-refused, or handoff state. | Stop and escalate to operator. |

Rotate delegated access by restarting `specie-walletd` with `--delegated-payments=...`
and replacing the agent's secret copy. Revoke it by omitting `--delegated-payments` on
restart. Existing reservations remain charged until their rolling window expires.

For full wallet semantics, see [Operator guide](../wallet/docs/operator-guide.md) and
[Wallet restore and node trust](../wallet/docs/restore-trust-model.md).

## Node (`specied`)

`specied` binds its JSON-RPC server to loopback (`127.0.0.1`) and authenticates with a
single full-admin cookie at `<datadir>/.cookie`. That cookie authorizes state-changing
and lifecycle RPCs (`stop`, `invalidateblock`, `reconsiderblock`, `clearanchoralert`,
`submitblock`, `sendrawtransaction`), so **do not** hand `<datadir>/.cookie` directly to
an untrusted or general-purpose agent.

Recommended patterns for node-observing agents:

- **Read-only light surface (`-lightserve`)**: opt in to the loopback-only, read-only
  `/light/` HTTP endpoints (`blockcount`, `bestblockhash`, `blockhash`, `header`,
  `headers`, `aggregate`, plus `membership?commitment=` when `-servemembership` is also
  enabled). Expensive endpoints are rate-limited to 8 requests/min per direct peer IP.
- **Scoped wrapper for ops monitoring**: when an agent needs JSON-RPC telemetry
  (`getblockchaininfo`, `getaggproofinfo`, `getfinalityinfo`, `getmempoolinfo`,
  `getmininginfo`, `getpeerinfo`, `uptime`), expose only those read-only commands through
  a narrow operator-controlled wrapper rather than raw cookie access.
- **Escalation-only node states**: if `getfinalityinfo` reports an anchor alert, if
  `getaggproofinfo` shows stalled proof coverage near `AGG_LAG`, or if startup reports a
  state-DB audit failure (`-checkstatedb`), alert the operator—do not run
  `clearanchoralert`, `invalidateblock`, or delete data directories autonomously. See
  [Anchor conflict runbook](security/anchor-conflict-runbook.md).

## Miner (`specie-miner`)

`specie-miner` talks to `specied` over JSON-RPC (`getblocktemplate` and `submitblock`)
and needs no wallet secrets:

- **Public payout roots only**: configure payouts exclusively with 96-hex
  `owner_root_hex` values (from `getnewaddress` or `rotateaddress`), never a recovery
  phrase, passphrase, or wallet cookie.
- **Rotate payout addresses**: an XMSS address has 65,536 one-time leaves. For continuous
  mining, supply multiple roots via `-ownerfile=<path>` and `-rotateblocks=<n>` (default
  10,000). Monitor logs for the wrap-around warning and notify the operator to append
  fresh roots before reuse approaches.
- **Do not restart-loop on pauses**: `paused:` lines (initial sync, proof-coverage lag,
  or a brief node restart) and `INCONCLUSIVE` submissions are normal wait states; the
  miner reloads the node cookie and resumes automatically. Only escalate on startup
  authentication failure (where `specie-miner` exits) or persistent `REJECTED` blocks.

See [miner/README.md](../miner/README.md) for all flags and output formats.
