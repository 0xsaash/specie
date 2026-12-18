# specie-indexer

The explorer backend. It uses the wallet's chain-reading code to index every owner, turning the node's transparent block bodies into the block, transaction, coin and address views an explorer serves.

## Reused wallet code

| Reused from the wallet | Used for |
|---|---|
| `RealChainClient::get_block` | reads the node (`getblock` v2) and parses full bodies (`tx`/`vin`/`vout`, `coinbase[]` and post-ramp `releases[]`) |
| `specie_commit` | each output's commitment, which is the coin's primary key |
| `encode_address` | owner root to bech32m address |
| `WBlock`/`WTx`/`Coin` model | the parsed chain view |

The indexer adds output claiming for all owners, input-to-spend resolution, fee computation, a store and a query API.

## Components

All sources are under `src/` and tests under `test/`.

- `index_store.hpp`: the `IndexStore` interface (block, transaction, coin and spend rows, address totals, reorg rollback) and `MemIndexStore`, the in-memory store.
- `postgres_index_store.{hpp,cpp}`: `PostgresIndexStore`, a PostgreSQL store behind the same interface. Built with the CMake option `SPECIE_INDEXER_POSTGRES` (needs libpq) and selected with `--postgres=<conninfo>`.
- `indexer.hpp`: the engine. `index_block` records transaction outputs, coinbases and bridge `releases[]` as coins and inputs as spends inside one store transaction, with fee = Σin − Σout; `sync_once` catches up to the tip; `handle_reorg` walks back while the chain's hash at the indexed tip disagrees.
- `serve.hpp`, `routes.hpp`: the read-only JSON/HTTP API on libevent `evhttp`.
- `electrum.hpp`: an Electrum-protocol server over the index (`--electrum=<port>`).
- `main.cpp`: the command-line entry point.

## Run

```
# one-shot index and report:
specie-indexer --node-endpoint=127.0.0.1:29591 --node-cookie=<datadir>/.cookie --chain=regtest

# serve the JSON API, polling the node to keep the index current:
specie-indexer --node-endpoint=127.0.0.1:29591 --node-cookie=<datadir>/.cookie --serve=8080 --poll=5

# --datadir=PATH saves and loads a snapshot (<datadir>/index.dat) so a restart does not re-scan from genesis.
# --bind=ADDR sets the listen address (default 127.0.0.1).
```

### HTTP API

```
GET /stats                        {tip,blocks,txs,coins,utxos,unspent_supply}
GET /tip                          {height,hash}
GET /block/{height}               {height,hash,tx_count}
GET /tx/{txid}                    {txid,height,coinbase,nin,nout,fee}
GET /tx/{txid}/input-provenance   per-input resolved openings
GET /address/{addr}               {address,balance,received,coin_count,utxo_count}
GET /mempool                      the unconfirmed overlay
```

### Electrum methods

`server.version`, `server.features`, `server.banner`, `server.ping`, `server.donation_address`, `blockchain.headers.subscribe`, `blockchain.scripthash.get_balance`, `blockchain.scripthash.get_history`, `blockchain.scripthash.listunspent`.

## Tests

- `indexer_test`: spends, fees and reorgs against `MockChainClient`, with no node.
- `electrum_test`: the Electrum server.
- `pg_index_store_test`: the PostgreSQL store, built when `SPECIE_INDEXER_POSTGRES` is on.
- `wallet/scripts/indexer_verify.sh`: indexes a live regtest chain, checks block count, coins and that per-address balances sum to the chain supply, and queries the HTTP API.

## Limitations

- An address balance is the sum of all its unspent coins; mature and immature coins are not reported separately.
- Specie addresses are bech32m without a witness version, so explorers built on `bitcoinjs-lib` cannot decode them without changes.
