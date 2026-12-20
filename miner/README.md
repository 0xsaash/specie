# specie-miner

[![License: MIT](https://img.shields.io/badge/License-MIT-2c4a6e.svg)](../COPYING)
![Status: Pre-Launch](https://img.shields.io/badge/Status-Pre--Launch-b5651d.svg)
![PoW: BLAKE3 + Poseidon2](https://img.shields.io/badge/PoW-BLAKE3%20%2B%20Poseidon2-2c4a6e.svg)
![Language: C++20](https://img.shields.io/badge/Language-C%2B%2B20-555555.svg)

`specie-miner` is a multi-threaded CPU miner. It gets block templates from `specied` over JSON-RPC
and submits the blocks it solves. Mainnet has not launched, so it mines on `-testnet` or `-regtest`.

## Usage

The miner is built with the node (see [Building](../README.md#building)) as `build/specie-miner`.

```bash
./build/specied -regtest -daemon
./build/specie-miner -regtest -owner=<owner> -threads=4
```

By default it reads the node's cookie from `./specie-data`, the node's default data directory. For a
node on another machine, give its address and RPC credentials:

```bash
./build/specie-miner -testnet -rpcconnect=10.0.0.5 -rpcuser=miner -rpcpassword=<password> -owner=<owner>
```

Ctrl-C stops the miner and prints a count of accepted, inconclusive, rejected and stale blocks.

## Payout addresses

Coinbases are paid to an owner: the 96-hex root of an XMSS address. `specie-walletd` returns it as
`owner_root_hex` from `getnewaddress` and `rotateaddress`.

An XMSS address has 65,536 one-time signing keys, so a long-running miner should spread its
coinbases over several addresses. Pass more than one owner, either by repeating `-owner` or with a
file of one owner per line (`#` starts a comment):

```bash
./build/specie-miner -testnet -ownerfile=owners.txt -rotateblocks=1000
```

Each owner is paid for `-rotateblocks` consecutive heights, 10,000 by default. The owner for a
height depends only on the height, so rotation picks up where it left off after a restart. When the
list runs out it starts again from the first owner and the miner warns once; add new addresses then.

To split each block's coinbase reward across two owners (for example, co-hosted rigs or a pool
operator's share), pair `-split-owner` with `-split-pct` (whole percent) or `-split-bps` (basis
points):

```bash
./build/specie-miner -testnet -owner=<owner> -split-owner=<second-owner> -split-pct=2
```

Coinbase outputs mature after 8 blocks on regtest and longer on the public networks.

## Options

| Option | Default | |
|---|---|---|
| `-owner=<hex>` | | Payout owner. Repeat, or separate with commas. |
| `-ownerfile=<path>` | | File of owners, one per line. |
| `-rotateblocks=<n>` | 10000 | Heights paid to each owner in turn. |
| `-split-owner=<hex>` | | Optional secondary payout owner for a two-output coinbase split. |
| `-split-pct=<1..99>` | | Whole-percent share paid to `-split-owner` (exclusive with `-split-bps`). |
| `-split-bps=<1..9999>` | | Basis-points share paid to `-split-owner` (e.g. `250` = 2.5%). |
| `-threads=<n>` | all cores | 1 to 1024. |
| `-datadir=<dir>` | `./specie-data` | Where to find the cookie and `specie.conf`. |
| `-conf=<file>` | `specie.conf` | |
| `-rpcconnect=<ip>` | 127.0.0.1 | |
| `-rpcport=<port>` | 19591 testnet, 29591 regtest | |
| `-rpcuser`, `-rpcpassword` | | Use instead of the cookie. |
| `-rpccookiefile=<path>` | `<datadir>/.cookie` | |
| `-rpcclienttimeout=<s>` | 30 | |
| `-pollms=<ms>` | 2000 | Tip polling and retry interval; at least 100. |
| `-refreshsec=<s>` | 15 | Fetch a new template after this long so new transactions are included. |
| `-maxblocks=<n>` | 0 | Exit after this many accepted blocks; 0 means no limit. |
| `-benchmark` | | Hash for 5 seconds, print the rate and exit. Needs no node. |

`specie-miner -help` lists them all.

## Output

Every 10 seconds the miner prints the template height, difficulty bits, transaction count, hash rate
and its running totals. A solved block is reported as one of:

- `ACCEPTED`: the node took it. If the submission itself fails, the miner retries until the block
  is accepted or the tip moves, and reports `ACCEPTED (confirmed on tip)` if the block turns up as
  the new tip.
- `INCONCLUSIVE`: the node gave no clear answer, for example while it holds the block until proof
  coverage catches up. The miner waits one poll interval and carries on.
- `REJECTED`, with the node's reason.
- `STALE`: another block reached the tip first.

A `paused:` line means the miner is waiting and says why. It waits while the node is syncing, while
proof coverage is too far behind for the next block to connect, and while the node cannot be
reached (for example during a restart, after which it reloads the cookie). It resumes on its own.
If it cannot log in at start-up, it exits instead.

## Automated operation

If an automated client or monitoring agent manages `specie-miner`, pass only public 96-hex
`owner_root_hex` payout roots (ideally rotated via `-ownerfile` and `-rotateblocks`), keep
wallet secrets and node cookies out of agent prompts, and treat `paused:` and `INCONCLUSIVE`
lines as normal wait states rather than crash-looping the miner. See
[docs/agent-operations.md](../docs/agent-operations.md).

## License

MIT; see [COPYING](../COPYING).
