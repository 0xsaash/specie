# Functional tests

Python tests that start real `specied` processes and drive them over RPC and P2P.

## Running

Build the node first (`cmake --build build --target specied`), then from the repository root:

```sh
python3 node/test/functional/test_runner.py               # standard set
python3 node/test/functional/test_runner.py --extended    # also the long-running tests
python3 node/test/functional/test_runner.py feature_mining.py p2p_handshake.py   # chosen tests
python3 node/test/functional/feature_mining.py             # one test on its own
```

The runner starts each test in its own subprocess and exits non-zero if any test fails. The
standard set leaves out `*_soak.py` tests and a few named tests that need the production fold
verifier or long mining runs; `--extended` includes them.

Each test starts its own nodes on a temporary data directory with per-process ports, so tests can
run side by side. Nodes are started with `--listen=1`, since `specied` binds no P2P port by
default, and stopped with SIGTERM, falling back to SIGKILL.

## Test names

| Prefix | Tests |
|---|---|
| `feature_` | Node behaviour over RPC: mining, persistence, reorgs, maturity, bridge and anchoring |
| `p2p_` | Wire-level behaviour, driven by a Python peer |
| `rpc_`, `interface_` | RPC methods and the RPC and `specie-cli` interfaces |
| `mempool_` | Mempool acceptance rules |
| `*_soak.py` | Long-running tests, extended set only |

`tool_*.py`, `run_*.py` and the `*_lab.py` scripts are load generators and manual harnesses, not part
of the test run. `gen_txrelay_fixture.py` regenerates `test_framework/data/txrelay_fixture.json`.

## Framework

| Module | Purpose |
|---|---|
| `test_framework.py` | Base class: subclass it and implement `run_test` |
| `test_node.py` | One `specied` under test: start, RPC calls, stop |
| `authproxy.py`, `util.py` | JSON-RPC client with cookie authentication; ports, `wait_until` and assertions |
| `p2p.py`, `messages.py`, `netutil.py` | Python P2P peer and message encoding, adapted from Bitcoin Core for Specie's 292-byte header and block body |
| `blocktools.py`, `pow.py` | Block and header serialization; proof-of-work |
| `miniwallet.py`, `wots.py` | Builds and signs transactions with the native signer |
| `bridge_tx.py` | Bridge registration and lock transactions |
| `aggproof.py` | Misbehaving peers for aggregate-proof relay |
| `btc_anchor.py` | A synthetic Bitcoin chain for the anchoring tests |

`wots.py` loads the native `specie_signer_shared` library: from `SPECIE_SIGNER_DYLIB` if set,
otherwise from `SPECIE_BUILD_DIR`.
