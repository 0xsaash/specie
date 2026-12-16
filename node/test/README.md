# Node tests

| Directory | Contents |
|---|---|
| `unit/` | The Boost test binary `specie_unit_tests`, one subdirectory per domain (`chainstate/`, `ledger/`, `consensus/`, `mempool/`, `net/`, `rpc/`, …). Every source file under `unit/` is compiled into it. |
| `integration/` | Standalone C++ tests that need their own process: multi-process P2P, crash injection with `fork` and `SIGKILL`, and tests against the real fold prover |
| `equivalence/` | Differential tests between the C++ and Rust implementations |
| `consensus/` | Known-answer tests for the fold aggregate, history receipts and release acceptance, and the prover-client reconnect test |
| `consensus/reference/` | Standalone reference checks for the header-only consensus library, run with `make -C node/consensus check` |
| `functional/` | Python tests that drive one or more real `specied` processes over RPC and P2P |
| `fuzz/` | libFuzzer targets |
| `bench/` | Benchmarks |
| `util/` | Shared C++ test fixtures and helpers |
| `fixtures/`, `data/` | Committed test inputs |

Shared known-answer vectors are in [`conformance/`](../../conformance/README.md).

## Where a new test goes

- Runs in-process: `unit/<domain>/`, as a Boost test case.
- Needs its own process, or several: `integration/`.
- Compares C++ with Rust: `equivalence/`.
- Needs a running node: `functional/`.

C++ tests cover behaviour specific to Specie. Code adapted from Bitcoin Core keeps the Bitcoin unit
tests that came with it, and node-level behaviour is covered by the functional tests.

## Running

```sh
cmake --build build --target check-fast --parallel      # every CTest test not labelled slow
ctest --test-dir build --output-on-failure              # all CTest tests
python3 node/test/functional/test_runner.py              # functional tests
```

On Linux, `ci/run-tests-ramdisk.sh` runs the tests in a RAM-backed temporary directory, which is faster:

```sh
bash ci/run-tests-ramdisk.sh ctest --test-dir build -LE slow --output-on-failure --parallel 4
```

The standard node gate also runs the slow cases, including the block-shape matrix and
wallet recovery scan. For an expensive Boost case, add `*boost::unit_test::label("slow")`
to its declaration. CTest runs those cases in `specie_unit_tests_slow` and the rest in
`specie_unit_tests`. Running the unit binary directly executes both groups.

See [`ci/README.md`](../../ci/README.md) for node gate tiers.


### Base-fee tests

Standard regtest uses the same payload target as the block proof. Delete the
old regtest datadir and start fresh when upgrading from a build with the 2 KiB
target. The two rules can assign different validity to blocks already indexed.

The congestion and base-fee receipt-order functional tests launch
`specied_fee_fixture`, built with the node tests. This node-only executable
uses a 2 KiB target to exercise fee increases with a single transaction.

To fold register, lock and release blocks with the production regtest proof,
set `SPECIE_PROVERD` to the built daemon's absolute path and run
`./build/bridge_real_fold_test` from the repository root. The release is the
canonical one from `formal/kat/chain132_release_vectors.json`, and a fresh
peer must accept its aggregate. A passing run prints the bridge block heights,
proof coverage and chain tip, followed by `OK: 0 failure(s)`. It takes about
two hours on 40 cores.

`bridge_chain_replay_test` feeds the canonical register, lock and release chain
in `formal/kat/chain132_release_vectors.json` to an in-process mainnet node. It
checks native acceptance, the producer's block bytes, the bridge state and the
release verifier's trust inputs. It folds nothing: no mainnet genesis is pinned
in the fold yet.
