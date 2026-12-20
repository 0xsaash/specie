# Dropped Items

Items that fall outside the main property paragraph's scope, or below their list's granularity floor, are recorded here during `/audit-expand` finalize passes, each with a one-line reason.


## spec-statements.md (finalize)

- [spec-statements.md] #cs-def-txexpiry-range — Duplicate: quote is verbatim identical to #cs-def-txexpiry.

  - [ ] #cs-def-txexpiry-range {Definition txexpiry — expiry range and signed expiry}

    > "A transaction MUST have $1\le\mathit{expiry\_height}\le A_{\max}$. Inclusion at height $h>\mathit{expiry\_height}$ is invalid (\texttt{ExpiredTx}). Expiry is signed by Def.~\ref{def:digest}."

- [spec-statements.md] #cs-rule-reorg-exact-inversion — Node-side consensus state inversion (registry/nullifier roots) with no wallet signing or custody consequence.

  - [ ] #cs-rule-reorg-exact-inversion {Consensus Rule reorg — exact inversion on disconnect}

    > "Implementations MUST support exact inversion: $\mathrm{disconnect}(\mathit{block})$ restores the precise prior state --- all committed roots ($R$, $Q$, $\mathit{registryRoot}$, $\mathit{nullifierRoot}$) and the separate off-root append-only next indices $i_{\rm next}$ of the registry and the nullifier set [...]. $\mathrm{connect}(B);\mathrm{disconnect}(B)$ is a root-exact round trip. [...] On a reorg the chain aggregate is recomputed for the new tip (\S\ref{sec:proofs})."

- [spec-statements.md] #sc-node-transport-framing-cap — Node-side transport and body-retention convention; states no wallet rule (response bounds are covered by #cs-rule-bodysize and #node-response-max-bytes-comment).

  - [ ] #sc-node-transport-framing-cap {Convention, docs/spec/SPEC-COMPANION.md §12 "Node transport and body-retention conventions"}

    > "Full nodes may also apply a transport framing cap in addition to the consensus `MAX_PAYLOAD` body limit (`rule:bodysize`). Nodes retain block bodies needed for synchronization, proof generation, audit, and bridge reads. Pruned nodes may discard older bodies under local policy; serving historical bodies or proving historical segments requires an archive that retains them."

- [spec-statements.md] #sc-floor-exemptions-consolidation — Concerns node state-slot growth; the wallet-relevant FLOOR exemption is already quoted in #ws-output-floor.

  - [ ] #sc-floor-exemptions-consolidation {Rationale passage, FLOOR exemptions}

    > "`FLOOR` does not by itself bound all occupied state slots: coinbase outputs (at most two per block) and single-output version-1 consolidations or version-3 registrations are exempt from `FLOOR`."

- [spec-statements.md] #wp-wallet-enforced-xmss-limitation — Fragment of an informative limitations list ('[...]'-truncated) restating #ws-leaf-reuse-consequence; below floor.

  - [ ] #wp-wallet-enforced-xmss-limitation {Informative limitation}

    > "Poseidon2 and wallet-enforced XMSS: Custody rests on Poseidon2 [...]; Banded XMSS is enforced by wallets rather than consensus."

- [spec-statements.md] #ao-miner-public-roots-rotate — Miner payout configuration guidance; the miner is out of scope and this defines nothing the wallet signs or stores.

  - [ ] #ao-miner-public-roots-rotate {Intended guarantee, "Miner (specie-miner)"}

    > "Public payout roots only: configure payouts exclusively with 96-hex `owner_root_hex` values (from `getnewaddress` or `rotateaddress`), never a recovery phrase, passphrase, or wallet cookie. Rotate payout addresses: an XMSS address has 65,536 one-time leaves. For continuous mining, supply multiple roots via `-ownerfile=<path>` and `-rotateblocks=<n>` (default 10,000). Monitor logs for the wrap-around warning [...]"

- [spec-statements.md] #ao-specied-loopback-full-admin-cookie — Node (specied) RPC cookie handling; node authentication is out of scope (adversary controls the node) and the node cookie is not wallet custody material.

  - [ ] #ao-specied-loopback-full-admin-cookie {Operator guidance, docs/agent-operations.md "Node (specied)"}

    > "`specied` binds its JSON-RPC server to loopback (`127.0.0.1`) and authenticates with a single full-admin cookie at `<datadir>/.cookie`. That cookie authorizes state-changing and lifecycle RPCs (`stop`, `invalidateblock`, `reconsiderblock`, `clearanchoralert`, `submitblock`, `sendrawtransaction`), so **do not** hand `<datadir>/.cookie` directly to an untrusted or general-purpose agent."

- [spec-statements.md] #rm-node-endpoint-cookie — User-facing setup note (node calls fail without the node cookie); states no rule or contract bearing on the property.

  - [ ] #rm-node-endpoint-cookie {Intended behavior, top-level README.md "Creating a wallet" — walletd's node connection}

    > "To reach a node, add `--node-cookie=<path to specied's .cookie>` (the node RPC endpoint defaults to `127.0.0.1:29591`); without it, node-backed calls such as balance and send fail authentication."

- [spec-statements.md] #ui-readme-dev-demo-fixture — Dev-server browser demo command and UI look; out of scope, and the production-build fixture guarantee is in #ui-no-protocol-logic.

  - [ ] #ui-readme-dev-demo-fixture {Intended behavior, wallet/ui/README.md "Running"}

    > "npm run dev          # browser demo at http://localhost:1420, backed by a built-in fixture [...] Everything the browser demo shows is generated by the fixture and marked DEV."

- [spec-statements.md] #walletd-help-rpcport-cookies — --help option text stating no rule or contract; credential semantics are quoted in #rt-observer-credential and #rt-delegated-allowance-rules.

  - [ ] #walletd-help-rpcport-cookies {User-facing option documentation, specie-walletd --help (main.cpp) — listener and credentials}

    > "specie-walletd — local wallet daemon (wallet JSON-RPC over cookie-auth HTTP) [...] --datadir=<path>              walletd datadir (its .cookie lives here) --rpcport=<n>                 walletd RPC listen port (default 18645) --observer-cookie             issue a separate wallet observation credential in <datadir>/.observer.cookie --delegated-payments=<payment>,<total>,<seconds>  issue .delegate.cookie with caps in base units"

- [spec-statements.md] #libevent-vendor-provenance — Vendoring provenance record; states no rule, definition or contract bearing on the property.

  - [ ] #libevent-vendor-provenance {Vendoring record, node/third_party/libevent/VENDOR.txt}

    > "VENDORED from https://github.com/libevent/libevent/releases/download/release-2.1.13-stable/libevent-2.1.13-stable.tar.gz upstream_tag=release-2.1.13-stable (79ddfb460847999b807cba76d04e73891f29c6ee) sha256(tarball)=f7e9383b8c0baa81b687e5b5eecc01beefaf1b19b64151d95ed61647fe7a315c pruned: sample/ test/ (built with EVENT__DISABLE_{OPENSSL,TESTS,SAMPLES,BENCHMARK,REGRESS}=ON, static)"

## security-properties.md (finalize)

- [security-properties.md] Revisions and retries never produce a second digest under a bound leaf — fee or term changes require a fresh leaf, and retries, replays and re-broadcasts return the exact bound transaction. — below floor: not meaningfully distinct from its parent "Transaction construction, retry and re-broadcast never re-sign a leaf", which states the same guarantee; its children (terms finalized before binding, idempotent payment-ID retry, exact re-broadcast reconstruction) were re-parented directly under that parent.
- [security-properties.md] Checking tooling reports assurance faithfully — model-checking and proof runners distinguish expected violations from tool failures, and trace replay compares state rather than only outcome classes. — out of scope: concerns the reporting behavior of model-checking and proof runner tooling (verification harness code that does not reach a production build); its failure does not itself violate leaf-reuse safety or key confidentiality, and model/code correspondence stays covered by the sibling items under "Formal and bounded models match the shipped code".

## code-locations.md (finalize)

- [code-locations.md] `wallet/core/include/specie/wallet/testutil/tx_sign_rawleaf.h` — test-only header: no production translation unit includes it and walletcore has no install rule, so it cannot reach a production build.

  - [ ] `wallet/core/include/specie/wallet/testutil/tx_sign_rawleaf.h`
    - [ ] `wots_sign()` / `unsafe_sign_leaf0()` / `sign_tx_rawleaf()` — Header-only raw leaf-0 signing via `specie_sig_sign` with no binding or cursor; no production translation unit includes it (only tests), but it ships under the public `include/` tree.

- [code-locations.md] `wallet/core/include/specie/wallet/testutil/binding_trees.h` — test-only header: included only by test code and not installed, so it cannot reach a production build.

  - [ ] `wallet/core/include/specie/wallet/testutil/binding_trees.h`
    - [ ] `test::SignerWithTrees` — Test signer with in-memory trees, a no-op persist callback and `set_freshness` always true; only test code includes it, but it ships under the public `include/` tree.

- [code-locations.md] `wallet/core/mock/mock_abi.cpp` — test-only: compiled into `specie_mocks` only under `if(BUILD_TESTING)` and linked only by test executables, never by specie-walletd or specie-wallet-cli.

  - [ ] `wallet/core/mock/mock_abi.cpp`
    - [ ] whole file — Mock of the full `specie_*` ABI (SHA-256 hash, filler signatures, forward-only mock cursor), defining the same symbols as `specie_signer`; built only inside `if(BUILD_TESTING)` into `specie_mocks` and linked only by wallet-core and indexer tests, never by `specie-walletd`/`specie-wallet-cli`.

- [code-locations.md] `wallet/core/mock/mock_chain_client.h` — test-only: part of `specie_mocks` (BUILD_TESTING only), linked only by test executables.

  - [ ] `wallet/core/mock/mock_chain_client.h`
    - [ ] `MockChainClient` — Permissive test chain client that always reports synced and unpruned; reachable only from test targets.

- [code-locations.md] `wallet/core/mock/mock_tx_digest.cpp` — test-only: part of `specie_mocks` (BUILD_TESTING only), linked only by test executables; no production target links it.

  - [ ] `wallet/core/mock/mock_tx_digest.cpp`
    - [ ] `mock::digest_tx()` — Non-consensus digest that omits expiry, network/fork id and bridge fields; test-only, but any build linking it in place of `specie::tx::Txid` would bind digests that ignore the signing domain.

- [code-locations.md] `wallet/walletd/CMakeLists.txt` :: sub-item — test-only binary gated under BUILD_TESTING; the link-time substitution it describes never reaches specie-walletd or specie-wallet-cli.

    - [ ] `walletd_boot_fixture` lines 102-112 — test-only binary that recompiles `src/main.cpp` with `test/fixture_installation_directory.cpp` (overriding `installation_directory()`), gated under BUILD_TESTING; relevant because the production `installation_directory.cpp` is replaced by link-time substitution.

- [code-locations.md] `wallet/walletd/CMakeLists.txt` :: sub-item — describes test-target-only compile definitions that the item itself states do not reach `specie_walletd`; also uses an approximate line range.

    - [ ] test targets with `SPECIE_SWEEP_TREE_FIXTURE` / `MODEL_TRACES_PATH` compile definitions (lines ~134-210) — fixture paths injected only into test executables, not into `specie_walletd`.

- [code-locations.md] `wallet/walletd/src/wallet_rpc_mining.cpp` :: sub-item — out of scope: regtest mining to an external address touches no wallet key, leaf or address state (miner is out of scope).

    - [ ] `generatetoaddress` RPC lines 91-139 — regtest-only mining to an external address.

- [code-locations.md] `wallet/ui/src/app/coinControlSend.ts` :: sub-item — out of scope: UI error-message mapping (UX) that does not reach signing, unlock, key or passphrase handling.

    - [ ] `errorCode()` — maps daemon error strings (`COIN_FROZEN`, `COIN_QUARANTINED`, `RECOVERY_RISK_NOT_ARMED`, `OWNER_EXHAUSTED`, ...) into UI codes.

- [code-locations.md] `wallet/ui/src/screens/Unlock.tsx` :: sub-item — out of scope: UI guidance text for error codes (UX); the enforcing checks are in walletd.

    - [ ] error-code banners lines 310-338 — map `DEVICE_TRANSFER_REQUIRED`, `HANDOFF_AWAITING_ACTIVATION`, `HANDOFF_SOURCE_RETIRED` to guidance for copied directories, prepared receivers and retired sources.

- [code-locations.md] `wallet/ui/src/components/VaultChip.tsx` — out of scope: display-only UI indicator (look/UX) that does not reach signing, unlock, key or passphrase handling; the enforcing check is in walletd.

  - [ ] `wallet/ui/src/components/VaultChip.tsx`
    - [ ] `VaultChip()` — display-only vault freshness indicator comparing `vault_sync_height` to the tip against `FRESHNESS_WINDOW_W`; the actual refusal of new bindings on a stale vault is in walletd.

- [code-locations.md] `wallet/indexer/src/indexer.hpp` — out of scope: indexer internals; no walletd, walletcore or UI code uses the indexer, so it has no chain-data role for the wallet.

  - [ ] `wallet/indexer/src/indexer.hpp`
    - [ ] wallet consumption note — no walletd, walletcore or UI code references the indexer (grep for `indexer`/`electrum`); the dependency runs the other way: the indexer reuses `RealChainClient::get_block`, `specie_commit` and `encode_address` from the wallet, so it is not a chain-data source for wallet signing decisions.
    - [ ] `Indexer::index_block()` — reads a block via the wallet's `RealChainClient`, checks its `prev_hash` against the stored previous hash, and writes coins, spends (by commitment), txs and the block row in one store transaction; records no leaf indices.
    - [ ] `Indexer::handle_reorg()` — rolls the store back while the stored hash at the indexed tip disagrees with the node's hash.

- [code-locations.md] `wallet/indexer/src/index_store.hpp` — out of scope: indexer storage internals; the wallet does not consume the indexer.

  - [ ] `wallet/indexer/src/index_store.hpp`
    - [ ] `IndexStore` interface — `mark_spent`, `history_for_owner`, `balance_for_owner`, `distinct_owners` and `rollback_above`; the owner-history view an explorer serves, keyed by owner root with no leaf-index data.

- [code-locations.md] `wallet/indexer/src/routes.hpp` — out of scope: explorer HTTP routes over the index; not used by the wallet.

  - [ ] `wallet/indexer/src/routes.hpp`
    - [ ] `route()` — read-only HTTP router (`/tip`, `/mempool`, `/block/`, `/tx/`, `/tx/<id>/input-provenance`, `/address/`) over the index, serving explorer pages, not the wallet.

- [code-locations.md] `wallet/indexer/src/electrum.hpp` — out of scope: Electrum server for btc-rpc-explorer; not used by the wallet.

  - [ ] `wallet/indexer/src/electrum.hpp`
    - [ ] Electrum method dispatch lines 109-170 — `blockchain.scripthash.get_balance` / `get_history` / `listunspent` over the index for btc-rpc-explorer; not used by the Specie wallet.

- [code-locations.md] `formal/banded-xmss/run_tlc.sh` — out of scope: model-checker runner tooling (reporting of tool failures vs expected violations), consistent with the dropped "Checking tooling reports assurance faithfully" sub-property; not a model and not production code.

  - [ ] `formal/banded-xmss/run_tlc.sh`
    - [ ] Runner script — runs the intact cfg, four mutants and four witnesses; requires intact exit 0 with a success string and every mutant/witness to exit non-zero, so any TLC failure (parse error, missing jar after start, OOM) of a mutant or witness is counted as "caught"/"reached".

- [code-locations.md] `formal/verus/diff_tests/tests/diff_all.rs` — test code: cargo differential tests of the Rust prover mirror only; does not reach a production build.

  - [ ] `formal/verus/diff_tests/tests/diff_all.rs`
    - [ ] `diff_13_wallet_kdf()` — differential test of Rust `specie_prover::wallet_kdf::{encode_address, decode_address, derive_address_seed}` (round-trips, corruption rejection, four distinct derived seeds for distinct paths); exercises the Rust mirror, not the C++ wallet code.
    - [ ] `diff_09_xmss_wots()` — differential test of Rust `digest_w24::message_digits` checksum incomparability and `xmss_sig` 7,192-byte round-trip/strict rejection; Rust only.

- [code-locations.md] `wallet/model/replay_traces.json` — test fixture: generated trace corpus loaded only by the BUILD_TESTING-gated walletd_model_replay_test, never by production code.

  - [ ] `wallet/model/replay_traces.json`
    - [ ] Replay corpus — generated output of `export_traces()` (knob paths and covering traces with expected outcome class, signed leaf and model interval per step), consumed by `walletd_model_replay_test` via `MODEL_TRACES_PATH`.

- [code-locations.md] `wallet/walletd/test/walletd_model_replay_test.cpp` — test code (flagged by organizer as misfiled under `formal`): a BUILD_TESTING-gated test executable, not a formal model and not reachable from a production build.

  - [ ] `wallet/walletd/test/walletd_model_replay_test.cpp`
    - [ ] `main()` trace replay loop — maps model actions onto the `bbox_harness` Device and real RPC (`vaultimport`, `vaultsetlocation`), compares only outcome classes (via `classify_pay` string matching on error text), checks the signed leaf increases per device and lies in the model's interval scaled to real leaves; `rewrite` is synthesized by sealing a test-writer partial range record, so correspondence is outcome-level, not state-level.

## failure-modes.md (finalize)

- [failure-modes.md] A model-checking or proof runner counts any non-zero exit of a mutant or witness run (parse error, missing tool, out of memory) as the expected result. — out of scope: concerns the exit-code reporting of model-checker/proof runner tooling (e.g. the TLC runner script), which is verification tooling that does not reach a production build; consistent with the dropped "Checking tooling reports assurance faithfully" sub-property and the dropped run_tlc.sh code location.
- [failure-modes.md] Trace replay against the implementation compares only outcome classes or error strings, not state, so divergent state passes. — out of scope: concerns the BUILD_TESTING-gated trace-replay test harness (walletd_model_replay_test), test code that cannot reach production; consistent with the dropped "Checking tooling reports assurance faithfully" sub-property and the dropped replay test and trace corpus code locations.
