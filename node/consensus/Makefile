# Build and test gate for the C++ consensus reference code.
# Each check-* target compiles one reference test and runs it: Poseidon2 hash vectors, state tree,
# ledger, signature (WOTS, XMSS) and bridge known-answer tests, and the exhaustive crash-atomicity
# model check. `make check` runs the default gate; check-engines (needs leveldb) and check-asan
# are separate targets. CXX and WARN can be overridden on the command line.

CXX      ?= c++
# Test binaries go to a fresh directory per run, so parallel gate runs on one host do not overwrite
# each other's binaries. Pass BIN=<dir> to choose it.
ifndef BIN
BIN := $(shell mktemp -d "$${TMPDIR:-/tmp}/specie-consensus.XXXXXX")
endif
STD      := -std=c++17
WARN     ?= -Wall -Wextra -Werror
CXXFLAGS ?= $(STD) -O2 $(WARN) -pthread
override CXXFLAGS += -I.
SANFLAGS := $(STD) -O1 -g -fsanitize=address,undefined $(WARN) -pthread -I.
TEST_SRC := ../test/consensus/reference
BOOST_CPPFLAGS = -isystem $(BOOST_INC)
LDB_CPPFLAGS   = -DSPECIE_HAVE_LEVELDB $(if $(filter /usr,$(LEVELDB_PREFIX)),,-isystem $(LEVELDB_PREFIX)/include)
LDB_LDFLAGS    = $(if $(filter /usr,$(LEVELDB_PREFIX)),,-L$(LEVELDB_PREFIX)/lib -Wl,-rpath,$(LEVELDB_PREFIX)/lib) -lleveldb

.PHONY: check-xmss-w24 check-xmss-kats check-xmss-sig-kats check-xmss-bds
.PHONY: check check-hash check-hash-w24 check-width-invariants check-constants-fresh check-tree check-indexed-tree check-indexed-ledger check-ledger check-ring check-payload check-wots check-wots-digits check-xmss-w24 check-xmss-kats check-xmss-sig-kats check-xmss-bds check-xmss-robustness check-zero-ladder check-nullifier-genesis check-nullifier-kats check-registry-kats check-registration-kats check-bridge-release-kats check-bridge-coin-kats check-bridge-mint-kats check-wallet-kats check-recover-kats check-exec check-state-kats check-coinbase-value check-coinbase-kats check-emission-supply check-fee-model-kats check-capacity-class check-occupancy-kats check-history-kats check-placement-kats modelcheck-state_engine check-engines check-asan
check: check-hash check-hash-w24 check-width-invariants check-constants-fresh check-tree check-indexed check-ledger check-ring check-payload check-wots check-wots-digits check-xmss-w24 check-xmss-kats check-xmss-sig-kats check-xmss-bds check-xmss-robustness check-zero-ladder check-nullifier-genesis check-nullifier-kats check-registry-kats check-registration-kats check-bridge-release-kats check-bridge-coin-kats check-bridge-mint-kats check-wallet-kats check-recover-kats check-exec check-state-kats check-coinbase-value check-coinbase-kats check-emission-supply check-fee-model-kats check-signing-domain check-capacity-class check-history-kats check-occupancy-kats check-placement-kats modelcheck-state_engine
modelcheck-state_engine:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/state_engine_modelcheck.cpp -o $(BIN)/state_engine_mc && $(BIN)/state_engine_mc
check-hash: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_poseidon2.cpp -o $(BIN)/check_p2 && $(BIN)/check_p2
check-hash-w24: poseidon2_w24.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_poseidon2_w24.cpp -o $(BIN)/check_p2_w24 && $(BIN)/check_p2_w24
check-width-invariants: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_width_invariants.cpp -o $(BIN)/check_width && $(BIN)/check_width
	@n=$$(grep -rlE "^[[:space:]]*using W12 = std::array" --include="*.hpp" --include="*.cpp" . $(TEST_SRC) | wc -l | tr -d ' '); \
	 if [ "$$n" != "1" ]; then \
	   echo "  FAIL single-declaration: $$n files declare W12 (must be exactly 1: poseidon2_w24.hpp)"; \
	   grep -rlE "^[[:space:]]*using W12 = std::array" --include="*.hpp" --include="*.cpp" . $(TEST_SRC) | sed 's/^/    /'; exit 1; \
	 else echo "  OK   single-declaration: W12 declared in exactly 1 file (aliased everywhere else)"; fi
check-constants-fresh:
	@committed=$$(mktemp); regen=$$(mktemp); \
	 git show HEAD:node/consensus/poseidon2_constants.hpp > $$committed 2>/dev/null || cp poseidon2_constants.hpp $$committed; \
	 python3 gen_constants.py $$regen >/dev/null; \
	 if diff -q $$committed $$regen >/dev/null 2>&1; then \
	   echo "  OK   poseidon2_constants.hpp fresh vs the truth JSON (committed matches regen)"; rm -f $$committed $$regen; \
	 else \
	   echo "  FAIL poseidon2_constants.hpp STALE: the COMMITTED header != gen_constants.py output — regen + commit it"; \
	   diff $$committed $$regen | head -12; rm -f $$committed $$regen; exit 1; \
	 fi

check-asan: poseidon2_constants.hpp
	$(CXX) $(SANFLAGS) $(TEST_SRC)/indexed_engine_test.cpp -o $(BIN)/asan_flat && $(BIN)/asan_flat
	$(CXX) $(SANFLAGS) $(TEST_SRC)/check_poseidon2_w24.cpp -o $(BIN)/asan_p2 && $(BIN)/asan_p2
	$(CXX) $(SANFLAGS) $(BOOST_CPPFLAGS) $(TEST_SRC)/state_engine_test.cpp -o $(BIN)/asan_state_engine && $(BIN)/asan_state_engine
	$(CXX) $(SANFLAGS) $(TEST_SRC)/check_xmss_signature_kats.cpp -o $(BIN)/asan_xmss_sig && $(BIN)/asan_xmss_sig
	$(CXX) $(SANFLAGS) $(TEST_SRC)/check_xmss_bds.cpp -o $(BIN)/asan_xmss_bds && $(BIN)/asan_xmss_bds

check-tree: tree_corpus.txt
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_tree.cpp -o $(BIN)/check_tree && $(BIN)/check_tree
.PHONY: check-indexed check-indexed-negative check-indexed-engine
check-indexed: check-indexed-tree check-indexed-ledger check-indexed-negative check-indexed-engine
check-indexed-engine: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/indexed_engine_test.cpp -o $(BIN)/ledger_engine && $(BIN)/ledger_engine
check-indexed-tree: indexed_tree_corpus.txt poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_indexed_tree.cpp -o $(BIN)/check_ledger_indexed && $(BIN)/check_ledger_indexed
check-indexed-ledger: indexed_ledger_corpus.txt poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_indexed_ledger.cpp -o $(BIN)/check_ledger_ledger && $(BIN)/check_ledger_ledger
check-indexed-negative: indexed_ledger_corpus.txt
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_indexed_ledger.cpp -o $(BIN)/check_ledger_ledger_neg
	@awk 'BEGIN{d=0} /^S / && !d {c=substr($$2,1,1); $$2=(c=="0"?"1":"0") substr($$2,2); d=1} {print}' indexed_ledger_corpus.txt > $(BIN)/ledger_corrupt_corpus_neg.txt
	@cmp -s indexed_ledger_corpus.txt $(BIN)/ledger_corrupt_corpus_neg.txt && { echo "  FAIL negative control: corruption was a no-op (no S line?)"; exit 1; } || true
	@$(BIN)/check_ledger_ledger_neg $(BIN)/ledger_corrupt_corpus_neg.txt >/dev/null 2>&1; rc=$$?; \
	if [ $$rc -eq 1 ]; then echo "  OK   negative control: corrupted root fails the differential (exit 1)"; \
	else echo "  FAIL negative control: corrupted root gave exit $$rc, expected 1 (root mismatch)"; exit 1; fi
poseidon2_constants.hpp: ../../prover/validity/vendor/koalabear_poseidon2_v3_truth.json gen_constants.py
	python3 gen_constants.py
check-xmss-w24:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_xmss_w24.cpp -o $(BIN)/check_specie_xmss_w24 && $(BIN)/check_specie_xmss_w24

check-xmss-kats:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_xmss_kats.cpp -o $(BIN)/check_xmss_kats && $(BIN)/check_xmss_kats

check-xmss-sig-kats:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_xmss_signature_kats.cpp -o $(BIN)/check_xmss_sig && $(BIN)/check_xmss_sig

check-xmss-bds:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_xmss_bds.cpp -o $(BIN)/check_xmss_bds && $(BIN)/check_xmss_bds

check-xmss-robustness:
	$(CXX) $(STD) -O2 -DNDEBUG -DSPECIE_ALLOW_NDEBUG $(WARN) -I. $(TEST_SRC)/check_xmss_robustness.cpp -o $(BIN)/check_xmss_rob && $(BIN)/check_xmss_rob

check-ledger:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_ledger.cpp -o $(BIN)/check_ledger && $(BIN)/check_ledger
check-differential: ../test/fixtures/differential_corpus.txt
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_differential.cpp -o $(BIN)/check_differential && $(BIN)/check_differential
check-differential-abi: ../test/fixtures/differential_corpus.txt
	$(CXX) $(CXXFLAGS) -Wno-comment -I.. -I../src $(TEST_SRC)/check_differential_abi.cpp ../src/ledger/ledger_abi.cpp -o $(BIN)/check_differential_abi && $(BIN)/check_differential_abi
check-capacity-differential: ../test/fixtures/capacity_class_vectors.txt
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_capacity_differential.cpp -o $(BIN)/check_capacity_differential && $(BIN)/check_capacity_differential
check-coinbase-value: ledger.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_coinbase_value.cpp -o $(BIN)/check_coinbase_value && $(BIN)/check_coinbase_value
check-coinbase-kats: ../../conformance/coinbase_kats.json poseidon2_w24.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_coinbase_kats.cpp -o $(BIN)/check_coinbase_kats && $(BIN)/check_coinbase_kats
check-emission-supply: ledger.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_emission_supply.cpp -o $(BIN)/check_emission_supply && $(BIN)/check_emission_supply
check-fee-model-kats: ../../conformance/fee_model_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_fee_model_kats.cpp -o $(BIN)/check_fee_model && $(BIN)/check_fee_model
check-signing-domain: signing_domain.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_signing_domain.cpp -o $(BIN)/check_signing_domain && $(BIN)/check_signing_domain
check-capacity-class: ledger.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_capacity_class.cpp -o $(BIN)/check_capacity_class && $(BIN)/check_capacity_class

check-occupancy-kats: ../../conformance/occupancy_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_occupancy_kats.cpp -o $(BIN)/check_occupancy && $(BIN)/check_occupancy

check-history-kats: ../../conformance/history_accumulator_kats.json history_w24.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_history_kats.cpp -o $(BIN)/check_history && $(BIN)/check_history

check-ring: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_ring.cpp -o $(BIN)/check_ring && $(BIN)/check_ring
check-payload:
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_payload.cpp -o $(BIN)/check_payload && $(BIN)/check_payload
check-wots: poseidon2_constants.hpp ../../conformance/xmss_signature_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_wots.cpp -o $(BIN)/check_wots && $(BIN)/check_wots
# spec: def:digest, def:wots
check-wots-digits: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_wots_digits.cpp -o $(BIN)/check_wots_digits && $(BIN)/check_wots_digits
check-zero-ladder: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_zero_ladder.cpp -o $(BIN)/check_zero_ladder && $(BIN)/check_zero_ladder
# spec: def:nullifierset
check-nullifier-genesis: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_nullifier_genesis.cpp -o $(BIN)/check_nullifier_genesis && $(BIN)/check_nullifier_genesis
# spec: def:nullifierset
check-nullifier-kats: poseidon2_constants.hpp ../../conformance/nullifier_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_nullifier_kats.cpp -o $(BIN)/check_nullifier_kats && $(BIN)/check_nullifier_kats
# spec: def:registry
# The anchor-advance KATs use RegistryTree::advance, a test-only seam.
check-registry-kats: poseidon2_constants.hpp ../../conformance/registry_kats.json
	$(CXX) $(CXXFLAGS) -DSPECIE_TEST_SEAMS $(TEST_SRC)/check_registry_kats.cpp -o $(BIN)/check_registry_kats && $(BIN)/check_registry_kats
# spec: rule:bridgeregister
check-registration-kats: poseidon2_constants.hpp ../../conformance/registration_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_registration_kats.cpp -o $(BIN)/check_registration_kats && $(BIN)/check_registration_kats
# spec: rule:bridgein
check-bridge-release-kats: poseidon2_constants.hpp ../../conformance/bridge_release_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_bridge_release_kats.cpp -o $(BIN)/check_bridge_release && $(BIN)/check_bridge_release
# spec: def:register
check-bridge-coin-kats: poseidon2_constants.hpp ../../conformance/bridge_mint_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_bridge_coin_kats.cpp -o $(BIN)/check_bridge_coin && $(BIN)/check_bridge_coin
check-bridge-mint-kats: ../../conformance/bridge_mint_kats.json poseidon2_w24.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_bridge_mint_kats.cpp -o $(BIN)/check_bridge_mint && $(BIN)/check_bridge_mint
check-wallet-kats: poseidon2_constants.hpp ../../conformance/wallet_kats.json
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_wallet_kats.cpp -o $(BIN)/check_wallet_kats && $(BIN)/check_wallet_kats
check-recover-kats: ../../conformance/wallet_kats.json wots_wallet.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_recover_kats.cpp -o $(BIN)/check_recover && $(BIN)/check_recover
check-exec: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_exec.cpp -o $(BIN)/check_exec && $(BIN)/check_exec
check-state-kats: ../../conformance/state_kats.json indexed_ledger.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_state_kats.cpp -o $(BIN)/check_state && $(BIN)/check_state

check-placement-kats: ../../conformance/placement_kats.json indexed_ledger.hpp
	$(CXX) $(CXXFLAGS) $(TEST_SRC)/check_placement_kats.cpp -o $(BIN)/check_placement && $(BIN)/check_placement

BOOST_INC ?= $(shell brew --prefix boost 2>/dev/null)/include
.PHONY: test test-ledger test-state_tree test-state_engine
test: test-ledger test-state_tree test-state_engine
test-ledger: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(BOOST_CPPFLAGS) $(TEST_SRC)/ledger_test.cpp -o $(BIN)/ledger_test && $(BIN)/ledger_test
test-state_tree: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(BOOST_CPPFLAGS) $(TEST_SRC)/state_tree_test.cpp -o $(BIN)/state_tree_test && $(BIN)/state_tree_test
test-state_engine: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(BOOST_CPPFLAGS) $(TEST_SRC)/state_engine_test.cpp -o $(BIN)/state_engine_test && $(BIN)/state_engine_test

LEVELDB_PREFIX ?= /usr/local
.PHONY: test-state_engine_ldb test-indexed_engine_ldb test-indexed_engine_inc_ldb test-indexed_engine_inc_io
test-state_engine_ldb: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/state_engine_ldb_test.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/state_engine_ldb_test \
	  && $(BIN)/state_engine_ldb_test
test-indexed_engine_ldb: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_ldb_test.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_ldb_test \
	  && $(BIN)/ledger_indexed_engine_ldb_test
test-indexed_engine_inc_ldb: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_ldb_test.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_inc_ldb_test \
	  && $(BIN)/ledger_indexed_engine_inc_ldb_test
test-indexed_engine_inc_io: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_io_test.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_inc_io_test \
	  && $(BIN)/ledger_indexed_engine_inc_io_test
asan-indexed_engine_inc_io: poseidon2_constants.hpp
	$(CXX) $(SANFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_io_test.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/asan_ledger_indexed_engine_inc_io_test \
	  && $(BIN)/asan_ledger_indexed_engine_inc_io_test

ROUNDS ?= 250
SEED ?= 0xC0FFEE1234ABCD
.PHONY: fuzz-state_engine fuzz-indexed_engine_inc fuzz-indexed_engine_inc_placed
fuzz-state_engine: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/state_engine_fuzz.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/state_engine_fuzz \
	  && $(BIN)/state_engine_fuzz $(ROUNDS) $(SEED)

SEED2 ?= 0xBEEF5117C0DE
SEED3 ?= 0x9ACED1CE
fuzz-indexed_engine_inc: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_fuzz.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_inc_fuzz \
	  && $(BIN)/ledger_indexed_engine_inc_fuzz $(ROUNDS) $(SEED2)

fuzz-indexed_engine_inc_placed: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_placed_fuzz.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_inc_placed_fuzz \
	  && $(BIN)/ledger_indexed_engine_inc_placed_fuzz $(ROUNDS) $(SEED3)

N ?= 1000000
CAP ?= 1000000
.PHONY: scale-state_engine
scale-state_engine: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/state_engine_scale.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/state_engine_scale \
	  && $(BIN)/state_engine_scale $(N) $(CAP)

.PHONY: scale-indexed_engine
scale-indexed_engine: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_scale.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_scale \
	  && $(BIN)/ledger_indexed_engine_scale $(N) $(CAP)

.PHONY: scale-indexed_engine_inc
scale-indexed_engine_inc: poseidon2_constants.hpp
	$(CXX) $(CXXFLAGS) $(LDB_CPPFLAGS) $(TEST_SRC)/indexed_engine_inc_scale.cpp \
	  $(LDB_LDFLAGS) -o $(BIN)/ledger_indexed_engine_inc_scale \
	  && $(BIN)/ledger_indexed_engine_inc_scale $(N) $(CAP)

.PHONY: check-engines
check-engines: test-state_engine_ldb test-indexed_engine_ldb test-indexed_engine_inc_ldb test-indexed_engine_inc_io asan-indexed_engine_inc_io \
               fuzz-state_engine fuzz-indexed_engine_inc fuzz-indexed_engine_inc_placed scale-indexed_engine_inc
	@echo "==== check-engines: durable-engine differential + crash + fuzz gate GREEN ===="
