// registration_prescreen_tests: pins the order of the registration envelope gate and value gate.
//
// block_commit.cpp screens CheckRegistrationEnvelope before specie_ledger_check_block_view, so a
// block with a malformed registration is refused as BRIDGE_MISMATCH, not by the conservation failure.
// The gate's own precedence is envelope -> duplicate -> fee (rule:bridgeregister .2/.3/.4); only the
// envelope leg runs early, since it reads only the RegParams and cannot differ between nodes.
// The body is refused by both gates, so the test asserts which reject occurs. A control with a
// supported envelope and the same body must still be refused, as VALUE_FAIL.
// The registration tx has zero inputs, so no signature fixture is needed to reach the gate.

#include <chainstate/block_commit.hpp>
#include <chainstate/body_store.hpp>
#include <consensus/bridge_register_gate.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/coin_state.hpp>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <filesystem>
#include <string>
#include <vector>

namespace sfs = std::filesystem;

namespace {

specie::tx::Word Pat(uint8_t base) {
  specie::tx::Word w{};
  for (size_t i = 0; i < w.size(); ++i)
    w[i] = static_cast<uint8_t>(base + i);
  return w;
}

specie::tx::BlockBody BodyWithRegistration(uint32_t envelope_version, uint64_t height) {
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(height), Pat(0x20)});
  specie::tx::SpecieTransaction t{};
  t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  t.expiry_height = height + 1'000'000;
  t.reg_params.envelope_version = envelope_version;
  t.outputs.push_back({1000, Pat(0x30), Pat(0x40)});
  bb.txs.push_back(t);
  return bb;
}

struct Harness {
  sfs::path tmp;
  specie::chainstate::BodyStore bodies;
  specie::storage::BlockDB db;
  specie::ledger::CoinState eng;
  specie::chainstate::BlockCommit commit;

  explicit Harness(const char* name)
      : tmp(sfs::temp_directory_path() / name),
        bodies((sfs::remove_all(tmp), sfs::create_directories(tmp), tmp / "blocks")), db(tmp / "blockdb", false, true),
        eng(tmp / "coinstate"), commit(bodies, db, eng) {}

  specie::chainstate::CommitResult Connect(const specie::tx::BlockBody& bb, uint64_t height) {
    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    std::array<uint8_t, 48> state_root{};
    std::array<uint8_t, 48> bridge_root{};
    std::array<uint8_t, 48> op_digest{};
    std::array<uint8_t, 32> block_hash{};
    block_hash.fill(0x5A);
    const std::vector<uint8_t> effects{0x00, 0x00, 0x00, 0x00};
    const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };
    return commit.Connect(height,
                          0,
                          block_hash,
                          state_root,
                          std::span<const uint8_t>(bridge_root.data(), bridge_root.size()),
                          std::span<const uint8_t>(op_digest.data(), op_digest.size()),
                          make_entry,
                          body,
                          effects,
                          {});
  }
};

}

BOOST_AUTO_TEST_SUITE(registration_prescreen_tests)

BOOST_AUTO_TEST_CASE(a_malformed_registration_answers_before_the_value_gate) {
  Harness h("specie-regscreen-malformed");
  const uint64_t height = 1000;

  BOOST_REQUIRE(specie::consensus::CheckRegistrationEnvelope(specie::tx::SpecieTransaction::RegParams{}) !=
                specie::consensus::RegistrationError::Ok);

  BOOST_CHECK_MESSAGE(h.Connect(BodyWithRegistration(0, height), height) ==
                          specie::chainstate::CommitResult::BRIDGE_MISMATCH,
                      "a malformed registration must report BRIDGE_MISMATCH, not the value gate's verdict: the "
                      "envelope leg is screened before specie_ledger_check_block_view");
}

BOOST_AUTO_TEST_CASE(the_same_body_with_a_supported_envelope_is_refused_by_the_value_gate) {
  Harness h("specie-regscreen-supported");
  const uint64_t height = 1000;

  specie::tx::SpecieTransaction::RegParams ok{};
  ok.envelope_version = 1;
  BOOST_REQUIRE(specie::consensus::CheckRegistrationEnvelope(ok) == specie::consensus::RegistrationError::Ok);

  const specie::chainstate::CommitResult r = h.Connect(BodyWithRegistration(1, height), height);
  BOOST_CHECK_MESSAGE(r != specie::chainstate::CommitResult::BRIDGE_MISMATCH,
                      "a SUPPORTED envelope must not trip the registration pre-screen");
  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::VALUE_FAIL,
                      "the body must still be refused by the value gate (n_in == 0 is invalid), or the ordering "
                      "assertion in the case above is vacuous");
}

// With K registrations in one block, the one malformed envelope is found wherever it sits: first,
// in the middle or last. The control with all K envelopes supported is not refused by the screen.
BOOST_AUTO_TEST_CASE(a_malformed_registration_among_k_is_found_at_any_position) {
  const uint64_t height = 1000;
  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  auto body = [&](size_t bad_at) {
    specie::tx::BlockBody bb = BodyWithRegistration(1, height);
    const auto reg = bb.txs[0];
    bb.txs.clear();
    for (size_t i = 0; i < K; ++i) {
      auto t = reg;
      t.reg_params.burn_contract = Pat(static_cast<uint8_t>(i));
      if (i == bad_at)
        t.reg_params.envelope_version = 0;
      bb.txs.push_back(t);
    }
    return bb;
  };
  for (size_t at : {size_t{0}, K / 2, K - 1}) {
    Harness h(("specie-regscreen-k-" + std::to_string(at)).c_str());
    BOOST_CHECK_MESSAGE(h.Connect(body(at), height) == specie::chainstate::CommitResult::BRIDGE_MISMATCH,
                        "the malformed registration at position " << at << " of " << K << " is screened");
  }
  Harness h("specie-regscreen-k-none");
  const specie::chainstate::CommitResult r = h.Connect(body(K), height);
  BOOST_CHECK_MESSAGE(r != specie::chainstate::CommitResult::BRIDGE_MISMATCH, "K supported envelopes pass the screen");
  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::VALUE_FAIL,
                      "and reach the value gate, which refuses the zero-input body; got " << static_cast<int>(r));
}

BOOST_AUTO_TEST_SUITE_END()
