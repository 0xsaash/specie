// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the bridge registration gate against conformance/registration_kats.json. A
// registration is the root of trust for every later release from that chain. Covers the valid
// and reject cases, the registry roots before and after, and the reject precedence (envelope,
// then duplicate, then fee): a registration that is both a duplicate and has an unsupported
// envelope version must report the envelope violation. Each rejected registration, applied through
// BridgeState::ApplyBlock after a valid one in the same block, must leave BridgeStateRoot unchanged.
#include <consensus/bridge_register_gate.hpp>
#include <chainstate/bridge_state.hpp>
#include <consensus/registry_tree.hpp>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

using specie::consensus::CheckRegistration;
using specie::consensus::RegistrationError;
using specie::tx::SpecieTransaction;
using specie::tx::Word;
using specie_core::RegistryTree;
using specie_core::W12;

namespace {

Word WordFromKatHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  uint32_t limbs[12];
  for (int i = 0; i < 12; ++i)
    limbs[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  Word w{};
  specie::ledger::WordToBytes(limbs, w.data());
  return w;
}

std::string HexW(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}

W12 ToLimbs(const Word& w) {
  W12 out{};
  specie::ledger::WordFromBytes(w.data(), out.data());
  return out;
}

UniValue LoadKat() {
  std::ifstream f("conformance/registration_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/registration_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  return j;
}

SpecieTransaction::RegParams ParamsFrom(const UniValue& e) {
  SpecieTransaction::RegParams p;
  p.envelope_version = e["envelope_version"].getInt<uint32_t>();
  return p;
}

}

BOOST_AUTO_TEST_SUITE(bridge_register_gate)

BOOST_AUTO_TEST_CASE(policy_constants_match_the_vector) {
  const UniValue j = LoadKat();
  BOOST_CHECK_EQUAL(j["registration_fee"].getInt<uint64_t>(),
                    static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS));

  const UniValue& sv = j["supported_envelope_versions"];
  BOOST_REQUIRE(sv.isArray() && sv.size() == 1);
  BOOST_CHECK_EQUAL(sv[0].getInt<uint32_t>(), 1u);
  BOOST_CHECK(specie::consensus::IsSupportedEnvelopeVersion(1u));
  BOOST_CHECK(!specie::consensus::IsSupportedEnvelopeVersion(2u));

  const UniValue& e = j["envelope_conformance"];
  BOOST_CHECK_EQUAL(e["release_trace_width"].getInt<uint32_t>(), specie::consensus::ENV_RELEASE_TRACE_WIDTH);
  BOOST_CHECK_EQUAL(e["release_num_pis"].getInt<uint32_t>(), specie::consensus::ENV_RELEASE_NUM_PIS);
  BOOST_CHECK_EQUAL(e["min_num_queries"].getInt<uint32_t>(), specie::consensus::ENV_MIN_NUM_QUERIES);
  BOOST_CHECK_EQUAL(e["min_pow_bits"].getInt<uint32_t>(), specie::consensus::ENV_MIN_POW_BITS);
}

BOOST_AUTO_TEST_CASE(the_valid_block_registrations_all_pass) {
  const UniValue j = LoadKat();
  const UniValue& blk = j["block"];
  BOOST_REQUIRE(blk.isArray() && blk.size() == 2);
  for (size_t i = 0; i < blk.size(); ++i)
    BOOST_CHECK_MESSAGE(CheckRegistration(ParamsFrom(blk[i]), blk[i]["fee_burned"].getInt<uint64_t>(), false) ==
                            RegistrationError::Ok,
                        "block registration " << i << " must pass the gate");
}

BOOST_AUTO_TEST_CASE(each_reject_case_produces_its_named_reason) {
  const UniValue j = LoadKat();
  const UniValue& rs = j["rejects"];
  // spec: rule:bridgeregister
  BOOST_REQUIRE(rs.isArray() && rs.size() == 4);

  for (size_t i = 0; i < rs.size(); ++i) {
    const UniValue& r = rs[i];
    const std::string name = r["name"].get_str();
    const std::string want = r["expect"].get_str();
    const bool dup = (name == "duplicate");
    const RegistrationError got = CheckRegistration(ParamsFrom(r), r["fee_burned"].getInt<uint64_t>(), dup);

    RegistrationError expect = RegistrationError::Ok;
    if (want == "EnvelopeViolation")
      expect = RegistrationError::EnvelopeViolation;
    else if (want == "Duplicate")
      expect = RegistrationError::Duplicate;
    else if (want == "FeeInsufficient")
      expect = RegistrationError::FeeInsufficient;
    else
      BOOST_FAIL("unrecognised expect value: " + want);

    BOOST_CHECK_MESSAGE(got == expect,
                        "reject case '" << name << "' must produce " << want << " (got " << static_cast<int>(got)
                                        << ")");
  }
}

BOOST_AUTO_TEST_CASE(envelope_outranks_duplicate_and_fee) {
  const UniValue j = LoadKat();
  const UniValue& bad_env = j["rejects"][1];
  auto p = ParamsFrom(bad_env);

  BOOST_CHECK_MESSAGE(CheckRegistration(p, 0, true) == RegistrationError::EnvelopeViolation,
                      "envelope precedes duplicate AND fee — a registration failing all three reports the envelope");
}

BOOST_AUTO_TEST_CASE(duplicate_outranks_fee) {
  const UniValue j = LoadKat();
  auto p = ParamsFrom(j["block"][0]);

  BOOST_CHECK_MESSAGE(CheckRegistration(p, 0, true) == RegistrationError::Duplicate,
                      "duplicate precedes fee — a duplicate that also underpays reports the duplicate");
  BOOST_CHECK_MESSAGE(CheckRegistration(p, 0, false) == RegistrationError::FeeInsufficient,
                      "...and with no duplicate, the same underpayment reports the fee");
}

BOOST_AUTO_TEST_CASE(pre_and_post_roots_reproduce) {
  const UniValue j = LoadKat();

  RegistryTree reg;
  const UniValue& pre = j["pre_registration"];
  BOOST_REQUIRE(reg.register_chain(ToLimbs(WordFromKatHex(pre["chain_id"].get_str())),
                                   ToLimbs(WordFromKatHex(pre["anchor_genesis"].get_str()))) != UINT64_MAX);
  BOOST_CHECK_MESSAGE(HexW(reg.root()) == j["pre_root"].get_str(),
                      "the pre-existing registration must give pre_root — else the block below starts from a different "
                      "history than the vector describes");

  const UniValue& blk = j["block"];
  for (size_t i = 0; i < blk.size(); ++i) {
    const auto p = ParamsFrom(blk[i]);
    const W12 cid = ToLimbs(WordFromKatHex(blk[i]["chain_id"].get_str()));
    BOOST_REQUIRE(CheckRegistration(p, blk[i]["fee_burned"].getInt<uint64_t>(), reg.contains(cid)) ==
                  RegistrationError::Ok);
    BOOST_REQUIRE(reg.register_chain(cid, ToLimbs(WordFromKatHex(blk[i]["anchor_genesis"].get_str()))) != UINT64_MAX);
  }
  BOOST_CHECK_EQUAL(HexW(reg.root()), j["post_root"].get_str());
}

BOOST_AUTO_TEST_CASE(rejected_registrations_leave_bridge_state_root_unchanged) {
  using specie::chainstate::BridgeState;
  const UniValue j = LoadKat();

  auto make_params = [](uint8_t seed, uint32_t env) {
    SpecieTransaction::RegParams p;
    p.burn_contract[0] = seed;
    p.anchor_genesis[0] = static_cast<uint8_t>(seed + 1);
    p.recovery_rule[0] = static_cast<uint8_t>(seed + 2);
    p.release_vk_commit[0] = static_cast<uint8_t>(seed + 3);
    p.envelope_version = env;
    return p;
  };
  auto make_tx = [](const SpecieTransaction::RegParams& p) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.reg_params = p;
    return t;
  };
  const uint64_t kFullFee = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
  constexpr uint64_t kHeight = 10;

  const auto existing = make_params(0x10, 1);

  // Control: a valid registration does move the root, so the unchanged-root checks below can fail.
  {
    BridgeState bs;
    bs.SeedRegParamsForTest(existing);
    const Word before = bs.BridgeStateRoot();
    specie::tx::BlockBody bb;
    bb.txs.push_back(make_tx(make_params(0x20, 1)));
    BOOST_REQUIRE(
        bs.ApplyBlock(bb, [&](const SpecieTransaction&) { return kFullFee; }, kHeight) == BridgeState::ApplyError::Ok);
    BOOST_REQUIRE(bs.BridgeStateRoot() != before);
  }

  const UniValue& rs = j["rejects"];
  BOOST_REQUIRE(rs.isArray() && rs.size() == 4);
  for (size_t i = 0; i < rs.size(); ++i) {
    const UniValue& r = rs[i];
    const std::string name = r["name"].get_str();
    const std::string want = r["expect"].get_str();
    BOOST_REQUIRE_MESSAGE(r.exists("root_unchanged") && r["root_unchanged"].get_bool(),
                          "reject case '" << name << "' must declare root_unchanged");

    BridgeState::ApplyError expect = BridgeState::ApplyError::Ok;
    if (want == "EnvelopeViolation")
      expect = BridgeState::ApplyError::EnvelopeViolation;
    else if (want == "Duplicate")
      expect = BridgeState::ApplyError::Duplicate;
    else if (want == "FeeInsufficient")
      expect = BridgeState::ApplyError::FeeInsufficient;
    else
      BOOST_FAIL("unrecognised expect value: " + want);

    BridgeState bs;
    bs.SeedRegParamsForTest(existing);
    const Word before = bs.BridgeStateRoot();

    // A valid registration precedes the rejected one in the same block; it must be unwound too.
    const auto ok = make_params(static_cast<uint8_t>(0x40 + 8 * i), 1);
    const auto bad = (name == "duplicate")
                         ? existing
                         : make_params(static_cast<uint8_t>(0x80 + 8 * i), r["envelope_version"].getInt<uint32_t>());
    const uint64_t bad_fee = r["fee_burned"].getInt<uint64_t>();

    specie::tx::BlockBody bb;
    bb.txs.push_back(make_tx(ok));
    bb.txs.push_back(make_tx(bad));
    const auto fee_for = [&](const SpecieTransaction& t) {
      return t.reg_params.burn_contract == bad.burn_contract ? bad_fee : kFullFee;
    };

    const auto got = bs.ApplyBlock(bb, fee_for, kHeight);
    BOOST_CHECK_MESSAGE(got == expect,
                        "reject case '" << name << "' must produce " << want << " (got " << static_cast<int>(got)
                                        << ")");
    BOOST_CHECK_MESSAGE(bs.BridgeStateRoot() == before,
                        "reject case '" << name << "' must leave BridgeStateRoot unchanged");
    const Word ok_cid = specie::tx::RegParamsChainId(ok);
    BOOST_CHECK_MESSAGE(!bs.IsRegistered(ok_cid),
                        "reject case '" << name << "': the earlier registration must be reverted");
    BOOST_CHECK_MESSAGE(!bs.RegWordsFor(ok_cid).has_value(),
                        "reject case '" << name << "': reverted registration must not keep its words");
    if (name != "duplicate")
      BOOST_CHECK(!bs.IsRegistered(specie::tx::RegParamsChainId(bad)));
  }
}

BOOST_AUTO_TEST_CASE(the_fee_leg_is_view_dependent_despite_comparing_against_a_constant) {
  const UniValue j = LoadKat();
  auto p = ParamsFrom(j["block"][0]);

  specie::tx::SpecieTransaction t;
  t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  t.reg_params = p;
  const uint64_t in_amount = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS) * 4;
  t.inputs.push_back({in_amount, {}, {}, {}, 0});
  t.outputs.push_back({static_cast<uint64_t>(specie::consensus::FLOOR_UNITS), {}, {}});

  const uint64_t burn_cheap = specie::chainstate::BridgeState::BurnedFeeAt(1, 1)(t);
  const uint64_t burn_dear = specie::chainstate::BridgeState::BurnedFeeAt(1'000'000, 1'000'000)(t);

  BOOST_TEST_MESSAGE("same tx burns " << burn_cheap << " at (base_fee 1, height 1) and " << burn_dear
                                      << " at (base_fee 1e6, height 1e6)");
  BOOST_CHECK_MESSAGE(burn_cheap != burn_dear,
                      "the canonical burn is net of realized + security fee, both per-BLOCK, so the SAME transaction "
                      "must burn different amounts in different blocks; if these are equal the fee leg really is "
                      "view-free and its penalty category should be revisited");
  BOOST_CHECK_MESSAGE(burn_cheap > burn_dear, "a dearer block takes more in fees and leaves less to burn");

  bool found = false;
  uint64_t at_amount = 0, paid = 0, short_paid = 0;
  for (uint64_t extra = 0; extra <= 60'000 && !found; extra += 250) {
    t.inputs[0].amount = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS) +
                         static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS) + extra;
    const uint64_t bc = specie::chainstate::BridgeState::BurnedFeeAt(1, 1)(t);
    const uint64_t bd = specie::chainstate::BridgeState::BurnedFeeAt(1'000'000, 1'000'000)(t);
    if (CheckRegistration(p, bc, false) == RegistrationError::Ok &&
        CheckRegistration(p, bd, false) == RegistrationError::FeeInsufficient) {
      found = true;
      at_amount = t.inputs[0].amount;
      paid = bc;
      short_paid = bd;
    }
  }
  BOOST_CHECK_MESSAGE(
      found,
      "there must be a funding amount whose registration PAYS its fee in one honest node's view and "
      "UNDERPAYS in another's — that is what makes `.4` view-dependent, and what forbids mapping it to a "
      "punishing reject category (see RejectPeerPenaltyCategory in mempool.hpp)");
  if (found) {
    BOOST_TEST_MESSAGE("straddles at input " << at_amount << ": burns " << paid << " (Ok) in the cheap view and "
                                             << short_paid << " (FeeInsufficient) in the dear one");
  }
}

BOOST_AUTO_TEST_SUITE_END()
