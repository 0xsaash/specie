// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the bridge-position rule (rule:bridgeposition): lock (v2) and register (v3) txs occupy a
// trailing suffix. An ordinary v1 tx after a bridge tx is rejected with BridgeTxNotLast; several
// consecutive bridge txs at the suffix are accepted. Drives the real validator over every ordered
// list of tx versions up to length three, using version-only txs over a minimal valid coinbase.
// The position check runs before value validation, so reject cases must return exactly
// BridgeTxNotLast and accept cases anything else.

#include <consensus/ledger.hpp>

#include <boost/test/unit_test.hpp>

#include <vector>

namespace {
using namespace specie_core;
constexpr int LEDGER_TREE_DEPTH = 372;

std::vector<Output> MinimalCoinbase(uint64_t height) {
  Output cb{};
  cb.amount = 1000;
  cb.owner = W12{};
  cb.owner[0] = 7;
  W12 ds{};
  coinbase_salt_12(height, 0, ds.data());
  cb.salt = ds;
  return {cb};
}
}

BOOST_AUTO_TEST_SUITE(bridge_position)

BOOST_AUTO_TEST_CASE(position_rule_matches_block_validator) {
  BOOST_CHECK((int)BlockReject::BridgeTxNotLast == 13);

  const uint64_t height = 1;
  const Params p{F_FEE, FLOOR};
  const FeeCtx fx{BASE_FEE_GENESIS, height};

  size_t n_reject = 0, n_accept = 0;
  for (unsigned length = 0; length <= 3; ++length) {
    unsigned combinations = 1;
    for (unsigned i = 0; i < length; ++i)
      combinations *= 3;
    for (unsigned code = 0; code < combinations; ++code) {
      std::vector<Tx> txs;
      unsigned remaining = code;
      bool seen_bridge = false;
      bool ordinary_after_bridge = false;
      for (unsigned t = 0; t < length; ++t) {
        Tx tx;
        tx.version = static_cast<uint8_t>(1 + remaining % 3);
        remaining /= 3;
        // spec: rule:bridgeposition
        if (tx.version == 2 || tx.version == 3)
          seen_bridge = true;
        else if (seen_bridge)
          ordinary_after_bridge = true;
        txs.push_back(tx);
      }

      StateTree st(LEDGER_TREE_DEPTH);
      Reject sub = Reject::None;
      const BlockReject rc = validate_block(MinimalCoinbase(height), txs, st, p, fx, &sub, nullptr);

      if (ordinary_after_bridge) {
        BOOST_CHECK_MESSAGE(rc == BlockReject::BridgeTxNotLast,
                            "length=" << length << " code=" << code << ": expected BridgeTxNotLast; got " << (int)rc);
        ++n_reject;
      } else {
        BOOST_CHECK_MESSAGE(rc != BlockReject::BridgeTxNotLast,
                            "length=" << length << " code=" << code << ": position rule must not fire");
        ++n_accept;
      }
    }
  }
  BOOST_CHECK_MESSAGE(n_reject > 0 && n_accept > 0,
                      "tests must include both accept and reject cases (accept=" << n_accept << " reject=" << n_reject
                                                                                 << ")");
}

BOOST_AUTO_TEST_SUITE_END()
