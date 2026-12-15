// Copyright (c) 2026 The Specie developers
// Shared fixtures for tests that connect bridge-bearing bodies through BlockCommit directly: canonical
// registration parameters, batch witnesses, and a harness with a durable coin state, a bridge state and
// a signing key. ConnectBody computes the honest state and bridge roots for the body it is given.

#pragma once

#include <chainstate/block_commit.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/wallet_abi.hpp>
#include <consensus/wots_wallet.hpp>
#include <consensus/xmss_w24.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/ledger_abi.h>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>
#include <uint256.h>
#include "util/placed_record.hpp"

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <optional>
#include <span>
#include <string>
#include <system_error>
#include <vector>

namespace specie::testutil::k32 {

namespace sfs = std::filesystem;
using specie::chainstate::CommitResult;
using specie::tx::BlockBody;
using specie::tx::ReleaseWitness;
using specie::tx::SpecieTransaction;
using specie::tx::Word;

// Leaf-0 signer for a fixed test seed. The production signer refolds the whole XMSS tree on every
// call; the auth path for leaf 0 depends only on the seed, so it is built once per seed here and each
// signature pays only for its WOTS part. The first signature per seed is compared byte for byte with
// specie_sig_sign, so the shortcut cannot drift from the production encoding unnoticed.
inline std::vector<uint8_t> SignLeaf0(const std::array<uint8_t, 48>& seed, const Word& dig) {
  struct Cached {
    std::array<uint8_t, 48> seed{};
    specie_wots::W12 sk_seed{};
    specie_xmss::KpSeed kp_tree{};
    std::vector<specie_wots::W12> auth;
    bool checked = false;
  };
  static std::vector<Cached> cache;
  Cached* c = nullptr;
  for (auto& e : cache)
    if (e.seed == seed)
      c = &e;
  if (c == nullptr) {
    Cached e;
    e.seed = seed;
    specie_wots::wallet::expand_seed_xmss(seed, e.sk_seed, e.kp_tree);
    const auto tree = specie_xmss::keygen((int)specie_xmss::H, e.sk_seed, e.kp_tree);
    e.auth = specie_xmss::auth_path((int)specie_xmss::H, tree.first, e.kp_tree, 0);
    cache.push_back(std::move(e));
    c = &cache.back();
  }
  specie_xmss::WireSignature ws;
  ws.wots = specie_wots::sign(
      specie_wots::keygen(specie_xmss::wots_sk(c->sk_seed, 0), specie_xmss::wots_kp_for_leaf(c->kp_tree, 0)),
      specie_wots::message_digits(specie_wallet_abi::word_from_bytes(dig.data())));
  ws.auth = c->auth;
  ws.leaf_index = 0;
  ws.kp_tree = c->kp_tree;
  std::vector<uint8_t> sig = specie_xmss::serialize(ws);
  if (!c->checked) {
    size_t n = specie_xmss::XMSS_SIG_BYTES;
    std::vector<uint8_t> ref(n);
    BOOST_REQUIRE(specie_sig_sign(seed.data(), dig.data(), ref.data(), &n) == 1);
    ref.resize(n);
    BOOST_REQUIRE_MESSAGE(sig == ref, "cached leaf-0 signer must match specie_sig_sign byte for byte");
    c->checked = true;
  }
  return sig;
}

inline Word W(uint8_t seed) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

inline SpecieTransaction::RegParams ValidRegParams(uint8_t anchor_seed) {
  SpecieTransaction::RegParams p{};
  p.burn_contract = W(0x11);
  p.anchor_genesis = W(anchor_seed);
  p.recovery_rule = W(0x22);
  p.release_vk_commit = W(0x33);
  p.envelope_version = 1;
  p.staleness_window = 12;
  return p;
}

inline ReleaseWitness MakeWitness(uint32_t b_cnt, const SpecieTransaction::RegParams& p) {
  ReleaseWitness w;
  w.b_cnt = b_cnt;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  w.params[specie::tx::pw::BURN_CONTRACT] = p.burn_contract;
  w.params[specie::tx::pw::ANCHOR_GENESIS] = p.anchor_genesis;
  w.params[specie::tx::pw::RECOVERY_RULE] = p.recovery_rule;
  w.params[specie::tx::pw::RELEASE_VK_COMMIT] = p.release_vk_commit;
  Word cfg{};
  cfg[0] = static_cast<uint8_t>(p.envelope_version & 0xFF);
  cfg[1] = static_cast<uint8_t>((p.envelope_version >> 8) & 0xFF);
  cfg[2] = static_cast<uint8_t>((p.envelope_version >> 16) & 0xFF);
  cfg[3] = static_cast<uint8_t>((p.envelope_version >> 24) & 0xFF);
  cfg[4] = static_cast<uint8_t>(p.staleness_window & 0xFF);
  cfg[5] = static_cast<uint8_t>((p.staleness_window >> 8) & 0xFF);
  cfg[6] = static_cast<uint8_t>((p.staleness_window >> 16) & 0xFF);
  cfg[7] = static_cast<uint8_t>((p.staleness_window >> 24) & 0xFF);
  w.params[specie::tx::pw::CFG] = cfg;
  return w;
}

inline ReleaseWitness MakeWitness(uint32_t b_cnt = 1) {
  return MakeWitness(b_cnt, ValidRegParams(0x90));
}

struct DirectCommitHarness {
  sfs::path tmp;
  specie::chainstate::BodyStore bodies;
  specie::storage::BlockDB db;
  specie::ledger::CoinState eng;
  specie::chainstate::BridgeState bridge;
  specie::chainstate::BlockCommit commit;
  std::array<uint8_t, 48> seed{};
  Word owner{};
  uint64_t height = specie::consensus::AGG_LAG + 1;
  uint64_t base_fee = specie::consensus::BASE_FEE_GENESIS;
  uint256 prev_hash{};

  explicit DirectCommitHarness(const char* tag)
      : tmp(sfs::temp_directory_path() / (std::string("specie-bridge-k32-direct-") + tag)),
        bodies((sfs::remove_all(tmp), sfs::create_directories(tmp), tmp / "blocks")), db(tmp / "blockdb", false, true),
        eng(tmp / "coinstate"), commit(bodies, db, eng) {
    for (size_t i = 0; i < seed.size(); ++i)
      seed[i] = static_cast<uint8_t>(0x41 + i);
    BOOST_REQUIRE(specie_sig_keygen(seed.data(), owner.data()) == 1);
    commit.SetBridge(&bridge);
    prev_hash = *uint256::FromHex("0000000000000000000000000000000000000000000000000000000000000001");
  }

  ~DirectCommitHarness() {
    std::error_code ec;
    sfs::remove_all(tmp, ec);
  }

  specie::tx::TxInput SeedLiveCoin(uint64_t amount, uint8_t salt_seed) {
    specie::tx::TxInput in{};
    in.amount = amount;
    in.owner = owner;
    in.salt = W(salt_seed);
    Word c{};
    BOOST_REQUIRE(specie::tx::Commitment(in.amount, in.owner, in.salt, c));
    std::vector<uint8_t> eff;
    const uint32_t one = 1;
    eff.push_back(one & 0xFF);
    eff.push_back(0);
    eff.push_back(0);
    eff.push_back(0);
    eff.push_back(0);
    eff.insert(eff.end(), c.begin(), c.end());
    Word root{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, eff, root, rec));
    return in;
  }

  void SignTx(SpecieTransaction& tx) const {
    Word dig{};
    BOOST_REQUIRE(specie::tx::Txid(tx, 3u, 0u, dig));
    tx.inputs[0].sig = SignLeaf0(seed, dig);
  }

  SpecieTransaction MakeSignedRegister(const specie::tx::TxInput& in,
                                       const SpecieTransaction::RegParams& p,
                                       uint8_t out_salt) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.expiry_height = height + 1000;
    t.inputs.push_back(in);
    const uint64_t realized = specie_realized_fee(base_fee, t.version, 1, 1);
    const uint64_t sec = specie_sec_fee(height, in.amount);
    const uint64_t reg_fee = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
    t.fee_max = realized + sec + 1000;
    t.outputs.push_back({in.amount - realized - sec - reg_fee, W(0x42), W(out_salt)});
    t.reg_params = p;
    SignTx(t);
    return t;
  }

  SpecieTransaction MakeSignedLock(const specie::tx::TxInput& in,
                                   const Word& cid,
                                   uint64_t a_lock,
                                   uint8_t out_salt) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = height + 1000;
    t.inputs.push_back(in);
    const uint64_t realized = specie_realized_fee(base_fee, t.version, 1, 1);
    const uint64_t sec = specie_sec_fee(height, in.amount);
    t.fee_max = realized + sec + 1000;
    t.outputs.push_back({in.amount - realized - sec - a_lock, W(0x52), W(out_salt)});
    t.a_lock = a_lock;
    t.chain_id = cid;
    t.mint_selector = 6;
    t.dest = W(0x62);
    t.nonce = W(static_cast<uint8_t>(out_salt + 0x10));
    SignTx(t);
    return t;
  }

  SpecieTransaction MakeSignedOrdinary(const specie::tx::TxInput& in, uint8_t out_salt) const {
    SpecieTransaction t;
    t.version = 1;
    t.expiry_height = height + 1000;
    t.inputs.push_back(in);
    const uint64_t realized = specie_realized_fee(base_fee, t.version, 1, 1);
    const uint64_t sec = specie_sec_fee(height, in.amount);
    t.fee_max = realized + sec + 1000;
    t.outputs.push_back({in.amount - realized - sec, W(0x72), W(out_salt)});
    SignTx(t);
    return t;
  }

  CommitResult ConnectBody(BlockBody bb,
                           uint256& out_hash,
                           std::optional<Word> override_bridge_root = std::nullopt,
                           bool skip_placement = false,
                           const std::vector<uint8_t>* raw_body = nullptr) {
    if (!skip_placement) {
      BOOST_REQUIRE(specie::chainstate::AssignPlacement(bb, eng, 0, height));
    }
    const std::vector<uint8_t> body_bytes = raw_body ? *raw_body : specie::tx::SerializeBlockBody(bb);

    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE(specie::chainstate::BuildBlockOps({}, bb, height, ops));
    std::vector<uint8_t> effects;
    specie::chainstate::SerializeEffects(ops, effects);

    specie::ledger::PlacedBlock placed;
    BOOST_REQUIRE(specie::chainstate::BuildPlacedBlock(ops, placed));
    Word expected_state_root{};
    {
      std::vector<uint8_t> tmp_journal;
      auto st = eng.ApplyPlaced(placed, expected_state_root, tmp_journal);
      if (st == specie::ledger::CoinStateStatus::OK) {
        Word reverted{};
        BOOST_REQUIRE(eng.RevertPlaced(tmp_journal, reverted) == specie::ledger::CoinStateStatus::OK);
      }
    }

    const Word bd = specie::chainstate::ComputeBridgeOpDigest(ops);
    Word expected_bridge_root{};
    if (override_bridge_root) {
      expected_bridge_root = *override_bridge_root;
    } else {
      auto scratch = bridge.ProjectionScratch();
      auto proj = scratch.ProjectOnto(bb, specie::chainstate::BridgeState::BurnedFeeAt(base_fee, height), bd, height);
      expected_bridge_root = proj.value_or(Word{});
    }

    static uint64_t seq = 10;
    out_hash = uint256{};
    const uint64_t id = ++seq;
    std::memcpy(out_hash.begin(), &id, sizeof(id));

    const specie::chainstate::BlockCommit::MakeIndexEntry mk = [](const FlatFilePos&) {
      return std::vector<uint8_t>(4, 0x01);
    };

    return commit.Connect(height,
                          base_fee,
                          std::span<const uint8_t>(out_hash.begin(), 32),
                          std::span<const uint8_t>(expected_state_root.data(), 48),
                          std::span<const uint8_t>(expected_bridge_root.data(), 48),
                          std::span<const uint8_t>(bd.data(), 48),
                          mk,
                          body_bytes,
                          effects,
                          {});
  }
};

}
