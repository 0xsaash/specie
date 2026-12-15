// Copyright (c) 2026 The Specie developers
// Block-composition matrix: block shapes generated from MAX_BRIDGE_PROOFS (K) and MAX_RELEASE_BATCHES (M),
// each connected through BlockCommit with real signed transactions, a durable coin state and the bridge.
//
// Every base shape is a block that must connect: ordinary transactions, registrations, locks and
// releases in different mixes, at 1, K-1 and K bridge ops, with releases split into 1..M batches. For a
// base that connects, the test also checks that the template policy would leave it unchanged, that each
// release's payloadRoot leaf commits the witness of the batch that covers it, that the verifier saw each
// batch once over its own releases, the reserves and nullifiers, and that a disconnect restores the coin
// state.
//
// Each base then yields mutants that break exactly one rule (K+1 ops, an ordinary tx after a bridge tx, a
// lock before its chain's registration, a coinbase one unit off, M+1 batches, coverage one short or long,
// an empty batch, a release one unit underfunded, a repeated nullifier, a batch spanning two chains).
// Every mutant must be refused with the coin state and bridge root untouched, and its base is the
// neighbour that shows the refusal came from that rule. Where the template or a single predicate owns the
// rule, the test also checks that layer agrees: the ceiling trims the mutant back to its base, the
// ordering pass restores the base order, and the parser refuses the bad batch section.
//
// The shapes are derived from K and M, so raising either limit widens the matrix without editing it.

#include "util/direct_commit_harness.hpp"

#include <chainstate/block_prescreen.hpp>
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/fold/mock_release.hpp>
#include <consensus/payload.hpp>
#include <ledger/payload_root.hpp>
#include <node/fee_assembly.hpp>
#include <tx/release_batch.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <span>
#include <string>
#include <vector>

using namespace specie::testutil::k32;
using specie::tx::BlockRelease;

namespace {

constexpr uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
constexpr uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
constexpr uint64_t kLock = 210'000;
constexpr uint64_t kGross = 30'000;
constexpr size_t kRelRecord = 48 + 8 + 48 + 48 + 4;

// A block's composition. Releases are all on chain A. When the block registers chains, its first lock
// goes into the first of them (so register-before-lock is exercised); every other lock goes into chain B.
struct Shape {
  std::string name;
  uint32_t n_ord{0}, n_reg{0}, n_lock{0}, n_rel{0};
  std::vector<uint32_t> batches;
  uint32_t ops() const { return n_reg + n_lock + n_rel; }
};

std::vector<uint32_t> Even(uint32_t n, uint32_t parts) {
  std::vector<uint32_t> v(parts, n / parts);
  for (uint32_t i = 0; i < n % parts; ++i)
    ++v[i];
  return v;
}

std::vector<Shape> BaseShapes() {
  std::vector<Shape> s;
  s.push_back({"ordinary only", 2, 0, 0, 0, {}});
  s.push_back({"one registration", 1, 1, 0, 0, {}});
  s.push_back({"one lock", 1, 0, 1, 0, {}});
  s.push_back({"one release", 1, 0, 0, 1, {1}});
  s.push_back({"register, lock and release", 1, 1, 1, 1, {1}});
  s.push_back({"K locks", 1, 0, K, 0, {}});
  s.push_back({"K registrations", 0, K, 0, 0, {}});
  s.push_back({"K releases in one batch", 0, 0, 0, K, {K}});
  s.push_back({"K releases in M batches", 1, 0, 0, K, Even(K, M)});
  {
    std::vector<uint32_t> uneven(M, 1);
    uneven[0] = K - (M - 1);
    s.push_back({"K releases, one large batch and M-1 single ones", 0, 0, 0, K, uneven});
  }
  s.push_back({"K-1 releases in M batches", 0, 0, 0, K - 1, Even(K - 1, M)});
  s.push_back({"K mixed, releases in M batches", 2, 1, K / 2 - 1, K / 2, Even(K / 2, M)});
  s.push_back({"K mixed, two registrations, two batches", 0, 2, K / 2 - 2, K / 2, Even(K / 2, 2)});
  s.push_back({"K-1 mixed, one batch", 1, 1, K / 2 - 2, K / 2, {K / 2}});
  return s;
}

enum class Mut {
  OverCeiling,
  OrdAfterBridge,
  LockBeforeRegister,
  CoinbaseShort,
  CoinbaseLong,
  ExtraBatch,
  CoverageShort,
  CoverageLong,
  EmptyBatch,
  Underfunded,
  DupNullifier,
  CrossChainBatch,
};

const char* Name(Mut m) {
  switch (m) {
  case Mut::OverCeiling:
    return "one bridge op over K";
  case Mut::OrdAfterBridge:
    return "an ordinary tx after a bridge tx";
  case Mut::LockBeforeRegister:
    return "a lock before its chain's registration";
  case Mut::CoinbaseShort:
    return "coinbase one unit short";
  case Mut::CoinbaseLong:
    return "coinbase one unit over";
  case Mut::ExtraBatch:
    return "M+1 batches";
  case Mut::CoverageShort:
    return "batches cover one release too few";
  case Mut::CoverageLong:
    return "batches cover one release too many";
  case Mut::EmptyBatch:
    return "an empty batch";
  case Mut::Underfunded:
    return "the last release one unit underfunded";
  case Mut::DupNullifier:
    return "a repeated nullifier";
  case Mut::CrossChainBatch:
    return "a batch spanning two chains";
  }
  return "?";
}

const Mut kAllMuts[] = {Mut::OverCeiling,
                        Mut::OrdAfterBridge,
                        Mut::LockBeforeRegister,
                        Mut::CoinbaseShort,
                        Mut::CoinbaseLong,
                        Mut::ExtraBatch,
                        Mut::CoverageShort,
                        Mut::CoverageLong,
                        Mut::EmptyBatch,
                        Mut::Underfunded,
                        Mut::DupNullifier,
                        Mut::CrossChainBatch};

void PutU32(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xFF));
}

// The batch-witness section as the wire carries it, written without the serializer's shape asserts.
std::vector<uint8_t> EncodeWitnesses(const std::vector<ReleaseWitness>& ws) {
  std::vector<uint8_t> o;
  PutU32(o, static_cast<uint32_t>(ws.size()));
  for (const auto& w : ws) {
    PutU32(o, w.b_cnt);
    PutU32(o, static_cast<uint32_t>(w.proof.size()));
    o.insert(o.end(), w.proof.begin(), w.proof.end());
    PutU32(o, static_cast<uint32_t>(w.vk.size()));
    o.insert(o.end(), w.vk.begin(), w.vk.end());
    for (const auto& p : w.params)
      o.insert(o.end(), p.begin(), p.end());
  }
  return o;
}

// Offset of the witness count in SerializeBlockBody(bb), for a body with releases.
size_t WitnessSectionOffset(const BlockBody& bb) {
  BlockBody prefix = bb;
  prefix.releases.clear();
  prefix.witnesses.clear();
  return specie::tx::SerializeBlockBody(prefix).size() + 4 + bb.releases.size() * kRelRecord;
}

std::vector<std::vector<uint8_t>> TxBytes(const std::vector<SpecieTransaction>& txs) {
  std::vector<std::vector<uint8_t>> v;
  for (const auto& t : txs)
    v.push_back(specie::tx::Serialize(t));
  return v;
}

// payloadRoot computed with an independent release-to-batch assignment: release i is covered by the
// batch whose running b_cnt total first exceeds i.
std::array<uint8_t, 32> IndependentPayloadRoot(const BlockBody& bb) {
  std::vector<std::vector<uint8_t>> leaves;
  if (!bb.coinbase.empty()) {
    const auto cb = specie::tx::SerializeBlockBody(BlockBody{bb.coinbase, {}});
    leaves.emplace_back(cb.begin(), cb.end() - specie::tx::BODY_MATURED_COUNT_BYTES - specie::tx::BODY_TXCOUNT_BYTES);
  }
  leaves.push_back(specie::ledger::MaturedLeaf(bb));
  for (const auto& t : bb.txs)
    leaves.push_back(specie::tx::Serialize(t));
  for (size_t i = 0; i < bb.releases.size(); ++i) {
    size_t j = 0, upto = bb.witnesses.empty() ? 0 : bb.witnesses[0].b_cnt;
    while (i >= upto) {
      ++j;
      BOOST_REQUIRE(j < bb.witnesses.size());
      upto += bb.witnesses[j].b_cnt;
    }
    leaves.push_back(specie::ledger::ReleaseLeaf(bb.releases[i], bb.witnesses[j]));
  }
  return specie_payload::payload_root(leaves);
}

struct World {
  DirectCommitHarness h;
  specie::consensus::fold::MockReleaseVerifier verifier;
  SpecieTransaction::RegParams reg_a = ValidRegParams(0x90), reg_b = ValidRegParams(0x91);
  Word cid_a = specie::tx::RegParamsChainId(reg_a), cid_b = specie::tx::RegParamsChainId(reg_b);
  std::vector<specie::tx::TxInput> coins;
  uint64_t b_start = 50'000'000;

  World(const std::string& tag, const Shape& s) : h(tag.c_str()) {
    verifier.code = 0;
    h.commit.SetReleaseVerifier(&verifier);
    for (const auto* p : {&reg_a, &reg_b}) {
      const Word cid = specie::tx::RegParamsChainId(*p);
      BOOST_REQUIRE(h.bridge.RegisterChain(cid, p->anchor_genesis));
      h.bridge.SeedRegWordsForTest(cid, p->release_vk_commit, p->burn_contract);
    }
    uint64_t gross = 0;
    for (uint32_t i = 0; i < s.n_rel; ++i)
      gross += kGross + i;
    if (gross)
      BOOST_REQUIRE(h.bridge.CreditReserve(cid_a, gross));
    BOOST_REQUIRE(h.bridge.CreditReserve(cid_b, b_start));
    const uint32_t n_coins = s.n_ord + s.n_reg + s.n_lock + 1;
    for (uint32_t i = 0; i < n_coins; ++i)
      coins.push_back(h.SeedLiveCoin(1'000'000, static_cast<uint8_t>(0x10 + i)));
  }

  SpecieTransaction::RegParams NewChain(uint32_t j) const { return ValidRegParams(static_cast<uint8_t>(0xA0 + j)); }

  // Builds the shape's body, unplaced and without a coinbase. extra_lock adds one more lock into B.
  BlockBody Build(const Shape& s, bool extra_lock = false) const {
    BlockBody bb;
    uint32_t c = 0;
    for (uint32_t i = 0; i < s.n_ord; ++i)
      bb.txs.push_back(h.MakeSignedOrdinary(coins[c++], static_cast<uint8_t>(0x30 + i)));
    for (uint32_t j = 0; j < s.n_reg; ++j)
      bb.txs.push_back(h.MakeSignedRegister(coins[c++], NewChain(j), static_cast<uint8_t>(0x60 + j)));
    for (uint32_t i = 0; i < s.n_lock + (extra_lock ? 1 : 0); ++i) {
      const Word cid = (i == 0 && s.n_reg > 0) ? specie::tx::RegParamsChainId(NewChain(0)) : cid_b;
      bb.txs.push_back(h.MakeSignedLock(coins[c++], cid, kLock, static_cast<uint8_t>(0x90 + i)));
    }
    for (uint32_t i = 0; i < s.n_rel; ++i) {
      BlockRelease r{};
      r.chain_id = cid_a;
      r.gross = kGross + i;
      r.dest = W(static_cast<uint8_t>(0x10 + i));
      r.nf = W(static_cast<uint8_t>(0x50 + i));
      bb.releases.push_back(r);
    }
    for (uint32_t b : s.batches)
      bb.witnesses.push_back(MakeWitness(b, reg_a));
    return bb;
  }

  void Finish(BlockBody& bb, int64_t cb_delta = 0) {
    bb.coinbase.clear();
    const uint64_t cb = specie::node::CoinbaseReward(bb.txs, bb.releases, h.height);
    specie::node::AppendCoinbaseOutputs(bb.coinbase,
                                        static_cast<uint64_t>(static_cast<int64_t>(cb) + cb_delta),
                                        h.owner);
    BOOST_REQUIRE(specie::chainstate::AssignPlacement(bb, h.eng, 0, h.height));
  }
};

bool Applies(Mut m, const Shape& s) {
  switch (m) {
  case Mut::OverCeiling:
    return s.ops() == K;
  case Mut::OrdAfterBridge:
    return s.n_ord > 0 && s.n_reg + s.n_lock > 0;  // releases are not txs, so they cannot follow one
  case Mut::LockBeforeRegister:
    return s.n_reg > 0 && s.n_lock > 0;
  case Mut::CoinbaseShort:
  case Mut::CoinbaseLong:
    return true;
  case Mut::ExtraBatch:
    return s.batches.size() == M;
  case Mut::CoverageShort:
    return s.n_rel > 0 && s.batches.back() >= 2;
  case Mut::CoverageLong:
    return s.n_rel > 0 && s.batches.back() < K;
  case Mut::EmptyBatch:
    return s.n_rel > 0 && s.batches.size() < M;
  case Mut::Underfunded:
    return s.n_rel > 0;
  case Mut::DupNullifier:
    return s.n_rel >= 2;
  case Mut::CrossChainBatch:
    return s.n_rel >= 2 && s.batches.back() >= 2;
  }
  return false;
}

}

BOOST_AUTO_TEST_SUITE(block_shape_matrix)

BOOST_AUTO_TEST_CASE(every_shape_connects_and_every_one_rule_mutant_is_refused, *boost::unit_test::label("slow")) {
  BOOST_REQUIRE_GE(K, 4u);
  BOOST_REQUIRE_GE(M, 2u);
  size_t n_bases = 0, n_mutants = 0;

  for (const Shape& s : BaseShapes()) {
    BOOST_TEST_CONTEXT("shape: " << s.name) {
      BOOST_REQUIRE_LE(s.ops(), K);
      {
        uint32_t cov = 0;
        for (uint32_t b : s.batches)
          cov += b;
        BOOST_REQUIRE_EQUAL(cov, s.n_rel);
      }
      World w("matrix-" + std::to_string(n_bases), s);
      const Word coin_root0 = w.h.eng.Root();
      const Word bridge_root0 = w.h.bridge.BridgeStateRoot();

      BlockBody base = w.Build(s);
      w.Finish(base);

      for (Mut m : kAllMuts) {
        if (!Applies(m, s))
          continue;
        BOOST_TEST_CONTEXT("mutant: " << Name(m)) {
          ++n_mutants;
          BlockBody mut = base;
          std::vector<uint8_t> raw;
          switch (m) {
          case Mut::OverCeiling: {
            mut = w.Build(s, /*extra_lock=*/true);
            w.Finish(mut);
            BOOST_CHECK(!specie::consensus::BridgeOpsWithinCeiling(mut));
            BOOST_CHECK(specie::chainstate::PrescreenBody(mut, w.h.height) == specie::chainstate::Prescreen::BridgeOps);
            auto trimmed = mut.txs;
            specie::node::EnforceBridgeOpCeiling(trimmed, mut.releases.size());
            BOOST_CHECK_MESSAGE(TxBytes(trimmed) == TxBytes(base.txs),
                                "the template ceiling trims the K+1 body back to exactly its base");
            break;
          }
          case Mut::OrdAfterBridge: {
            // The last ordinary tx moves behind the bridge txs: one move, which the template's stable
            // partition undoes exactly.
            auto ord = mut.txs[s.n_ord - 1];
            mut.txs.erase(mut.txs.begin() + static_cast<std::ptrdiff_t>(s.n_ord - 1));
            mut.txs.push_back(ord);
            BOOST_CHECK(!specie::consensus::NoTxAfterBridgeOp(mut));
            auto reordered = mut.txs;
            specie::node::MoveBridgeTxLast(reordered);
            BOOST_CHECK_MESSAGE(TxBytes(reordered) == TxBytes(base.txs), "the template ordering restores the base");
            break;
          }
          case Mut::LockBeforeRegister: {
            const size_t reg_at = s.n_ord, lock_at = s.n_ord + s.n_reg;
            BOOST_REQUIRE(mut.txs[reg_at].version == specie::consensus::TX_VERSION_BRIDGE_REGISTER);
            BOOST_REQUIRE(mut.txs[lock_at].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
            // The first lock pays into the chain the first registration creates; it moves to just before
            // that registration, so its chain is not yet registered when it applies.
            auto lock = mut.txs[lock_at];
            mut.txs.erase(mut.txs.begin() + static_cast<std::ptrdiff_t>(lock_at));
            mut.txs.insert(mut.txs.begin() + static_cast<std::ptrdiff_t>(reg_at), lock);
            auto reordered = mut.txs;
            specie::node::MoveBridgeTxLast(reordered);
            BOOST_CHECK_MESSAGE(TxBytes(reordered) == TxBytes(base.txs), "the template ordering restores the base");
            break;
          }
          case Mut::CoinbaseShort:
            w.Finish(mut, -1);
            break;
          case Mut::CoinbaseLong:
            w.Finish(mut, +1);
            break;
          case Mut::ExtraBatch:
          case Mut::CoverageShort:
          case Mut::CoverageLong:
          case Mut::EmptyBatch: {
            auto ws = base.witnesses;
            if (m == Mut::ExtraBatch) {
              size_t j = 0;
              while (ws[j].b_cnt < 2)
                ++j;
              const uint32_t half = ws[j].b_cnt / 2;
              ws[j].b_cnt -= half;
              ws.insert(ws.begin() + static_cast<std::ptrdiff_t>(j) + 1, MakeWitness(half, w.reg_a));
            } else if (m == Mut::CoverageShort) {
              --ws.back().b_cnt;
            } else if (m == Mut::CoverageLong) {
              ++ws.back().b_cnt;
            } else {
              ws.push_back(MakeWitness(0, w.reg_a));
            }
            raw = specie::tx::SerializeBlockBody(base);
            const size_t off = WitnessSectionOffset(base);
            BOOST_REQUIRE_MESSAGE(std::vector<uint8_t>(raw.begin() + static_cast<std::ptrdiff_t>(off), raw.end()) ==
                                      EncodeWitnesses(base.witnesses),
                                  "control: the hand encoder reproduces the base's witness section");
            raw.resize(off);
            const auto sec = EncodeWitnesses(ws);
            raw.insert(raw.end(), sec.begin(), sec.end());
            BlockBody parsed;
            BOOST_CHECK_MESSAGE(!specie::tx::DeserializeBlockBody(raw, parsed), "the parser refuses the batch section");
            break;
          }
          case Mut::Underfunded:
            ++mut.releases.back().gross;
            w.Finish(mut);
            break;
          case Mut::DupNullifier:
            mut.releases.back().nf = mut.releases.front().nf;
            w.Finish(mut);
            break;
          case Mut::CrossChainBatch:
            mut.releases.back().chain_id = w.cid_b;
            w.Finish(mut);
            break;
          }

          const auto mut_bytes = raw.empty() ? specie::tx::SerializeBlockBody(mut) : raw;
          BOOST_REQUIRE_MESSAGE(mut_bytes != specie::tx::SerializeBlockBody(base), "the mutant differs from its base");
          uint256 hash{};
          const CommitResult rc =
              w.h.ConnectBody(mut, hash, std::nullopt, /*skip_placement=*/true, raw.empty() ? nullptr : &raw);
          BOOST_CHECK_MESSAGE(rc != CommitResult::OK, "refused; got " << static_cast<int>(rc));
          BOOST_CHECK_MESSAGE(w.h.eng.Root() == coin_root0, "the coin state is untouched");
          BOOST_CHECK_MESSAGE(w.h.bridge.BridgeStateRoot() == bridge_root0, "the bridge state is untouched");
        }
      }

      // The base: every layer agrees it is valid, and it connects.
      ++n_bases;
      BOOST_CHECK(specie::consensus::BridgeOpsWithinCeiling(base));
      BOOST_CHECK(specie::consensus::NoTxAfterBridgeOp(base));
      BOOST_CHECK(specie::chainstate::PrescreenBody(base, w.h.height) == specie::chainstate::Prescreen::Ok);
      {
        auto t = base.txs;
        specie::node::EnforceBridgeOpCeiling(t, base.releases.size());
        specie::node::MoveBridgeTxLast(t);
        BOOST_CHECK_MESSAGE(TxBytes(t) == TxBytes(base.txs), "the template policy leaves a valid base unchanged");
      }
      {
        BlockBody rt;
        BOOST_REQUIRE(specie::tx::DeserializeBlockBody(specie::tx::SerializeBlockBody(base), rt));
        BOOST_CHECK(specie::tx::SerializeBlockBody(rt) == specie::tx::SerializeBlockBody(base));
      }
      BOOST_CHECK_MESSAGE(specie::ledger::ComputePayloadRoot(base) == IndependentPayloadRoot(base),
                          "each release leaf commits the witness of the batch that covers it");

      w.verifier.calls.clear();
      const uint64_t b_before = w.h.bridge.Balance(w.cid_b);
      uint256 hash{};
      const CommitResult rc = w.h.ConnectBody(base, hash, std::nullopt, /*skip_placement=*/true);
      BOOST_REQUIRE_MESSAGE(rc == CommitResult::OK, "the base connects; got " << static_cast<int>(rc));

      BOOST_REQUIRE_EQUAL(w.verifier.calls.size(), s.batches.size());
      size_t cursor = 0;
      for (size_t j = 0; j < s.batches.size(); ++j) {
        const std::span<const BlockRelease> slice(base.releases.data() + cursor, s.batches[j]);
        BOOST_CHECK_EQUAL(w.verifier.calls[j].b_cnt, s.batches[j]);
        BOOST_CHECK_MESSAGE(w.verifier.calls[j].releases_bytes == specie::tx::EncodePlacedAbiReleases(slice),
                            "batch " << j << " is verified over its own releases");
        cursor += s.batches[j];
      }

      BOOST_CHECK_MESSAGE(s.n_rel == 0 || w.h.bridge.Balance(w.cid_a) == 0, "chain A paid out exactly its reserve");
      const uint32_t locks_into_b = s.n_lock - ((s.n_reg > 0 && s.n_lock > 0) ? 1 : 0);
      BOOST_CHECK_EQUAL(w.h.bridge.Balance(w.cid_b), b_before + locks_into_b * kLock);
      for (uint32_t j = 0; j < s.n_reg; ++j) {
        const Word cid = specie::tx::RegParamsChainId(w.NewChain(j));
        BOOST_CHECK(w.h.bridge.IsRegistered(cid));
        BOOST_CHECK_EQUAL(w.h.bridge.Balance(cid), (j == 0 && s.n_lock > 0) ? kLock : 0u);
      }
      std::vector<Word> coins;
      for (const auto& r : base.releases) {
        BOOST_CHECK(w.h.bridge.IsNullifierSpent(w.cid_a, r.nf));
        specie::consensus::ReleaseEffect eff{};
        BOOST_REQUIRE(specie::consensus::CheckRelease(r, w.h.height, eff) == specie::consensus::ReleaseGateError::Ok);
        BOOST_CHECK(w.h.eng.Contains(eff.coin.data()));
        coins.push_back(eff.coin);
      }

      const CommitResult drc = w.h.commit.Disconnect(w.h.height,
                                                     std::span<const uint8_t>(hash.begin(), 32),
                                                     std::span<const uint8_t>(w.h.prev_hash.begin(), 32),
                                                     std::span<const uint8_t>(coin_root0.data(), 48));
      BOOST_REQUIRE_MESSAGE(drc == CommitResult::OK, "the base disconnects; got " << static_cast<int>(drc));
      BOOST_CHECK_MESSAGE(w.h.eng.Root() == coin_root0, "the disconnect restores the coin state");
      for (const auto& c : coins)
        BOOST_CHECK(!w.h.eng.Contains(c.data()));
    }
  }
  BOOST_TEST_MESSAGE("block_shape_matrix: " << n_bases << " bases, " << n_mutants << " one-rule mutants");
  BOOST_CHECK_GE(n_mutants, 3 * n_bases);
}

BOOST_AUTO_TEST_SUITE_END()
