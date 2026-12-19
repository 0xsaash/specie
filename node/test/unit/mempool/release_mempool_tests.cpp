// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the release mempool, admission, and ordinary-tx ranking.
// The pool holds 64 batches: a 65th at or below the tail fee is rejected, and a
// strictly higher-fee 65th evicts the lowest. Sharing a nullifier is admitted
// only if the new fee strictly exceeds every conflicting entry, atomically.
// RevalidateAgainstTip keeps a funded batch after an unrelated block, recomputes
// fees at a later halving era, and drops a spent-nullifier or unfunded batch.
// Admission splits AmountRange (gross above 2^32-1) from AmountLimitExceeded
// (gross above the release cap but still a u32), maps verifier codes, and
// ignores a reject whose tip moved during verify. A full four-slot RPC queue
// does not block P2P. Ordinary templates rank by sec_fee per tx_load. Further cases cover the
// duplicate and fee-floor results, byte accounting, (chain_id, nf) conflict keying, the equal-fee
// tail tie-break, the revalidation gates, the reject-cache LRU, and each dry-run screening verdict.

#include <chainstate/bridge_state.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/release_verifier.hpp>
#include <kernel/cs_main.h>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <mempool/release_admission.hpp>
#include <mempool/release_mempool.hpp>
#include <sync.h>
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>

using specie::chainstate::BridgeState;
using specie::consensus::fold::ReleaseVerifier;
using specie::mempool::AcceptResult;
using specie::mempool::Mempool;
using specie::mempool::ReleaseAdmission;
using specie::mempool::ReleaseAdmissionEnv;
using specie::mempool::ReleaseAdmissionResult;
using specie::mempool::ReleaseMempool;
using specie::mempool::ReleaseMempoolEntry;
using specie::mempool::ReleasePoolInsertResult;
using specie::tx::BlockBody;
using specie::tx::ReleaseBatch;
using specie::tx::ReleaseWitness;
using specie::tx::SpecieTransaction;
using specie::tx::TxInput;
using specie::tx::TxOutput;
using specie::tx::UnplacedBurnRecord;
using specie::tx::Word;

namespace {

Word W(uint8_t seed, uint8_t salt = 0) {
  Word w{};
  for (int i = 0; i < 12; ++i) {
    w[i * 4] = static_cast<uint8_t>((seed + i) & 0x7Fu);
    w[i * 4 + 1] = static_cast<uint8_t>(salt & 0x7Fu);
  }
  return w;
}

SpecieTransaction::RegParams MakeRegParams(uint8_t seed) {
  SpecieTransaction::RegParams p{};
  p.burn_contract = W(static_cast<uint8_t>(0x10 + seed));
  p.anchor_genesis = W(static_cast<uint8_t>(0x20 + seed));
  p.recovery_rule = W(static_cast<uint8_t>(0x30 + seed));
  p.release_vk_commit = W(static_cast<uint8_t>(0x40 + seed));
  p.envelope_version = 1;
  p.staleness_window = 12;
  return p;
}

std::array<Word, specie::tx::pw::COUNT> ParamsWords(const SpecieTransaction::RegParams& p) {
  std::array<Word, specie::tx::pw::COUNT> pw{};
  pw[specie::tx::pw::BURN_CONTRACT] = p.burn_contract;
  pw[specie::tx::pw::ANCHOR_GENESIS] = p.anchor_genesis;
  pw[specie::tx::pw::RECOVERY_RULE] = p.recovery_rule;
  pw[specie::tx::pw::RELEASE_VK_COMMIT] = p.release_vk_commit;
  Word cfg{};
  cfg[0] = static_cast<uint8_t>(p.envelope_version & 0xFFu);
  cfg[1] = static_cast<uint8_t>((p.envelope_version >> 8) & 0xFFu);
  cfg[2] = static_cast<uint8_t>((p.envelope_version >> 16) & 0xFFu);
  cfg[3] = static_cast<uint8_t>((p.envelope_version >> 24) & 0xFFu);
  cfg[4] = static_cast<uint8_t>(p.staleness_window & 0xFFu);
  cfg[5] = static_cast<uint8_t>((p.staleness_window >> 8) & 0xFFu);
  pw[specie::tx::pw::CFG] = cfg;
  return pw;
}

Word RegisterAndFund(BridgeState& bridge, const SpecieTransaction::RegParams& p, uint64_t reserve, uint64_t height) {
  const Word cid = specie::tx::RegParamsChainId(p);
  SpecieTransaction reg_tx;
  reg_tx.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  reg_tx.reg_params = p;
  reg_tx.fee_max = 1'000'000;
  reg_tx.expiry_height = height + 100;
  TxInput in{};
  in.amount = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS) + 200'000;
  in.owner = W(1);
  in.salt = W(2);
  reg_tx.inputs.push_back(in);
  TxOutput out{};
  out.amount = 100'000;
  out.owner = W(1);
  out.salt = W(3);
  reg_tx.outputs.push_back(out);

  BlockBody reg_bb;
  reg_bb.txs.push_back(reg_tx);
  BOOST_REQUIRE(bridge.ApplyBlock(reg_bb, BridgeState::BurnedFeeAt(0, height), height) == BridgeState::ApplyError::Ok);

  if (reserve > 0) {
    SpecieTransaction lock_tx;
    lock_tx.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lock_tx.chain_id = cid;
    lock_tx.a_lock = reserve;
    lock_tx.mint_selector = 6;
    lock_tx.dest = W(6);
    lock_tx.nonce = W(7);
    lock_tx.fee_max = 1'000'000;
    lock_tx.expiry_height = height + 100;
    TxInput lin{};
    lin.amount = reserve + 100'000;
    lin.owner = W(1);
    lin.salt = W(8);
    lock_tx.inputs.push_back(lin);
    TxOutput lout{};
    lout.amount = 100'000;
    lout.owner = W(1);
    lout.salt = W(9);
    lock_tx.outputs.push_back(lout);

    BlockBody lock_bb;
    lock_bb.txs.push_back(lock_tx);
    BOOST_REQUIRE(bridge.ApplyBlock(lock_bb, BridgeState::BurnedFeeAt(0, height + 1), height + 1) ==
                  BridgeState::ApplyError::Ok);
  }
  return cid;
}

ReleaseBatch MakeBatch(const SpecieTransaction::RegParams& p,
                       const std::vector<std::pair<uint64_t, Word>>& gross_and_nfs,
                       uint8_t proof_tag = 0xAA) {
  const Word cid = specie::tx::RegParamsChainId(p);
  ReleaseBatch b;
  for (size_t i = 0; i < gross_and_nfs.size(); ++i) {
    b.records.push_back(UnplacedBurnRecord{
        cid,
        gross_and_nfs[i].first,
        W(static_cast<uint8_t>(0x50 + i)),
        gross_and_nfs[i].second,
    });
  }
  b.witness.b_cnt = static_cast<uint32_t>(b.records.size());
  b.witness.proof = std::vector<uint8_t>(128, proof_tag);
  b.witness.vk = std::vector<uint8_t>(64, 0xCC);
  b.witness.params = ParamsWords(p);
  return b;
}

ReleaseMempoolEntry MakeEntry(const SpecieTransaction::RegParams& p,
                              const ReleaseBatch& b,
                              uint64_t next_height,
                              const uint256& tip_hash,
                              int64_t ts = 1000) {
  const auto raw = specie::tx::SerializeUnplaced(b);
  ReleaseMempoolEntry e;
  e.batch_id = specie::tx::ComputeBatchId(raw);
  e.raw_bytes = raw;
  e.batch = b;
  e.chain_id = specie::tx::RegParamsChainId(p);
  for (const auto& r : b.records) {
    e.total_gross += r.gross;
    e.total_fee += specie_release_fee(next_height, r.gross);
  }
  e.reg_words = BridgeState::RegWords{p.release_vk_commit, p.burn_contract};
  e.anchor = p.anchor_genesis;
  e.admission_tip_hash = tip_hash;
  e.admission_time = ts;
  return e;
}

struct ScriptedVerifier final : ReleaseVerifier {
  std::function<int32_t(uint64_t, const Word&)> on_verify;
  std::atomic<int> calls{0};

  int32_t VerifyBatch(uint32_t,
                      uint64_t height,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t> reg_anchor) override {
    calls.fetch_add(1);
    Word anc{};
    if (reg_anchor.size() == 48)
      std::memcpy(anc.data(), reg_anchor.data(), 48);
    return on_verify ? on_verify(height, anc) : 0;
  }
};

}

BOOST_AUTO_TEST_SUITE(release_mempool_tests)

BOOST_AUTO_TEST_CASE(pool_capacity_64_and_tail_eviction) {
  const auto p = MakeRegParams(1);
  const uint256 tip{};
  const uint64_t next_h = 20;
  ReleaseMempool pool;

  std::vector<specie::tx::BatchId> ids;
  for (uint32_t i = 0; i < specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES; ++i) {
    const uint64_t gross = 50'000 + static_cast<uint64_t>(i) * 10'000;
    const auto b = MakeBatch(p,
                             {{gross, W(static_cast<uint8_t>(i & 0x7Fu), static_cast<uint8_t>(i + 1))}},
                             static_cast<uint8_t>(i + 1));
    auto e = MakeEntry(p, b, next_h, tip);
    ids.push_back(e.batch_id);
    BOOST_REQUIRE(pool.InsertAtomic(std::move(e), 0) == ReleasePoolInsertResult::Admitted);
  }
  BOOST_CHECK_EQUAL(pool.Size(), 64u);

  {
    const auto low_b = MakeBatch(p, {{50'000, W(0x70, 0x70)}}, 0xEE);
    auto low_e = MakeEntry(p, low_b, next_h, tip);
    BOOST_CHECK(pool.InsertAtomic(std::move(low_e), 0) == ReleasePoolInsertResult::PoolFull);
    BOOST_CHECK_EQUAL(pool.Size(), 64u);
    BOOST_CHECK(pool.Contains(ids[0]));
  }

  {
    const auto hi_b = MakeBatch(p, {{200'000, W(0x71, 0x71)}}, 0xEF);
    auto hi_e = MakeEntry(p, hi_b, next_h, tip);
    const auto hi_id = hi_e.batch_id;
    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK(pool.InsertAtomic(std::move(hi_e), 0, &evicted) == ReleasePoolInsertResult::Admitted);
    BOOST_CHECK_EQUAL(pool.Size(), 64u);
    BOOST_REQUIRE_EQUAL(evicted.size(), 1u);
    BOOST_CHECK(evicted[0] == ids[0]);
    BOOST_CHECK(!pool.Contains(ids[0]));
    BOOST_CHECK(pool.Contains(hi_id));
  }
}

BOOST_AUTO_TEST_CASE(conflict_replacement_atomic_multi_conflict) {
  const auto p = MakeRegParams(2);
  const uint256 tip{};
  const uint64_t next_h = 20;
  ReleaseMempool pool;

  const Word nf1 = W(1, 1);
  const Word nf2 = W(2, 2);
  const Word nf3 = W(3, 3);

  auto e1 = MakeEntry(p, MakeBatch(p, {{100'000, nf1}}, 1), next_h, tip);
  auto e2 = MakeEntry(p, MakeBatch(p, {{100'000, nf2}}, 2), next_h, tip);
  const auto id1 = e1.batch_id;
  const auto id2 = e2.batch_id;
  BOOST_REQUIRE(pool.InsertAtomic(std::move(e1), 0) == ReleasePoolInsertResult::Admitted);
  BOOST_REQUIRE(pool.InsertAtomic(std::move(e2), 0) == ReleasePoolInsertResult::Admitted);

  {
    auto eq = MakeEntry(p, MakeBatch(p, {{100'000, nf1}, {100'000, nf2}}, 3), next_h, tip);
    BOOST_CHECK_EQUAL(eq.total_fee, 160u);
    BOOST_CHECK(pool.InsertAtomic(std::move(eq), 0) == ReleasePoolInsertResult::ConflictLowerFee);
    BOOST_CHECK_EQUAL(pool.Size(), 2u);
    BOOST_CHECK(pool.Contains(id1) && pool.Contains(id2));
  }

  {
    auto win = MakeEntry(p, MakeBatch(p, {{100'000, nf1}, {100'000, nf2}, {100'000, nf3}}, 4), next_h, tip);
    const auto win_id = win.batch_id;
    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK(pool.InsertAtomic(std::move(win), 0, &evicted) == ReleasePoolInsertResult::Admitted);
    BOOST_CHECK_EQUAL(pool.Size(), 1u);
    BOOST_CHECK_EQUAL(evicted.size(), 2u);
    BOOST_CHECK(!pool.Contains(id1) && !pool.Contains(id2));
    BOOST_CHECK(pool.Contains(win_id));
  }
}

BOOST_AUTO_TEST_CASE(revalidation_both_directions_and_halving_recompute) {
  const auto p = MakeRegParams(3);
  BridgeState bridge;
  const Word cid = RegisterAndFund(bridge, p, 500'000, 1);
  const uint256 tip{};
  ReleaseMempool pool;

  const Word nf1 = W(11, 1);
  const Word nf2 = W(12, 2);
  auto e1 = MakeEntry(p, MakeBatch(p, {{200'000, nf1}}, 1), 10, tip);
  auto e2 = MakeEntry(p, MakeBatch(p, {{200'000, nf2}}, 2), 10, tip);
  const auto id1 = e1.batch_id;
  const auto id2 = e2.batch_id;
  BOOST_REQUIRE(pool.InsertAtomic(std::move(e1), 0) == ReleasePoolInsertResult::Admitted);
  BOOST_REQUIRE(pool.InsertAtomic(std::move(e2), 0) == ReleasePoolInsertResult::Admitted);

  {
    std::vector<specie::tx::BatchId> evicted;
    const size_t n = pool.RevalidateAgainstTip(10, bridge, &evicted);
    BOOST_CHECK_EQUAL(n, 0u);
    BOOST_CHECK(pool.Contains(id1) && pool.Contains(id2));
  }

  {
    const uint64_t era7_tip = 7ULL * static_cast<uint64_t>(specie::consensus::HALVING_INTERVAL_BLOCKS);
    BOOST_CHECK_EQUAL(pool.RevalidateAgainstTip(era7_tip, bridge), 0u);
    const auto updated = pool.GetEntry(id1);
    BOOST_REQUIRE(updated.has_value());
    BOOST_CHECK_EQUAL(updated->total_fee, specie_release_fee(era7_tip + 1, 200'000));
    BOOST_CHECK_GT(updated->total_fee, 160u);
  }

  {
    BlockBody rel_bb;
    rel_bb.releases.push_back(specie::tx::BlockRelease{cid, 200'000, W(0x50), nf1, 0});
    ReleaseWitness w;
    w.b_cnt = 1;
    w.proof = std::vector<uint8_t>(64, 0x11);
    w.vk = std::vector<uint8_t>(64, 0x22);
    w.params = ParamsWords(p);
    rel_bb.witnesses.push_back(w);
    BOOST_REQUIRE(bridge.ApplyBlock(rel_bb, BridgeState::BurnedFeeAt(0, 12), 12) == BridgeState::ApplyError::Ok);

    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK_EQUAL(pool.RevalidateAgainstTip(12, bridge, &evicted), 1u);
    BOOST_CHECK(!pool.Contains(id1));
    BOOST_CHECK(pool.Contains(id2));
  }

  {
    BridgeState unfunded;
    RegisterAndFund(unfunded, p, 0, 1);
    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK_EQUAL(pool.RevalidateAgainstTip(12, unfunded, &evicted), 1u);
    BOOST_CHECK(!pool.Contains(id2));
    BOOST_CHECK_EQUAL(pool.Size(), 0u);
  }
}

// A batch holds up to K records, and the pool must treat it as one unit everywhere: its nullifiers
// enter and leave the conflict index together, a replacement must outbid the sum of every batch it
// overlaps, and revalidation counts every record's fee and gross and evicts on any one spent nullifier.
BOOST_AUTO_TEST_CASE(k_record_batches_are_indexed_replaced_and_revalidated_as_wholes) {
  constexpr uint32_t K = specie::consensus::MAX_BRIDGE_PROOFS;
  const auto p = MakeRegParams(4);
  const uint256 tip{};
  const uint64_t next_h = 20;
  ReleaseMempool pool;

  const auto records = [](uint32_t n, uint64_t gross, uint8_t salt, uint32_t from = 0) {
    std::vector<std::pair<uint64_t, Word>> v;
    for (uint32_t i = from; i < from + n; ++i)
      v.push_back({gross, W(static_cast<uint8_t>(i), salt)});
    return v;
  };
  const auto a_recs = records(K, 100'000, 0x21);
  const auto b_recs = records(K / 2, 100'000, 0x22);
  const auto c_recs = records(K / 4, 100'000, 0x23);
  auto ea = MakeEntry(p, MakeBatch(p, a_recs, 1), next_h, tip);
  auto eb = MakeEntry(p, MakeBatch(p, b_recs, 2), next_h, tip);
  auto ec = MakeEntry(p, MakeBatch(p, c_recs, 3), next_h, tip);
  const auto ida = ea.batch_id, idb = eb.batch_id, idc = ec.batch_id;
  const uint64_t fee_ab = ea.total_fee + eb.total_fee;
  BOOST_REQUIRE(pool.InsertAtomic(std::move(ea), 0) == ReleasePoolInsertResult::Admitted);
  BOOST_REQUIRE(pool.InsertAtomic(std::move(eb), 0) == ReleasePoolInsertResult::Admitted);
  BOOST_REQUIRE(pool.InsertAtomic(std::move(ec), 0) == ReleasePoolInsertResult::Admitted);

  // The candidate overlaps A's last nullifier and one in the middle of B, plus K-2 new ones.
  const auto candidate = [&](uint64_t gross, uint8_t tag) {
    auto v = records(K - 2, gross, 0x24);
    v.push_back({gross, a_recs.back().second});
    v.push_back({gross, b_recs[K / 4].second});
    return MakeEntry(p, MakeBatch(p, v, tag), next_h, tip);
  };
  {
    // Outbids each overlapped batch alone, but not the two together.
    auto low = candidate(130'000, 4);
    BOOST_REQUIRE_LE(low.total_fee, fee_ab);
    BOOST_REQUIRE_GT(low.total_fee, std::max(pool.GetEntry(ida)->total_fee, pool.GetEntry(idb)->total_fee));
    BOOST_CHECK(pool.CheckHeadroom(low.batch, low.total_fee, 0) == ReleasePoolInsertResult::ConflictLowerFee);
    BOOST_CHECK(pool.InsertAtomic(std::move(low), 0) == ReleasePoolInsertResult::ConflictLowerFee);
    BOOST_CHECK_EQUAL(pool.Size(), 3u);
  }
  auto win = candidate(200'000, 5);
  const auto idw = win.batch_id;
  const ReleaseBatch win_batch = win.batch;
  BOOST_REQUIRE_GT(win.total_fee, fee_ab);
  {
    std::vector<specie::tx::BatchId> evicted;
    BOOST_REQUIRE(pool.InsertAtomic(std::move(win), 0, &evicted) == ReleasePoolInsertResult::Admitted);
    BOOST_CHECK_EQUAL(evicted.size(), 2u);
    BOOST_CHECK(!pool.Contains(ida) && !pool.Contains(idb));
    BOOST_CHECK(pool.Contains(idc) && pool.Contains(idw));
  }

  // Every other nullifier of the evicted batches is free again; every nullifier of the winner,
  // including the two it took over, now conflicts with it.
  {
    std::vector<std::pair<uint64_t, Word>> freed;
    for (uint32_t i = 0; i + 1 < K; ++i)
      freed.push_back({100'000, a_recs[i].second});
    for (uint32_t i = 0; i < K / 2; ++i)
      if (i != K / 4)
        freed.push_back({100'000, b_recs[i].second});
    for (size_t at = 0; at < freed.size(); at += K) {
      const std::vector<std::pair<uint64_t, Word>> part(
          freed.begin() + static_cast<std::ptrdiff_t>(at),
          freed.begin() + static_cast<std::ptrdiff_t>(std::min(freed.size(), at + K)));
      ReleaseMempool probe = pool;
      auto e = MakeEntry(p, MakeBatch(p, part, static_cast<uint8_t>(6 + at)), next_h, tip);
      std::vector<specie::tx::BatchId> evicted;
      BOOST_CHECK(probe.InsertAtomic(std::move(e), 0, &evicted) == ReleasePoolInsertResult::Admitted);
      BOOST_CHECK_MESSAGE(evicted.empty(), "an evicted batch's other nullifiers leave the index with it");
    }
    for (const auto& rec : win_batch.records) {
      const auto b = MakeBatch(p, {{100'000, rec.nf}}, 7);
      BOOST_CHECK_MESSAGE(pool.CheckHeadroom(b, 1, 0) == ReleasePoolInsertResult::ConflictLowerFee,
                          "each of the winner's K nullifiers is indexed to it");
    }
  }

  BridgeState bridge;
  const Word cid = RegisterAndFund(bridge, p, 20'000'000, 1);

  // A later halving era: each surviving batch's fee is the sum over all of its records.
  {
    const uint64_t era7_tip = 7ULL * static_cast<uint64_t>(specie::consensus::HALVING_INTERVAL_BLOCKS);
    BOOST_CHECK_EQUAL(pool.RevalidateAgainstTip(era7_tip, bridge), 0u);
    uint64_t want = 0;
    for (const auto& rec : win_batch.records)
      want += specie_release_fee(era7_tip + 1, rec.gross);
    BOOST_CHECK_EQUAL(pool.GetEntry(idw)->total_fee, want);
  }

  // A reserve that covers each record but not the batch's total evicts the batch.
  {
    BridgeState thin;
    RegisterAndFund(thin, p, 1'000'000, 1);
    ReleaseMempool copy;
    for (const auto& e : pool.CollectOrdered())
      BOOST_REQUIRE(copy.InsertAtomic(e, 0) == ReleasePoolInsertResult::Admitted);
    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK_EQUAL(copy.RevalidateAgainstTip(12, thin, &evicted), 1u);
    BOOST_CHECK(!copy.Contains(idw));
    BOOST_CHECK(copy.Contains(idc));
  }

  // Spending only the winner's last nullifier on chain evicts the whole batch.
  {
    const auto& last = win_batch.records.back();
    BlockBody rel_bb;
    rel_bb.releases.push_back(specie::tx::BlockRelease{cid, last.gross, last.dest, last.nf, 0});
    ReleaseWitness w;
    w.b_cnt = 1;
    w.proof = std::vector<uint8_t>(64, 0x11);
    w.vk = std::vector<uint8_t>(64, 0x22);
    w.params = ParamsWords(p);
    rel_bb.witnesses.push_back(w);
    BOOST_REQUIRE(bridge.ApplyBlock(rel_bb, BridgeState::BurnedFeeAt(0, 12), 12) == BridgeState::ApplyError::Ok);
    std::vector<specie::tx::BatchId> evicted;
    BOOST_CHECK_EQUAL(pool.RevalidateAgainstTip(12, bridge, &evicted), 1u);
    BOOST_CHECK(!pool.Contains(idw));
    BOOST_CHECK(pool.Contains(idc));
  }
}

BOOST_AUTO_TEST_CASE(admission_phase_a_amount_range_vs_limit_and_cabi_polarity) {
  const auto p = MakeRegParams(4);
  BridgeState bridge;
  RegisterAndFund(bridge, p, 1'000'000, 1);
  ReleaseMempool pool;
  std::mutex mu;
  uint256 tip_hash{};
  tip_hash.begin()[0] = 0x42;
  uint64_t tip_height = 20;

  ScriptedVerifier verifier;
  std::atomic<int> total_penalty{0};
  std::atomic<int> admitted_cb{0};

  ReleaseAdmissionEnv env;
  env.with_tip_lock = [&](const ReleaseAdmissionEnv::TipLockCallback& fn) {
    std::lock_guard<std::mutex> lk(mu);
    fn(tip_hash, tip_height, bridge, pool);
    return true;
  };
  env.get_verifier = [&]() -> ReleaseVerifier* { return &verifier; };
  env.now_unix = []() -> int64_t { return 2000; };
  env.on_admitted = [&](const specie::tx::BatchId&, int64_t) { admitted_cb.fetch_add(1); };
  env.on_peer_penalty = [&](int64_t, int pen, const std::string&) { total_penalty.fetch_add(pen); };

  ReleaseAdmission adm(std::move(env), 0);
  adm.Start();

  {
    const auto b6 = MakeBatch(p, {{uint64_t{0x1'0000'0000ULL}, W(1, 1)}}, 1);
    const auto r6 = adm.DryRunVerify(specie::tx::SerializeUnplaced(b6));
    BOOST_CHECK(!r6.accepted);
    BOOST_CHECK_EQUAL(r6.abi_rc, 6);
    BOOST_CHECK_EQUAL(r6.verdict, "AmountRange");
    BOOST_CHECK(r6.permanent_reject);
  }
  {
    const auto b9 =
        MakeBatch(p, {{static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) + 1, W(2, 1)}}, 2);
    const auto r9 = adm.DryRunVerify(specie::tx::SerializeUnplaced(b9));
    BOOST_CHECK(!r9.accepted);
    BOOST_CHECK_EQUAL(r9.abi_rc, 9);
    BOOST_CHECK_EQUAL(r9.verdict, "AmountLimitExceeded");
    BOOST_CHECK(r9.permanent_reject);
  }

  {
    verifier.on_verify = [](uint64_t, const Word&) -> int32_t { return -3; };
    const auto b = MakeBatch(p, {{100'000, W(3, 1)}}, 3);
    const auto raw = specie::tx::SerializeUnplaced(b);
    const auto r = adm.SubmitFromRpc(raw);
    BOOST_CHECK(!r.accepted);
    BOOST_CHECK(r.local_fault);
    BOOST_CHECK_EQUAL(r.abi_rc, -3);
    BOOST_CHECK(!adm.IsPermanentRejected(r.batch_id));
    BOOST_CHECK(!adm.IsTipRejected(r.batch_id));
    BOOST_CHECK_EQUAL(total_penalty.load(), 0);
  }

  {
    verifier.on_verify = [](uint64_t, const Word&) -> int32_t { return 5; };
    const auto b = MakeBatch(p, {{100'000, W(4, 1)}}, 4);
    const auto raw = specie::tx::SerializeUnplaced(b);
    const auto r = adm.SubmitFromRpc(raw);
    BOOST_CHECK(!r.accepted);
    BOOST_CHECK(r.tip_reject);
    BOOST_CHECK(!r.permanent_reject);
    BOOST_CHECK_EQUAL(r.peer_penalty, 0);
    BOOST_CHECK(adm.IsTipRejected(r.batch_id));
    BOOST_CHECK(!adm.IsPermanentRejected(r.batch_id));

    adm.OnTipChanged();
    BOOST_CHECK(!adm.IsTipRejected(r.batch_id));
  }

  {
    verifier.on_verify = [](uint64_t, const Word&) -> int32_t { return 4; };
    const auto b = MakeBatch(p, {{100'000, W(5, 1)}}, 5);
    const auto raw = specie::tx::SerializeUnplaced(b);
    std::mutex pm;
    std::condition_variable pcv;
    bool finished = false;
    const auto r = adm.SubmitFromRpc(raw);
    BOOST_CHECK(!r.accepted);
    BOOST_CHECK(r.permanent_reject);
    BOOST_CHECK_EQUAL(r.peer_penalty, 50);
    BOOST_CHECK(adm.IsPermanentRejected(r.batch_id));
    adm.OnTipChanged();
    BOOST_CHECK(adm.IsPermanentRejected(r.batch_id));
    (void)pm;
    (void)pcv;
    (void)finished;
  }

  {
    verifier.on_verify = [](uint64_t, const Word&) -> int32_t { return 0; };
    const auto b = MakeBatch(p, {{100'000, W(6, 1)}}, 6);
    const auto raw = specie::tx::SerializeUnplaced(b);
    const auto r1 = adm.SubmitFromRpc(raw);
    BOOST_CHECK(r1.accepted);
    BOOST_CHECK(!r1.already_in_pool);
    // The worker wakes the caller before it runs on_admitted, so wait for the callback.
    for (int i = 0; i < 1000 && admitted_cb.load() == 0; ++i)
      std::this_thread::sleep_for(std::chrono::milliseconds(5));
    BOOST_CHECK_EQUAL(admitted_cb.load(), 1);

    const auto r2 = adm.SubmitFromRpc(raw);
    BOOST_CHECK(r2.accepted);
    BOOST_CHECK(r2.already_in_pool);
    BOOST_CHECK_EQUAL(admitted_cb.load(), 1);
  }

  adm.Stop();
}

BOOST_AUTO_TEST_CASE(admission_stale_tip_mid_verify_and_queue_segregation) {
  const auto p = MakeRegParams(5);
  BridgeState bridge;
  RegisterAndFund(bridge, p, 1'000'000, 1);
  ReleaseMempool pool;
  std::mutex mu;
  uint256 tip_hash{};
  tip_hash.begin()[0] = 0x11;
  uint64_t tip_height = 20;

  std::mutex gate_mu;
  std::condition_variable gate_cv;
  bool in_verify = false;
  bool release_verify = false;
  int32_t scripted_rc = 4;

  ScriptedVerifier verifier;
  verifier.on_verify = [&](uint64_t, const Word&) -> int32_t {
    std::unique_lock<std::mutex> lk(gate_mu);
    in_verify = true;
    gate_cv.notify_all();
    gate_cv.wait(lk, [&]() { return release_verify; });
    return scripted_rc;
  };

  std::atomic<int> p2p_penalties{0};
  std::mutex p2p_mu;
  std::condition_variable p2p_cv;
  int p2p_done = 0;

  ReleaseAdmissionEnv env;
  env.with_tip_lock = [&](const ReleaseAdmissionEnv::TipLockCallback& fn) {
    std::lock_guard<std::mutex> lk(mu);
    fn(tip_hash, tip_height, bridge, pool);
    return true;
  };
  env.get_verifier = [&]() -> ReleaseVerifier* { return &verifier; };
  env.now_unix = []() -> int64_t { return 3000; };
  env.on_peer_penalty = [&](int64_t, int pen, const std::string&) { p2p_penalties.fetch_add(pen); };
  env.on_p2p_finished = [&](const specie::tx::BatchId&, bool) {
    std::lock_guard<std::mutex> lk(p2p_mu);
    ++p2p_done;
    p2p_cv.notify_all();
  };

  ReleaseAdmission adm(std::move(env), 0);
  adm.Start();

  const auto b_stale = MakeBatch(p, {{100'000, W(20, 1)}}, 20);
  const auto raw_stale = specie::tx::SerializeUnplaced(b_stale);
  BOOST_REQUIRE(adm.SubmitFromP2p(raw_stale, 7));

  {
    std::unique_lock<std::mutex> lk(gate_mu);
    BOOST_REQUIRE(gate_cv.wait_for(lk, std::chrono::seconds(5), [&]() { return in_verify; }));
  }

  {
    std::lock_guard<std::mutex> lk(mu);
    tip_hash.begin()[0] = 0x22;
    tip_height = 21;
  }

  std::vector<std::thread> rpc_threads;
  std::vector<ReleaseAdmissionResult> rpc_results(4);
  for (int i = 0; i < 4; ++i) {
    const auto bi = MakeBatch(p, {{100'000, W(static_cast<uint8_t>(30 + i), 1)}}, static_cast<uint8_t>(30 + i));
    auto raw_i = specie::tx::SerializeUnplaced(bi);
    rpc_threads.emplace_back([&, i, raw_i = std::move(raw_i)]() {
      rpc_results[i] = adm.SubmitFromRpc(raw_i, std::chrono::milliseconds(5000));
    });
  }
  for (int tries = 0; tries < 200; ++tries) {
    if (adm.RpcQueueSize() == 4)
      break;
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
  }
  BOOST_REQUIRE_EQUAL(adm.RpcQueueSize(), 4u);

  {
    const auto b5 = MakeBatch(p, {{100'000, W(40, 1)}}, 40);
    const auto r5 = adm.SubmitFromRpc(specie::tx::SerializeUnplaced(b5), std::chrono::milliseconds(5000));
    BOOST_CHECK(!r5.accepted);
    BOOST_CHECK_EQUAL(r5.stage, "queue_full");
  }

  {
    const auto bp2 = MakeBatch(p, {{100'000, W(41, 1)}}, 41);
    BOOST_CHECK(adm.SubmitFromP2p(specie::tx::SerializeUnplaced(bp2), 8));
  }

  {
    const auto breorg = MakeBatch(p, {{100'000, W(42, 1)}}, 42);
    BOOST_CHECK(adm.SubmitFromReorg(breorg));
    BOOST_CHECK_EQUAL(adm.P2pQueueSize(), 2u);
  }

  {
    std::lock_guard<std::mutex> lk(gate_mu);
    release_verify = true;
    gate_cv.notify_all();
  }

  for (auto& t : rpc_threads)
    t.join();
  {
    std::unique_lock<std::mutex> lk(p2p_mu);
    BOOST_REQUIRE(p2p_cv.wait_for(lk, std::chrono::seconds(5), [&]() { return p2p_done == 2; }));
  }

  BOOST_CHECK_EQUAL(p2p_penalties.load(), 50);
  BOOST_CHECK(!adm.IsKnownRejectedOrPending(specie::tx::ComputeBatchId(raw_stale)));

  adm.Stop();
}

size_t SumRawBytes(const ReleaseMempool& pool) {
  size_t n = 0;
  for (const auto& e : pool.CollectOrdered())
    n += e.raw_bytes.size();
  return n;
}

BOOST_AUTO_TEST_CASE(duplicate_fee_floor_and_byte_accounting) {
  const auto p = MakeRegParams(6);
  const uint256 tip{};
  ReleaseMempool pool;

  auto e1 = MakeEntry(p, MakeBatch(p, {{100'000, W(1, 6)}}, 1), 20, tip);
  const uint64_t fee1 = e1.total_fee;
  BOOST_REQUIRE_GT(fee1, 1u);
  const auto copy1 = e1;
  const uint64_t admitted0 = pool.TotalAdmitted();
  BOOST_CHECK(pool.CheckHeadroom(e1.batch, fee1, fee1 + 1) == ReleasePoolInsertResult::FeeTooLow);
  BOOST_CHECK(pool.CheckHeadroom(e1.batch, fee1, fee1) == ReleasePoolInsertResult::Admitted);
  BOOST_CHECK(pool.InsertAtomic(e1, fee1 + 1) == ReleasePoolInsertResult::FeeTooLow);
  BOOST_CHECK_EQUAL(pool.Size(), 0u);
  BOOST_CHECK_EQUAL(pool.TotalAdmitted(), admitted0);
  BOOST_CHECK(pool.InsertAtomic(std::move(e1), fee1) == ReleasePoolInsertResult::Admitted);
  BOOST_CHECK_EQUAL(pool.Size(), 1u);
  BOOST_CHECK_EQUAL(pool.TotalAdmitted(), admitted0 + 1);

  BOOST_CHECK(pool.InsertAtomic(copy1, 0) == ReleasePoolInsertResult::Duplicate);
  BOOST_CHECK_EQUAL(pool.Size(), 1u);
  BOOST_CHECK_EQUAL(pool.TotalAdmitted(), admitted0 + 1);
  BOOST_CHECK_EQUAL(pool.TotalBytes(), copy1.raw_bytes.size());
  std::vector<uint8_t> raw;
  BOOST_REQUIRE(pool.GetRawBytes(copy1.batch_id, raw));
  BOOST_CHECK(raw == copy1.raw_bytes);

  auto e2 = MakeEntry(p, MakeBatch(p, {{100'000, W(2, 6)}, {100'000, W(3, 6)}}, 2), 20, tip);
  BOOST_REQUIRE(pool.InsertAtomic(e2, 0) == ReleasePoolInsertResult::Admitted);
  BOOST_CHECK_EQUAL(pool.TotalBytes(), SumRawBytes(pool));

  // A replacement over both entries leaves exactly its own bytes.
  auto win = MakeEntry(p, MakeBatch(p, {{300'000, W(1, 6)}, {300'000, W(2, 6)}}, 3), 20, tip);
  BOOST_REQUIRE_GT(win.total_fee, fee1 + e2.total_fee);
  BOOST_REQUIRE(pool.InsertAtomic(win, 0) == ReleasePoolInsertResult::Admitted);
  BOOST_CHECK_EQUAL(pool.Size(), 1u);
  BOOST_CHECK_EQUAL(pool.TotalBytes(), win.raw_bytes.size());
  // W(3, 6) left the index with e2, so it no longer conflicts.
  BOOST_CHECK(pool.CheckHeadroom(MakeBatch(p, {{100'000, W(3, 6)}}, 4), 1, 0) == ReleasePoolInsertResult::Admitted);
}

BOOST_AUTO_TEST_CASE(conflicts_are_keyed_by_chain_and_nullifier) {
  const auto pa = MakeRegParams(7);
  const auto pb = MakeRegParams(8);
  BOOST_REQUIRE(specie::tx::RegParamsChainId(pa) != specie::tx::RegParamsChainId(pb));
  const uint256 tip{};
  ReleaseMempool pool;
  const Word nf = W(9, 9);
  auto ea = MakeEntry(pa, MakeBatch(pa, {{100'000, nf}}, 1), 20, tip);
  auto eb = MakeEntry(pb, MakeBatch(pb, {{100'000, nf}}, 2), 20, tip);
  BOOST_REQUIRE(pool.InsertAtomic(ea, 0) == ReleasePoolInsertResult::Admitted);
  std::vector<specie::tx::BatchId> evicted;
  BOOST_CHECK_MESSAGE(pool.InsertAtomic(eb, 0, &evicted) == ReleasePoolInsertResult::Admitted,
                      "the same nullifier on another chain is not a conflict");
  BOOST_CHECK(evicted.empty());
  BOOST_CHECK_EQUAL(pool.Size(), 2u);
  auto ea2 = MakeEntry(pa, MakeBatch(pa, {{100'000, nf}}, 3), 20, tip);
  BOOST_CHECK_MESSAGE(pool.InsertAtomic(ea2, 0) == ReleasePoolInsertResult::ConflictLowerFee,
                      "the same nullifier on the same chain at an equal fee conflicts");
}

BOOST_AUTO_TEST_CASE(full_pool_evicts_the_newest_of_equal_lowest_fees) {
  const auto p = MakeRegParams(9);
  const uint256 tip{};
  ReleaseMempool pool;
  std::vector<specie::tx::BatchId> ids;
  for (uint32_t i = 0; i < specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES; ++i) {
    auto e =
        MakeEntry(p, MakeBatch(p, {{100'000, W(static_cast<uint8_t>(i), 0x31)}}, static_cast<uint8_t>(i)), 20, tip);
    ids.push_back(e.batch_id);
    BOOST_REQUIRE(pool.InsertAtomic(std::move(e), 0) == ReleasePoolInsertResult::Admitted);
  }
  const uint64_t tail_fee = pool.GetEntry(ids[0])->total_fee;
  {
    const auto eq = MakeBatch(p, {{100'000, W(0x70, 0x32)}}, 0xF0);
    BOOST_CHECK(pool.CheckHeadroom(eq, tail_fee, 0) == ReleasePoolInsertResult::PoolFull);
    BOOST_CHECK(pool.CheckHeadroom(eq, tail_fee + 1, 0) == ReleasePoolInsertResult::Admitted);
    BOOST_CHECK_EQUAL(pool.Size(), specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES);
  }
  auto hi = MakeEntry(p, MakeBatch(p, {{200'000, W(0x71, 0x32)}}, 0xF1), 20, tip);
  std::vector<specie::tx::BatchId> evicted;
  BOOST_REQUIRE(pool.InsertAtomic(std::move(hi), 0, &evicted) == ReleasePoolInsertResult::Admitted);
  BOOST_REQUIRE_EQUAL(evicted.size(), 1u);
  BOOST_CHECK_MESSAGE(evicted[0] == ids.back(), "on equal fees the newest entry is evicted and the oldest kept");
  BOOST_CHECK(pool.Contains(ids.front()));
  BOOST_CHECK_EQUAL(pool.TotalBytes(), SumRawBytes(pool));

  const auto ordered = pool.CollectOrdered();
  BOOST_REQUIRE_EQUAL(ordered.size(), specie::mempool::MAX_RELEASE_MEMPOOL_BATCHES);
  BOOST_CHECK_MESSAGE(ordered[0].total_fee > ordered[1].total_fee, "the higher fee leads");
  BOOST_CHECK_MESSAGE(ordered[1].batch_id == ids[0], "equal fees are ordered oldest first");
  BOOST_CHECK(ordered.back().batch_id == ids[ids.size() - 2]);
}

BOOST_AUTO_TEST_CASE(revalidation_evicts_on_ramp_height_registration_and_anchor) {
  const auto p = MakeRegParams(10);
  BridgeState bridge;
  RegisterAndFund(bridge, p, 500'000, 1);
  const uint256 tip{};
  const auto base = MakeEntry(p, MakeBatch(p, {{100'000, W(1, 10)}}, 1), 20, tip);
  auto fresh_pool = [&](const ReleaseMempoolEntry& e) {
    ReleaseMempool pool;
    BOOST_REQUIRE(pool.InsertAtomic(e, 0) == ReleasePoolInsertResult::Admitted);
    return pool;
  };
  const uint64_t lag = static_cast<uint64_t>(specie::consensus::AGG_LAG);
  {
    auto pool = fresh_pool(base);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(lag - 1, bridge) == 1u, "next height == AGG_LAG is a ramp height");
    pool = fresh_pool(base);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(lag, bridge) == 0u, "next height == AGG_LAG+1 keeps the batch");
  }
  {
    auto pool = fresh_pool(base);
    BridgeState empty;
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, empty) == 1u, "an unregistered chain evicts the batch");
  }
  {
    auto e = base;
    e.reg_words.vk_commit = W(0x7E);
    auto pool = fresh_pool(e);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 1u, "a vk_commit that no longer matches evicts");
  }
  {
    auto e = base;
    e.reg_words.burn_contract = W(0x7E);
    auto pool = fresh_pool(e);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 1u, "a burn_contract that no longer matches evicts");
  }
  {
    auto e = base;
    e.anchor = W(0x7E);
    auto pool = fresh_pool(e);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 1u, "an anchor that no longer matches evicts");
  }
  {
    auto e = MakeEntry(p, MakeBatch(p, {{100, W(2, 10)}}, 2), 20, tip);
    auto pool = fresh_pool(e);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 1u, "a record below the release fee floor evicts");
  }
  {
    auto e = MakeEntry(p, MakeBatch(p, {{250'000, W(3, 10)}, {250'000, W(4, 10)}}, 3), 20, tip);
    auto pool = fresh_pool(e);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 0u, "a total equal to the reserve is kept");
    auto over = MakeEntry(p, MakeBatch(p, {{250'000, W(3, 10)}, {250'001, W(4, 10)}}, 4), 20, tip);
    pool = fresh_pool(over);
    BOOST_CHECK_MESSAGE(pool.RevalidateAgainstTip(20, bridge) == 1u, "a total one above the reserve evicts");
  }
}

BOOST_AUTO_TEST_CASE(reject_cache_is_lru_and_bounded) {
  specie::mempool::BoundedRejectCache cache(2);
  specie::tx::BatchId a{}, b{}, c{};
  a[0] = 1;
  b[0] = 2;
  c[0] = 3;
  ReleaseAdmissionResult ra;
  ra.verdict = "A";
  cache.Insert(a, ra);
  cache.Insert(b, ReleaseAdmissionResult{});
  ReleaseAdmissionResult got;
  BOOST_REQUIRE(cache.Lookup(a, &got));
  BOOST_CHECK_EQUAL(got.verdict, "A");
  cache.Insert(c, ReleaseAdmissionResult{});
  BOOST_CHECK_EQUAL(cache.Size(), 2u);
  BOOST_CHECK_MESSAGE(cache.Contains(a), "a lookup refreshes the entry");
  BOOST_CHECK_MESSAGE(!cache.Contains(b), "the least recently used entry is evicted");
  BOOST_CHECK(cache.Contains(c));
  ra.verdict = "A2";
  cache.Insert(a, ra);
  BOOST_CHECK_EQUAL(cache.Size(), 2u);
  BOOST_REQUIRE(cache.Lookup(a, &got));
  BOOST_CHECK_EQUAL(got.verdict, "A2");

  specie::mempool::BoundedRejectCache off(0);
  off.Insert(a, ra);
  BOOST_CHECK_EQUAL(off.Size(), 0u);
}

BOOST_AUTO_TEST_CASE(dry_run_screening_verdicts) {
  const auto p = MakeRegParams(11);
  const auto other = MakeRegParams(12);
  BridgeState bridge;
  const Word cid = RegisterAndFund(bridge, p, 1'000'000, 1);
  ReleaseMempool pool;
  uint64_t tip_height = 20;
  ScriptedVerifier verifier;
  verifier.on_verify = [](uint64_t, const Word&) -> int32_t { return 0; };

  ReleaseAdmissionEnv env;
  env.with_tip_lock = [&](const ReleaseAdmissionEnv::TipLockCallback& fn) {
    fn(uint256{}, tip_height, bridge, pool);
    return true;
  };
  env.get_verifier = [&]() -> ReleaseVerifier* { return &verifier; };
  env.now_unix = []() -> int64_t { return 1000; };
  ReleaseAdmission adm(std::move(env), 0);
  auto run = [&](const ReleaseBatch& b) { return adm.DryRunVerify(specie::tx::SerializeUnplaced(b)); };

  {
    const auto r = run(MakeBatch(p, {{100'000, W(1, 11)}, {200'000, W(2, 11)}}, 1));
    BOOST_CHECK(r.accepted);
    BOOST_CHECK_EQUAL(r.verdict, "Foldable");
    BOOST_CHECK_EQUAL(r.height, 21u);
    BOOST_CHECK_EQUAL(r.total_gross, 300'000u);
    BOOST_REQUIRE_EQUAL(r.items.size(), 2u);
    uint64_t fees = 0;
    for (size_t i = 0; i < 2; ++i) {
      const uint64_t g = (i + 1) * 100'000;
      BOOST_CHECK_EQUAL(r.items[i].gross, g);
      BOOST_CHECK_EQUAL(r.items[i].fee, specie_release_fee(21, g));
      BOOST_CHECK_EQUAL(r.items[i].net, g - r.items[i].fee);
      fees += r.items[i].fee;
    }
    BOOST_CHECK_EQUAL(r.total_fee, fees);
    BOOST_CHECK_EQUAL(pool.Size(), 0u);
  }
  {
    auto b = MakeBatch(p, {{100'000, W(1, 11)}, {100'000, W(2, 11)}}, 2);
    b.records[1].chain_id = specie::tx::RegParamsChainId(other);
    const auto r = run(b);
    BOOST_CHECK(!r.accepted && r.permanent_reject);
    BOOST_CHECK_EQUAL(r.verdict, "MixedChainId");
  }
  {
    auto b = MakeBatch(p, {{100'000, W(1, 11)}}, 3);
    b.witness.params[specie::tx::pw::RECOVERY_RULE] = W(0x6F);
    const auto r = run(b);
    BOOST_CHECK(!r.accepted && r.permanent_reject);
    BOOST_CHECK_EQUAL(r.verdict, "ParamSelfCertFailed");
    BOOST_CHECK_EQUAL(r.abi_rc, 3);
  }
  {
    const auto r = run(MakeBatch(p, {{100'000, W(1, 11)}, {100'000, W(1, 11)}}, 4));
    BOOST_CHECK(!r.accepted && r.permanent_reject);
    BOOST_CHECK_EQUAL(r.verdict, "DuplicateNullifierInBatch");
  }
  {
    const auto r = run(MakeBatch(other, {{100'000, W(1, 11)}}, 5));
    BOOST_CHECK(!r.accepted && r.tip_reject && !r.permanent_reject);
    BOOST_CHECK_EQUAL(r.verdict, "NotRegistered");
  }
  {
    const auto r = run(MakeBatch(p, {{100, W(1, 11)}}, 6));
    BOOST_CHECK(!r.accepted && r.tip_reject);
    BOOST_CHECK_EQUAL(r.verdict, "BelowFloor");
    BOOST_CHECK_EQUAL(r.abi_rc, 7);
  }
  {
    const auto ok = run(MakeBatch(p, {{500'000, W(1, 11)}, {500'000, W(2, 11)}}, 7));
    BOOST_CHECK_MESSAGE(ok.accepted, "a total equal to the reserve passes screening");
    const auto r = run(MakeBatch(p, {{500'000, W(1, 11)}, {500'001, W(2, 11)}}, 8));
    BOOST_CHECK(!r.accepted && r.tip_reject);
    BOOST_CHECK_EQUAL(r.verdict, "ReserveUnderflow");
  }
  {
    tip_height = static_cast<uint64_t>(specie::consensus::AGG_LAG) - 1;
    const auto r = run(MakeBatch(p, {{100'000, W(1, 11)}}, 9));
    BOOST_CHECK(!r.accepted && r.tip_reject);
    BOOST_CHECK_EQUAL(r.verdict, "ReleaseAtRampHeight");
    tip_height = static_cast<uint64_t>(specie::consensus::AGG_LAG);
    BOOST_CHECK_MESSAGE(run(MakeBatch(p, {{100'000, W(1, 11)}}, 9)).accepted, "the first post-ramp height passes");
    tip_height = 20;
  }
  {
    BlockBody rel_bb;
    rel_bb.releases.push_back(specie::tx::BlockRelease{cid, 100'000, W(0x50), W(5, 11), 0});
    ReleaseWitness w;
    w.b_cnt = 1;
    w.proof = std::vector<uint8_t>(64, 0x11);
    w.vk = std::vector<uint8_t>(64, 0x22);
    w.params = ParamsWords(p);
    rel_bb.witnesses.push_back(w);
    BOOST_REQUIRE(bridge.ApplyBlock(rel_bb, BridgeState::BurnedFeeAt(0, 12), 12) == BridgeState::ApplyError::Ok);
    const auto r = run(MakeBatch(p, {{100'000, W(4, 11)}, {100'000, W(5, 11)}}, 10));
    BOOST_CHECK(!r.accepted && r.tip_reject);
    BOOST_CHECK_EQUAL(r.verdict, "ReplayedNullifier");
  }
  {
    std::vector<uint8_t> junk(10, 0x00);
    const auto r = adm.DryRunVerify(junk);
    BOOST_CHECK(!r.accepted && r.permanent_reject);
    BOOST_CHECK_EQUAL(r.verdict, "Malformed");
    std::vector<uint8_t> huge(specie::tx::MAX_RELEASE_BATCH_WIRE_BYTES + 1, 0x00);
    BOOST_CHECK_EQUAL(adm.DryRunVerify(huge).verdict, "OversizedBatch");
  }
  BOOST_CHECK_EQUAL(pool.Size(), 0u);
  BOOST_CHECK_MESSAGE(verifier.calls.load() >= 3, "the verifier ran for each batch that passed screening");
}

BOOST_AUTO_TEST_CASE(ordinary_mempool_fee_density_beats_raw_sin) {
  LOCK(::cs_main);
  Mempool mp(
      1 << 20,
      [](const uint8_t*) { return 1; },
      Mempool::DEFAULT_EXPIRY,
      []() -> int64_t { return 10; },
      [](const SpecieTransaction&) { return true; },
      3u);

  SpecieTransaction tx_a;
  tx_a.version = 1;
  tx_a.fee_max = 1'000'000;
  tx_a.expiry_height = 1000;
  tx_a.inputs.push_back(TxInput{50'000'000, W(1), W(2), std::vector<uint8_t>(64, 1)});
  tx_a.outputs.push_back(TxOutput{24'000'000, W(3), W(4)});
  tx_a.outputs.push_back(TxOutput{25'000'000, W(5), W(6)});

  SpecieTransaction tx_b;
  tx_b.version = 1;
  tx_b.fee_max = 1'000'000;
  tx_b.expiry_height = 1000;
  tx_b.inputs.push_back(TxInput{90'000'000, W(10), W(11), std::vector<uint8_t>(64, 2)});
  for (int i = 0; i < 16; ++i) {
    tx_b.outputs.push_back(TxOutput{5'000'000, W(static_cast<uint8_t>(20 + i)), W(static_cast<uint8_t>(40 + i))});
  }

  BOOST_REQUIRE_EQUAL(Mempool::TxLoad(tx_a), 1u);
  BOOST_REQUIRE_EQUAL(Mempool::TxLoad(tx_b), 3u);

  BOOST_REQUIRE(mp.Accept(tx_b) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE(mp.Accept(tx_a) == AcceptResult::ACCEPTED);

  Word id_a{}, id_b{};
  BOOST_REQUIRE(specie::tx::Txid(tx_a, 3u, 11, id_a));
  BOOST_REQUIRE(specie::tx::Txid(tx_b, 3u, 11, id_b));

  const auto tmpl = mp.CollectForTemplate(1 << 20);
  BOOST_REQUIRE_EQUAL(tmpl.size(), 2u);
  BOOST_CHECK_MESSAGE(tmpl[0].txid == id_a, "higher sec_fee/tx_load (tx_a) MUST rank ahead of higher raw Σin (tx_b)");
  BOOST_CHECK_MESSAGE(tmpl[1].txid == id_b, "tx_b ranks second");
}

BOOST_AUTO_TEST_SUITE_END()
