// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Mempool simulator: drives the real Mempool accept, eviction and template selection at scale.
// Thousands of synthetic transactions run with the coin-state liveness oracle and the signature
// verifier injected as stubs, so pool policy is tested without signing cost or mining.
// Scenario tests fill a 1 MiB pool to REJECT_FULL and check that a higher-rank transaction
// displaces a lower one at capacity. A differential test fuzzes the pool against a small reference
// model over a seeded random stream, comparing verdicts, ordered template output and byte totals.
// Synthetic transactions pass the value gate by construction, so only policy verdicts can occur.
// Boundary cases cover expiry height, the byte cap, equal-rank eviction order, TTL expiry, block
// removal of conflicting entries, and the amount and fee bounds.

#include <mempool/mempool.hpp>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <util/time.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>

using specie::mempool::Mempool;
using specie::mempool::AcceptResult;
using specie::tx::SpecieTransaction;
using specie::tx::Word;

namespace {

Word CanonWord(uint32_t id, uint8_t tag) {
  Word w{};
  w[0] = id & 0xff;
  w[1] = (id >> 8) & 0xff;
  w[4] = (id >> 16) & 0xff;
  w[5] = (id >> 24) & 0xff;
  w[8] = tag;
  return w;
}

constexpr uint64_t SIM_FEE = 1000;

struct Coin {
  uint64_t amount;
  Word owner;
  Word salt;
};
Coin SimCoin(uint32_t id, uint64_t amount) {
  return {amount, CanonWord(id, 0xC0), CanonWord(id, 0x5A)};
}

SpecieTransaction SimTx(const std::vector<Coin>& coins,
                        size_t pad,
                        uint32_t out_id,
                        uint64_t expiry = 4'000'000'000ULL) {
  SpecieTransaction t;
  t.version = 1;
  t.fee_max = 1'000'000;
  t.expiry_height = expiry;
  uint64_t sin = 0;
  for (const auto& c : coins) {
    t.inputs.push_back({c.amount, c.owner, c.salt, {}});
    sin += c.amount;
  }
  t.outputs.push_back({sin - SIM_FEE, CanonWord(out_id, 0x00), CanonWord(out_id, 0x11)});
  if (!t.inputs.empty() && pad)
    t.inputs[0].sig.assign(pad, 0xAB);
  return t;
}

SpecieTransaction MakeMultiTx(const std::vector<Coin>& coins,
                              const std::vector<uint64_t>& out_amounts,
                              uint8_t version,
                              uint32_t tag) {
  SpecieTransaction t;
  t.version = version;
  t.fee_max = 1'000'000;
  t.expiry_height = 4'000'000'000ULL;
  for (const auto& c : coins)
    t.inputs.push_back({c.amount, c.owner, c.salt, {}});
  uint32_t oi = 0;
  for (uint64_t a : out_amounts) {
    t.outputs.push_back({a, CanonWord(tag + oi + 1, 0x00), CanonWord(tag + oi + 1, 0x11)});
    ++oi;
  }
  return t;
}

int AllLive(const uint8_t*) {
  return 1;
}
bool AlwaysVerify(const SpecieTransaction&) {
  return true;
}

Mempool MakeSimPool(size_t max_bytes) {
  return Mempool(max_bytes, &AllLive, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);
}

struct ModelPool {
  size_t max_bytes;
  size_t bytes = 0;
  uint64_t next_seq = 0;
  struct Entry {
    uint64_t sec_fee;
    uint64_t tx_load;
    size_t bytes;
    uint64_t seq;
    std::vector<Word> commits;
  };
  std::map<Word, Entry> entries;
  std::map<Word, Word> spends;

  static bool FeerateLess(uint64_t va, size_t da, uint64_t vb, size_t db) {
    return static_cast<unsigned __int128>(va) * static_cast<unsigned __int128>(db) <
           static_cast<unsigned __int128>(vb) * static_cast<unsigned __int128>(da);
  }
  bool WouldSelfEvict(uint64_t sec_fee, uint64_t tx_load, size_t nb) const {
    if (bytes + nb <= max_bytes)
      return false;
    const size_t overage = bytes + nb - max_bytes;
    size_t lower = 0;
    for (const auto& [id, e] : entries)
      if (FeerateLess(e.sec_fee, e.tx_load, sec_fee, tx_load))
        lower += e.bytes;
    return lower < overage;
  }
  void EvictWhileOver() {
    while (bytes > max_bytes && !entries.empty()) {
      const Word* low = nullptr;
      const Entry* le = nullptr;
      for (const auto& [id, e] : entries) {
        if (!le) {
          low = &id;
          le = &e;
          continue;
        }
        if (FeerateLess(e.sec_fee, e.tx_load, le->sec_fee, le->tx_load)) {
          low = &id;
          le = &e;
          continue;
        }
        if (FeerateLess(le->sec_fee, le->tx_load, e.sec_fee, e.tx_load))
          continue;
        if (e.seq > le->seq) {
          low = &id;
          le = &e;
        }
      }
      const Word id = *low;
      for (const auto& c : entries[id].commits)
        spends.erase(c);
      bytes -= entries[id].bytes;
      entries.erase(id);
    }
  }
  std::string Accept(const SpecieTransaction& t) {
    Word txid{};
    specie::tx::Txid(t, 3u, 0, txid);
    std::vector<Word> commits;
    for (const auto& in : t.inputs) {
      Word c{};
      specie::tx::Commitment(in.amount, in.owner, in.salt, c);
      commits.push_back(c);
    }
    if (entries.count(txid))
      return "DUPLICATE";
    for (const auto& c : commits)
      if (spends.count(c))
        return "CONFLICT";
    uint64_t sin = 0;
    for (const auto& in : t.inputs)
      sin += in.amount;
    const uint64_t sf = static_cast<uint64_t>(specie_sec_fee(0, sin));
    const uint64_t ld = Mempool::TxLoad(t);
    const size_t nb = specie::tx::Serialize(t).size();
    if (WouldSelfEvict(sf, ld, nb))
      return "FULL";
    entries[txid] = Entry{sf, ld, nb, next_seq++, commits};
    bytes += nb;
    for (const auto& c : commits)
      spends[c] = txid;
    EvictWhileOver();
    return "ACCEPTED";
  }
  std::vector<Word> CollectForTemplate(size_t budget) const {
    std::vector<const std::pair<const Word, Entry>*> r;
    for (const auto& kv : entries)
      r.push_back(&kv);
    std::sort(r.begin(), r.end(), [](auto a, auto b) {
      const auto& ea = a->second;
      const auto& eb = b->second;
      if (FeerateLess(ea.sec_fee, ea.tx_load, eb.sec_fee, eb.tx_load))
        return false;
      if (FeerateLess(eb.sec_fee, eb.tx_load, ea.sec_fee, ea.tx_load))
        return true;
      if (ea.seq != eb.seq)
        return ea.seq < eb.seq;
      return a->first < b->first;
    });
    std::vector<Word> picked;
    size_t used = 0;
    for (auto* kv : r) {
      if (used + kv->second.bytes > budget)
        continue;
      used += kv->second.bytes;
      picked.push_back(kv->first);
    }
    return picked;
  }
};

std::string Cat(AcceptResult r) {
  switch (r) {
  case AcceptResult::ACCEPTED:
    return "ACCEPTED";
  case AcceptResult::REJECT_DUPLICATE:
    return "DUPLICATE";
  case AcceptResult::REJECT_CONFLICT:
    return "CONFLICT";
  case AcceptResult::REJECT_FULL:
    return "FULL";
  default:
    return "OTHER:" + std::to_string(static_cast<int>(r));
  }
}

}

BOOST_AUTO_TEST_SUITE(mempool_sim)

BOOST_AUTO_TEST_CASE(sim_fills_1mb_pool_to_cap_and_overflow_is_reject_full) {
  LOCK(::cs_main);
  const size_t MAX = 1'000'000;
  Mempool m = MakeSimPool(MAX);
  int accepted = 0, full = 0;
  for (uint32_t id = 0; id < 300; ++id) {
    const AcceptResult r = m.Accept(SimTx({SimCoin(id, 50'000'000)}, 7192, 100'000 + id));
    if (r == AcceptResult::ACCEPTED)
      ++accepted;
    else if (r == AcceptResult::REJECT_FULL)
      ++full;
    else
      BOOST_FAIL("unexpected verdict " << Cat(r) << " on a value-gate-passing tx");
  }
  BOOST_CHECK_MESSAGE(full >= 1, "a 1 MiB pool of ~7.2 KB txs must overflow to REJECT_FULL");
  BOOST_CHECK_MESSAGE(accepted < 300, "the byte cap must bind before all 300 are admitted; got " << accepted);
  BOOST_CHECK_MESSAGE(m.Bytes() <= MAX, "pool " << m.Bytes() << " B is OVER its " << MAX << " B cap");
  BOOST_CHECK_MESSAGE(m.Bytes() > MAX - 8000, "pool " << m.Bytes() << " B never actually filled the cap");
  BOOST_CHECK_MESSAGE(accepted >= 120 && accepted <= 145, "expected ~135 txs to fill 1 MiB, got " << accepted);
}

BOOST_AUTO_TEST_CASE(sim_higher_rank_displaces_one_lower_at_cap) {
  LOCK(::cs_main);
  const size_t MAX = 1'000'000;
  Mempool m = MakeSimPool(MAX);
  for (uint32_t id = 0; id < 300; ++id)
    m.Accept(SimTx({SimCoin(id, 50'000'000)}, 7192, 100'000 + id));
  const size_t full_size = m.Size();
  BOOST_REQUIRE_MESSAGE(m.Bytes() + 7400 > MAX, "precondition: the pool is genuinely full");

  const SpecieTransaction hi = SimTx({SimCoin(900'000, 500'000'000)}, 7192, 999'999);
  Word hi_id{};
  specie::tx::Txid(hi, 3u, 0, hi_id);
  BOOST_REQUIRE_MESSAGE(m.Accept(hi) == AcceptResult::ACCEPTED, "a higher-rank tx must enter a full pool");
  BOOST_CHECK_MESSAGE(m.Exists(hi_id), "the admitted higher-rank tx must be resident");
  BOOST_CHECK_MESSAGE(m.Size() == full_size, "admitting one higher-rank tx must evict exactly one incumbent");
  BOOST_CHECK_MESSAGE(m.Bytes() <= MAX, "still under the cap after the swap");
}

BOOST_AUTO_TEST_CASE(sim_differential_matches_reference_model) {
  LOCK(::cs_main);
  const size_t MAX = 60'000;
  Mempool m = MakeSimPool(MAX);
  ModelPool model{MAX};
  std::mt19937 rng(0xC0FFEEu);

  const uint32_t NCOINS = 24;
  std::vector<SpecieTransaction> history;
  int n_accept = 0, n_dup = 0, n_conflict = 0, n_full = 0;

  for (int step = 0; step < 5000; ++step) {
    SpecieTransaction t;
    if (!history.empty() && (rng() % 9 == 0)) {
      t = history[rng() % history.size()];
    } else {
      const int nin = 1 + static_cast<int>(rng() % 3);
      std::set<uint32_t> ids;
      while (static_cast<int>(ids.size()) < nin)
        ids.insert(rng() % NCOINS);
      std::vector<Coin> coins;
      for (uint32_t id : ids)
        coins.push_back(SimCoin(id, 40'000'000 + (rng() % 40) * 1'000'000ull));
      t = SimTx(coins, 6000 + rng() % 3000, 500'000u + static_cast<uint32_t>(step));
      history.push_back(t);
    }

    const std::string exp = model.Accept(t);
    const std::string got = Cat(m.Accept(t));
    BOOST_REQUIRE_MESSAGE(got == exp, "step " << step << ": real=" << got << " model=" << exp);
    if (exp == "ACCEPTED")
      ++n_accept;
    else if (exp == "DUPLICATE")
      ++n_dup;
    else if (exp == "CONFLICT")
      ++n_conflict;
    else if (exp == "FULL")
      ++n_full;

    if (step % 50 == 0) {
      const auto real_sel = m.CollectForTemplate(30'000);
      const auto model_sel = model.CollectForTemplate(30'000);
      std::vector<Word> real_ids;
      real_ids.reserve(real_sel.size());
      for (const auto& e : real_sel)
        real_ids.push_back(e.txid);
      BOOST_REQUIRE_MESSAGE(real_ids == model_sel,
                            "step " << step << ": template selection diverged (" << real_ids.size() << " vs "
                                    << model_sel.size() << ")");
      BOOST_REQUIRE_MESSAGE(m.Bytes() == model.bytes,
                            "step " << step << ": pool byte total diverged (" << m.Bytes() << " vs " << model.bytes
                                    << ")");
    }
  }
  BOOST_CHECK_MESSAGE(n_accept > 0 && n_dup > 0 && n_conflict > 0 && n_full > 0,
                      "fuzz did not cover all verdicts: accept=" << n_accept << " dup=" << n_dup
                                                                 << " conflict=" << n_conflict << " full=" << n_full);
}

BOOST_AUTO_TEST_CASE(sim_expensive_verify_is_skipped_on_dup_conflict_and_full) {
  LOCK(::cs_main);
  int verify_calls = 0;
  auto counting = [&verify_calls](const SpecieTransaction&) {
    ++verify_calls;
    return true;
  };
  Mempool m(60'000, &AllLive, Mempool::DEFAULT_EXPIRY, nullptr, counting);

  const SpecieTransaction a = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
  BOOST_REQUIRE(m.Accept(a) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(verify_calls == 1, "the accepted tx is verified exactly once");

  int before = verify_calls;
  BOOST_CHECK(m.Accept(a) == AcceptResult::REJECT_DUPLICATE);
  BOOST_CHECK_MESSAGE(verify_calls == before, "a DUPLICATE must short-circuit before the verify");

  const SpecieTransaction conflict = SimTx({SimCoin(1, 50'000'000)}, 200, 999);
  before = verify_calls;
  BOOST_CHECK(m.Accept(conflict) == AcceptResult::REJECT_CONFLICT);
  BOOST_CHECK_MESSAGE(verify_calls == before, "a CONFLICT must short-circuit before the verify");

  for (uint32_t id = 2; id < 60; ++id)
    m.Accept(SimTx({SimCoin(id, 50'000'000)}, 7192, id));
  before = verify_calls;
  const SpecieTransaction overflow = SimTx({SimCoin(999'999, 50'000'000)}, 7192, 999'999);
  BOOST_CHECK(m.Accept(overflow) == AcceptResult::REJECT_FULL);
  BOOST_CHECK_MESSAGE(verify_calls == before, "a self-evicting full-pool tx must be rejected before the verify");
}

BOOST_AUTO_TEST_CASE(sim_membership_verdict_is_distinct_from_oracle_error) {
  LOCK(::cs_main);
  const SpecieTransaction t = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
  auto Absent = [](const uint8_t*) { return 0; };
  auto Broken = [](const uint8_t*) { return -1; };
  Mempool absent(1u << 20, Absent, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);
  Mempool broken(1u << 20, Broken, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);
  BOOST_CHECK(absent.Accept(t) == AcceptResult::REJECT_MEMBERSHIP);
  BOOST_CHECK(broken.Accept(t) == AcceptResult::COINSTATE_UNAVAILABLE);
}

BOOST_AUTO_TEST_CASE(sim_reorg_sweep_drops_dangling_but_keeps_on_oracle_error) {
  LOCK(::cs_main);
  auto Commit = [](uint32_t id, uint64_t amt) {
    Word c{};
    specie::tx::Commitment(amt, CanonWord(id, 0xC0), CanonWord(id, 0x5A), c);
    return c;
  };
  std::set<Word> live;
  bool broken = false;
  auto oracle = [&](const uint8_t* c) -> int {
    if (broken)
      return -1;
    Word w{};
    std::memcpy(w.data(), c, w.size());
    return live.count(w) ? 1 : 0;
  };
  live.insert(Commit(1, 50'000'000));
  Mempool m(1u << 20, oracle, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);

  const SpecieTransaction t = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
  Word id{};
  specie::tx::Txid(t, 3u, 0, id);
  BOOST_REQUIRE(m.Accept(t) == AcceptResult::ACCEPTED);

  BOOST_CHECK_MESSAGE(m.EvictNonLive() == 0, "a live input is not swept");
  BOOST_CHECK(m.Exists(id));

  broken = true;
  BOOST_CHECK_MESSAGE(m.EvictNonLive() == 0, "an oracle error must keep the entry (fail-safe)");
  BOOST_CHECK(m.Exists(id));
  broken = false;

  live.erase(Commit(1, 50'000'000));
  BOOST_CHECK_MESSAGE(m.EvictNonLive() == 1, "the dangling-input tx is swept");
  BOOST_CHECK(!m.Exists(id));
}

BOOST_AUTO_TEST_CASE(sim_expiry_height_admission_then_eviction) {
  LOCK(::cs_main);
  int64_t tip = 0;
  auto Height = [&tip]() -> int64_t { return tip; };
  Mempool m(1u << 20, &AllLive, Mempool::DEFAULT_EXPIRY, Height, &AlwaysVerify);

  const SpecieTransaction t = SimTx({SimCoin(1, 50'000'000)}, 200, 1, 1000);
  Word id{};
  specie::tx::Txid(t, 3u, 0, id);
  BOOST_REQUIRE_MESSAGE(m.Accept(t) == AcceptResult::ACCEPTED, "unexpired (tip 0 < expiry 1000)");

  tip = 2000;
  BOOST_CHECK_MESSAGE(m.EvictExpired() == 1, "the now-unmineable tx is evicted on tip advance");
  BOOST_CHECK(!m.Exists(id));
  BOOST_CHECK_MESSAGE(m.Accept(t) == AcceptResult::REJECT_EXPIRED, "expiry <= tip re-admits as REJECT_EXPIRED");
}

BOOST_AUTO_TEST_CASE(sim_at_cap_reorg_sweeps_dangling_before_readd_succeeds) {
  LOCK(::cs_main);
  auto Commit = [](uint32_t id, uint64_t amt) {
    Word c{};
    specie::tx::Commitment(amt, CanonWord(id, 0xC0), CanonWord(id, 0x5A), c);
    return c;
  };
  std::set<Word> live;
  auto oracle = [&](const uint8_t* c) -> int {
    Word w{};
    std::memcpy(w.data(), c, w.size());
    return live.count(w) ? 1 : 0;
  };
  Mempool m(60'000, oracle, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);

  int pooled = 0;
  for (uint32_t id = 1; id <= 40; ++id) {
    live.insert(Commit(id, 50'000'000));
    if (m.Accept(SimTx({SimCoin(id, 50'000'000)}, 7192, id)) == AcceptResult::ACCEPTED)
      ++pooled;
  }
  BOOST_REQUIRE_MESSAGE(pooled >= 4, "pool filled to cap with losing-branch spends; got " << pooled);

  live.insert(Commit(9000, 50'000'000));
  const SpecieTransaction disc = SimTx({SimCoin(9000, 50'000'000)}, 7192, 9000);
  BOOST_CHECK_MESSAGE(m.Accept(disc) == AcceptResult::REJECT_FULL,
                      "at cap, the disconnected tx is REJECT_FULL while the soon-dangling incumbents hold the space");

  for (uint32_t id = 1; id <= 40; ++id)
    live.erase(Commit(id, 50'000'000));
  BOOST_CHECK_MESSAGE(m.EvictNonLive() == pooled, "the sweep drops every dangling incumbent");

  BOOST_CHECK_MESSAGE(m.Accept(disc) == AcceptResult::ACCEPTED,
                      "after the sweep frees the cap, the disconnected tx re-adds (evict-before-readd)");
}

BOOST_AUTO_TEST_CASE(sim_accept_shape_and_version_edges) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(1u << 20);
  const uint64_t FL = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);

  std::vector<Coin> c32, c33;
  for (uint32_t id = 1; id <= 33; ++id) {
    Coin c = SimCoin(id, 50'000'000);
    if (id <= 32)
      c32.push_back(c);
    c33.push_back(c);
  }
  BOOST_CHECK(m.Accept(MakeMultiTx(c32, {32ull * 50'000'000 - SIM_FEE}, 1, 100)) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(m.Accept(MakeMultiTx(c33, {33ull * 50'000'000 - SIM_FEE}, 1, 200)) ==
                          AcceptResult::REJECT_STRUCTURE,
                      "33 inputs > MAX_INPUTS -> REJECT_STRUCTURE");

  std::vector<uint64_t> o32(32, FL), o33(33, FL);
  BOOST_CHECK(m.Accept(MakeMultiTx({SimCoin(40, 50'000'000)}, o32, 1, 300)) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(m.Accept(MakeMultiTx({SimCoin(41, 50'000'000)}, o33, 1, 400)) == AcceptResult::REJECT_STRUCTURE,
                      "33 outputs > MAX_OUTPUTS -> REJECT_STRUCTURE");

  BOOST_CHECK_MESSAGE(m.Accept(MakeMultiTx({SimCoin(50, 50'000'000)}, {50'000'000 - SIM_FEE}, 4, 500)) ==
                          AcceptResult::REJECT_STRUCTURE,
                      "an unsupported tx version is refused as it is at the block layer");
  BOOST_CHECK_MESSAGE(m.Accept(MakeMultiTx({}, {1000}, 1, 600)) == AcceptResult::REJECT_STRUCTURE,
                      "no inputs -> REJECT_STRUCTURE");
}

BOOST_AUTO_TEST_CASE(sim_partial_overlap_conflict_still_loses) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(1u << 20);
  BOOST_REQUIRE(m.Accept(SimTx({SimCoin(1, 50'000'000)}, 200, 1)) == AcceptResult::ACCEPTED);
  const SpecieTransaction two =
      MakeMultiTx({SimCoin(1, 50'000'000), SimCoin(2, 50'000'000)}, {100'000'000 - SIM_FEE}, 1, 2);
  BOOST_CHECK(m.Accept(two) == AcceptResult::REJECT_CONFLICT);
}

BOOST_AUTO_TEST_CASE(sim_test_only_bypasses_the_full_precheck) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(60'000);
  for (uint32_t id = 1; id < 60; ++id)
    m.Accept(SimTx({SimCoin(id, 50'000'000)}, 7192, id));
  const size_t sz = m.Size(), by = m.Bytes();
  const SpecieTransaction doomed = SimTx({SimCoin(999'999, 50'000'000)}, 7192, 999'999);
  BOOST_CHECK_MESSAGE(m.Accept(doomed, true) == AcceptResult::ACCEPTED,
                      "test_accept skips WouldSelfEvict and reports the real verdict, not a transient REJECT_FULL");
  BOOST_CHECK_MESSAGE(m.Size() == sz && m.Bytes() == by, "test_accept mutates nothing");
  BOOST_CHECK_MESSAGE(m.Accept(doomed, false) == AcceptResult::REJECT_FULL,
                      "the mutating path DOES self-evict-reject the same tx");
}

BOOST_AUTO_TEST_CASE(sim_dump_and_prefix_index_survive_eviction) {
  LOCK(::cs_main);
  Mempool m(8'000, &AllLive, Mempool::DEFAULT_EXPIRY, nullptr, &AlwaysVerify);
  const SpecieTransaction lo = SimTx({SimCoin(1, 50'000'000)}, 7192, 1);
  const SpecieTransaction hi = SimTx({SimCoin(2, 500'000'000)}, 7192, 2);
  Word lo_id{}, hi_id{};
  specie::tx::Txid(lo, 3u, 0, lo_id);
  specie::tx::Txid(hi, 3u, 0, hi_id);

  BOOST_REQUIRE(m.Accept(lo) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE(m.Accept(hi) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE_MESSAGE(!m.Exists(lo_id) && m.Exists(hi_id), "hi evicted lo");

  const auto dump = m.Txids();
  BOOST_CHECK_MESSAGE(dump.size() == 1 && dump[0] == hi_id, "Txids() dumps exactly the surviving pool");
  Word got{};
  BOOST_CHECK_MESSAGE(m.FindByPrefix32(hi_id.data(), got) && got == hi_id, "the survivor's wire handle resolves");
  BOOST_CHECK_MESSAGE(!m.FindByPrefix32(lo_id.data(), got), "the evicted tx's wire handle no longer resolves");
}

BOOST_AUTO_TEST_CASE(sim_byte_accounting_holds_under_churn) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(200'000);
  std::mt19937 rng(0x5EED1234u);
  for (int i = 0; i < 600; ++i) {
    const uint32_t coin = 1 + rng() % 200;
    const uint64_t amt = 40'000'000 + (rng() % 50) * 1'000'000ull;
    m.Accept(SimTx({SimCoin(coin, amt)}, 6000 + rng() % 3000, 700'000u + static_cast<uint32_t>(i)));
  }
  BOOST_REQUIRE_MESSAGE(m.Size() > 5, "the churn must leave a populated pool, else the invariant is vacuous");
  size_t sum = 0;
  for (const auto& e : m.CollectForTemplate(SIZE_MAX))
    sum += specie::tx::Serialize(e.tx).size();
  BOOST_CHECK_MESSAGE(m.Bytes() == sum,
                      "m_bytes (" << m.Bytes() << ") must equal Σ Serialize over the resident set (" << sum << ")");
  BOOST_CHECK_MESSAGE(m.Bytes() <= 200'000, "and never exceeds the cap");
}

BOOST_AUTO_TEST_CASE(sim_byte_accounting_holds_across_expiry) {
  LOCK(::cs_main);
  int64_t tip = 0;
  auto Height = [&tip]() -> int64_t { return tip; };
  Mempool m(1u << 20, &AllLive, Mempool::DEFAULT_EXPIRY, Height, &AlwaysVerify);
  for (uint32_t id = 1; id <= 60; ++id)
    m.Accept(SimTx({SimCoin(id, 50'000'000)}, 6000 + (id % 7) * 300, id, (id % 3 == 0) ? 1000 : 4'000'000'000ULL));
  const size_t before = m.Size();
  tip = 2000;
  const int expired = m.EvictExpired();
  BOOST_REQUIRE_MESSAGE(expired > 0 && m.Size() > 5, "some (not all) expired -> a mixed, populated residual");
  BOOST_CHECK_EQUAL(m.Size(), before - static_cast<size_t>(expired));
  size_t sum = 0;
  for (const auto& e : m.CollectForTemplate(SIZE_MAX))
    sum += specie::tx::Serialize(e.tx).size();
  BOOST_CHECK_MESSAGE(m.Bytes() == sum, "m_bytes (" << m.Bytes() << ") == Σ Serialize (" << sum << ") after expiry");
}

BOOST_AUTO_TEST_CASE(sim_expiry_height_boundaries) {
  LOCK(::cs_main);
  int64_t tip = 999;
  auto Height = [&tip]() -> int64_t { return tip; };
  Mempool m(1u << 20, &AllLive, Mempool::DEFAULT_EXPIRY, Height, &AlwaysVerify);
  const uint64_t kMin = Mempool::MIN_ADMISSION_EXPIRY_BLOCKS;

  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(1, 50'000'000)}, 200, 1, 0)) == AcceptResult::REJECT_EXPIRED,
                      "expiry_height 0 is never minable");
  tip = 1000;
  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(2, 50'000'000)}, 200, 2, 1000)) == AcceptResult::REJECT_EXPIRED,
                      "expiry == tip is refused");
  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(3, 50'000'000)}, 200, 3, 1001)) == AcceptResult::REJECT_EXPIRED,
                      "expiry == tip+1 is refused on admission to prevent next-block churn");
  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(4, 50'000'000)}, 200, 4, 1000 + kMin - 1)) ==
                          AcceptResult::REJECT_EXPIRED,
                      "expiry == tip + k - 1 is refused on admission");
  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(5, 50'000'000)}, 200, 5, 1000 + kMin)) == AcceptResult::ACCEPTED,
                      "expiry == tip + k is admitted");

  // Once admitted, the tx stays in the pool until tip reaches its expiry_height.
  tip = static_cast<int64_t>(1000 + kMin - 1);
  BOOST_CHECK_EQUAL(m.EvictExpired(), 0);
  BOOST_CHECK_EQUAL(m.Size(), 1u);
  tip = static_cast<int64_t>(1000 + kMin);
  BOOST_CHECK_MESSAGE(m.EvictExpired() == 1, "the entry is evicted once the tip reaches its expiry");
  BOOST_CHECK_EQUAL(m.Size(), 0u);
}

BOOST_AUTO_TEST_CASE(sim_block_removal_drops_conflicts_and_keeps_unrelated) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(1u << 20);
  const SpecieTransaction a = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
  const SpecieTransaction b = SimTx({SimCoin(2, 50'000'000)}, 200, 2);
  Word id_a{}, id_b{};
  specie::tx::Txid(a, 3u, 0, id_a);
  specie::tx::Txid(b, 3u, 0, id_b);
  BOOST_REQUIRE(m.Accept(a) == AcceptResult::ACCEPTED);
  BOOST_REQUIRE(m.Accept(b) == AcceptResult::ACCEPTED);
  const size_t b_bytes = specie::tx::Serialize(b).size();

  const SpecieTransaction mined = SimTx({SimCoin(1, 50'000'000)}, 200, 77);
  Word id_mined{};
  specie::tx::Txid(mined, 3u, 0, id_mined);
  BOOST_REQUIRE(id_mined != id_a);
  m.RemoveForBlock({mined});
  BOOST_CHECK_MESSAGE(!m.Exists(id_a), "a pooled tx spending a coin the block spent is dropped");
  BOOST_CHECK_MESSAGE(m.Exists(id_b), "an unrelated pooled tx stays");
  BOOST_CHECK_EQUAL(m.Size(), 1u);
  BOOST_CHECK_EQUAL(m.Bytes(), b_bytes);
  BOOST_CHECK_MESSAGE(m.Accept(SimTx({SimCoin(1, 50'000'000)}, 200, 78)) == AcceptResult::ACCEPTED,
                      "the dropped tx's input no longer blocks a new spend in the pool");
}

BOOST_AUTO_TEST_CASE(sim_cap_boundary_and_equal_rank_eviction_order) {
  LOCK(::cs_main);
  const SpecieTransaction lo1 = SimTx({SimCoin(1, 50'000'000)}, 3000, 1);
  const SpecieTransaction lo2 = SimTx({SimCoin(2, 50'000'000)}, 3000, 2);
  const SpecieTransaction hi = SimTx({SimCoin(3, 500'000'000)}, 3000, 3);
  const size_t sz = specie::tx::Serialize(lo1).size();
  BOOST_REQUIRE_EQUAL(specie::tx::Serialize(lo2).size(), sz);
  BOOST_REQUIRE_EQUAL(specie::tx::Serialize(hi).size(), sz);
  Word id1{}, id2{}, idh{};
  specie::tx::Txid(lo1, 3u, 0, id1);
  specie::tx::Txid(lo2, 3u, 0, id2);
  specie::tx::Txid(hi, 3u, 0, idh);

  Mempool m = MakeSimPool(2 * sz);
  BOOST_REQUIRE(m.Accept(lo1) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(m.Accept(lo2) == AcceptResult::ACCEPTED, "a pool filled to exactly its cap admits the tx");
  BOOST_CHECK_EQUAL(m.Bytes(), 2 * sz);
  BOOST_CHECK_MESSAGE(m.Accept(hi) == AcceptResult::ACCEPTED, "a higher-rank tx displaces an incumbent");
  BOOST_CHECK_MESSAGE(m.Exists(id1) && !m.Exists(id2) && m.Exists(idh),
                      "of two equal-rank incumbents the newer is evicted and the older kept");

  Mempool tight = MakeSimPool(2 * sz - 1);
  BOOST_REQUIRE(tight.Accept(lo1) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(tight.Accept(lo2) == AcceptResult::REJECT_FULL, "one byte short of the cap is full");
}

BOOST_AUTO_TEST_CASE(sim_ttl_expiry_boundary) {
  LOCK(::cs_main);
  Mempool m(1u << 20, &AllLive, std::chrono::seconds{10}, nullptr, &AlwaysVerify);
  const SpecieTransaction a = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
  Word id_a{};
  specie::tx::Txid(a, 3u, 0, id_a);
  SetMockTime(std::chrono::seconds{5000});
  BOOST_REQUIRE(m.Accept(a) == AcceptResult::ACCEPTED);
  SetMockTime(std::chrono::seconds{5010});
  BOOST_REQUIRE(m.Accept(SimTx({SimCoin(2, 50'000'000)}, 200, 2)) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(m.Exists(id_a), "an entry exactly as old as the expiry is kept");
  SetMockTime(std::chrono::seconds{5011});
  BOOST_REQUIRE(m.Accept(SimTx({SimCoin(3, 50'000'000)}, 200, 3)) == AcceptResult::ACCEPTED);
  BOOST_CHECK_MESSAGE(!m.Exists(id_a), "one second later it has expired");
  BOOST_CHECK_EQUAL(m.Size(), 2u);
  SetMockTime(std::chrono::seconds{0});
}

BOOST_AUTO_TEST_CASE(sim_amount_and_fee_bounds_map_to_their_verdicts) {
  LOCK(::cs_main);
  Mempool m = MakeSimPool(1u << 20);
  {
    SpecieTransaction t = SimTx({SimCoin(1, 50'000'000)}, 200, 1);
    t.inputs[0].amount = specie::tx::A_MAX + 1;
    BOOST_CHECK(m.Accept(t) == AcceptResult::REJECT_CONSERVATION);
  }
  {
    SpecieTransaction t = SimTx({SimCoin(2, 50'000'000)}, 200, 2);
    t.outputs[0].amount = specie::tx::A_MAX + 1;
    BOOST_CHECK(m.Accept(t) == AcceptResult::REJECT_CONSERVATION);
  }
  {
    SpecieTransaction t = SimTx({SimCoin(3, 50'000'000)}, 200, 3);
    t.fee_max = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS) - 1;
    BOOST_CHECK(m.Accept(t) == AcceptResult::REJECT_FEE);
  }
  {
    SpecieTransaction t = SimTx({SimCoin(4, 50'000'000)}, 200, 4);
    t.inputs.push_back(t.inputs[0]);
    t.outputs[0].amount = 50'000'000;
    BOOST_CHECK_MESSAGE(m.Accept(t) == AcceptResult::REJECT_MEMBERSHIP,
                        "two equal inputs against one live instance -> REJECT_MEMBERSHIP");
  }
  BOOST_CHECK_EQUAL(m.Size(), 0u);
}

BOOST_AUTO_TEST_SUITE_END()
