// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of CoinState, the ICoinState adapter over the index-keyed state engine.
// leveldb is confined to this translation unit; the public header hides it behind a PIMPL.
// The durable path uses the incremental indexed state (commit cost proportional to the block
// delta, O(1) spend, sub-linear reopen); the in-memory path uses the plain ledger state.
// Placed apply, revert and roll-forward parse the recorded slots and delegate create/spend
// to the vendored engine, so the node holds no state-transition rules of its own.

#include <ledger/coin_state.hpp>

#define SPECIE_HAVE_LEVELDB 1
#include <consensus/indexed_engine_inc.hpp>
#include <consensus/indexed_ledger.hpp>
#include <consensus/koalabear.hpp>
#include <ledger/ledger_journal.hpp>
#include <consensus/genesis_roots.h>

#include <storage/crash_inject.hpp>

#include <cstdint>
#include <cstring>
#include <memory>
#include <system_error>
#include <vector>

#include <ledger/word_codec.h>

namespace fs = std::filesystem;

namespace specie::ledger {

namespace {
using specie_core::W12;
using specie_core::LedgerReject;
using specie_core::PlacedLedgerBlock;
using specie_core::PlacedJournal;
using specie_core::AllocJournal;

static_assert(static_cast<int>(specie_core::AllocPrim::SetH) == 0, "AllocPrim::Kind tag drift: SetH != 0");
static_assert(static_cast<int>(specie_core::AllocPrim::FreeIns) == 1, "AllocPrim::Kind tag drift: FreeIns != 1");
static_assert(static_cast<int>(specie_core::AllocPrim::FreeErase) == 2, "AllocPrim::Kind tag drift: FreeErase != 2");
static_assert(static_cast<int>(specie_core::AllocPrim::HoleIns) == 3, "AllocPrim::Kind tag drift: HoleIns != 3");
static_assert(static_cast<int>(specie_core::AllocPrim::HoleErase) == 4, "AllocPrim::Kind tag drift: HoleErase != 4");
static_assert(static_cast<int>(specie_core::AllocPrim::PendIns) == 5, "AllocPrim::Kind tag drift: PendIns != 5");
static_assert(static_cast<int>(specie_core::AllocPrim::PendErase) == 6, "AllocPrim::Kind tag drift: PendErase != 6");

inline W12 RdW12(const uint8_t* p) {
  return specie::ledger::WordFromBytes(p);
}
inline Word W12ToWord(const W12& c) {
  return specie::ledger::WordToBytes(c);
}

inline void FillAllocSnapshot(const specie_core::LedgerAllocator& a, ICoinState::AllocatorSnapshot& out) {
  out.h = a.h;
  out.free.assign(a.free.begin(), a.free.end());
  out.pending.assign(a.pending.begin(), a.pending.end());
  out.holes.clear();
  for (const auto& [s, e] : a.holes)
    out.holes.emplace_back(s, e);
}

inline bool PlacedJournalEq(const std::vector<PlacedJournal>& a, const std::vector<PlacedJournal>& b) {
  if (a.size() != b.size())
    return false;
  for (size_t i = 0; i < a.size(); ++i) {
    if (a[i].ev != b[i].ev || a[i].index != b[i].index || a[i].commitment != b[i].commitment)
      return false;
  }
  return true;
}
inline bool AllocJournalEq(const AllocJournal& a, const AllocJournal& b) {
  if (a.size() != b.size())
    return false;
  for (size_t i = 0; i < a.size(); ++i) {
    if (a[i].kind != b[i].kind || a[i].a != b[i].a || a[i].b != b[i].b)
      return false;
  }
  return true;
}

struct ILedgerEngine {
  virtual ~ILedgerEngine() = default;
  [[nodiscard]] virtual W12 root() const = 0;
  [[nodiscard]] virtual bool contains(const W12& c) const = 0;
  [[nodiscard]] virtual bool live_slots(const W12& c, std::vector<uint64_t>& out) const {
    (void)c;
    out.clear();
    return false;
  }
  [[nodiscard]] virtual bool prove(const W12& c, MembershipProof& out) const {
    (void)c;
    (void)out;
    return false;
  }
  [[nodiscard]] virtual bool prove_index(uint64_t index, MembershipProof& out) const {
    (void)index;
    (void)out;
    return false;
  }
  [[nodiscard]] virtual bool peek_creates(size_t n, std::vector<uint64_t>& out) const {
    (void)n;
    out.clear();
    return false;
  }
  [[nodiscard]] virtual bool alloc_snapshot(ICoinState::AllocatorSnapshot& out) const {
    (void)out;
    return false;
  }
  virtual void commit() = 0;
  virtual bool reopen() = 0;
  [[nodiscard]] virtual ICoinState::Consistency check(bool deep) = 0;

  virtual LedgerReject apply_placed(const PlacedLedgerBlock& b,
                                    std::vector<PlacedJournal>& journal,
                                    AllocJournal& aj) = 0;
  virtual void revert_placed(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) = 0;
  [[nodiscard]] virtual bool uses_alloc_journal() const = 0;
  [[nodiscard]] virtual bool validate_placed_undo(const std::vector<PlacedJournal>& journal,
                                                  const AllocJournal& aj) = 0;
  virtual LedgerReject forward_placed(const std::vector<PlacedJournal>& journal,
                                      std::vector<PlacedJournal>& out_journal,
                                      AllocJournal& out_aj) = 0;
  virtual void poison_io(const std::string& reason) = 0;
};

inline ICoinState::Consistency MapConsistency(specie_core::IncIndexedState::Consistency c) {
  using S = specie_core::IncIndexedState::Consistency;
  switch (c) {
  case S::Ok:
    return ICoinState::Consistency::Ok;
  case S::MissingHighWater:
    return ICoinState::Consistency::MissingHighWater;
  case S::FreeIndexOutOfRange:
    return ICoinState::Consistency::FreeIndexOutOfRange;
  case S::MapCountMismatch:
    return ICoinState::Consistency::MapCountMismatch;
  case S::TreeLeafMismatch:
    return ICoinState::Consistency::TreeLeafMismatch;
  case S::BadNodeHash:
    return ICoinState::Consistency::BadNodeHash;
  case S::MapTreeMismatch:
    return ICoinState::Consistency::MapTreeMismatch;
  case S::HoleSetNotCanonical:
    return ICoinState::Consistency::HoleSetNotCanonical;
  case S::LiveSlotMarkedEmpty:
    return ICoinState::Consistency::LiveSlotMarkedEmpty;
  }
  return ICoinState::Consistency::BadNodeHash;
}

struct IncImpl final : ILedgerEngine {
  specie_core::IncIndexedState st;
  explicit IncImpl(int depth) : st(depth) {}
  [[nodiscard]] W12 root() const override { return st.root(); }
  [[nodiscard]] bool contains(const W12& c) const override { return st.lookup(c).has_value(); }
  [[nodiscard]] bool live_slots(const W12& c, std::vector<uint64_t>& out) const override {
    out = st.set_load(c);
    return !out.empty();
  }

  [[nodiscard]] bool prove(const W12& c, MembershipProof& out) const override {
    auto oi = st.lookup(c);
    if (!oi) {
      out.present = false;
      return false;
    }
    const auto& tree = st.tree;
    const int depth = tree.depth;
    out.present = true;
    out.index = *oi;
    out.siblings.assign(depth, Word{});
    for (int l = 0; l < depth; ++l)
      out.siblings[l] = W12ToWord(tree.zero[l]);
    const W12 k = specie_core::idx_w8(out.index);
    auto rootid = tree.store.root();
    if (!rootid) {
      out.present = false;
      out.corrupt = true;
      return false;
    }
    specie_core::NodeId cur = *rootid;
    bool found = false;
    while (true) {
      const specie_core::NodeRec n = tree.g(cur);
      const int H = n.height;
      const int dd = tree.first_diff_bit(k, n.key);
      if (dd >= H)
        break;
      if (n.leaf) {
        out.leaf = W12ToWord(n.hash);
        if (out.leaf != W12ToWord(c)) {
          std::fprintf(stderr,
                       "IncImpl::prove: aux map/tree MISMATCH — the commitment maps to index %llu "
                       "whose leaf is a DIFFERENT commitment (local corruption); refusing to serve "
                       "a wrong membership proof.\n",
                       static_cast<unsigned long long>(out.index));
          out.present = false;
          out.corrupt = true;
          out.siblings.clear();
          return false;
        }
        found = true;
        break;
      }
      const bool kside = specie_core::get_bit(k, H - 1);
      const specie_core::NodeId kchild = kside ? *n.hi : *n.lo;
      const specie_core::NodeId sibchild = kside ? *n.lo : *n.hi;
      out.siblings[H - 1] = W12ToWord(tree.extend(tree.g(sibchild), H - 1));
      cur = kchild;
    }
    if (!found) {
      out.present = false;
      out.corrupt = true;
      return false;
    }
    return true;
  }

  [[nodiscard]] bool prove_index(uint64_t index, MembershipProof& out) const override {
    st.tree.store.guard();
    const auto& tree = st.tree;
    const int depth = tree.depth;
    out.index = index;
    out.siblings.assign(depth, Word{});
    for (int l = 0; l < depth; ++l)
      out.siblings[l] = W12ToWord(tree.zero[l]);
    out.leaf = W12ToWord(tree.zero[0]);
    const W12 k = specie_core::idx_w8(index);
    auto rootid = tree.store.root();
    if (!rootid) {
      out.present = false;
      return false;
    }

    specie_core::NodeId cur = *rootid;
    while (true) {
      const specie_core::NodeRec n = tree.g(cur);
      const int H = n.height;
      const int dd = tree.first_diff_bit(k, n.key);
      if (dd >= H) {
        out.siblings[dd] = W12ToWord(tree.extend(n, dd));
        out.present = false;
        return false;
      }
      if (n.leaf) {
        out.present = true;
        out.leaf = W12ToWord(n.hash);
        return true;
      }
      const bool kside = specie_core::get_bit(k, H - 1);
      const specie_core::NodeId kchild = kside ? *n.hi : *n.lo;
      const specie_core::NodeId sibchild = kside ? *n.lo : *n.hi;
      out.siblings[H - 1] = W12ToWord(tree.extend(tree.g(sibchild), H - 1));
      cur = kchild;
    }
  }

  [[nodiscard]] bool peek_creates(size_t n, std::vector<uint64_t>& out) const override {
    st.tree.store.guard();
    specie_core::LedgerAllocator scratch = st.alloc;
    out.clear();
    for (size_t i = 0; i < n; ++i) {
      uint64_t idx;
      bool fresh;
      if (!scratch.allocate(idx, fresh)) {
        out.clear();
        return false;
      }
      out.push_back(idx);
    }
    return true;
  }
  [[nodiscard]] bool alloc_snapshot(ICoinState::AllocatorSnapshot& out) const override {
    st.tree.store.guard();
    FillAllocSnapshot(st.alloc, out);
    return true;
  }

  void commit() override { st.commit(); }
  bool reopen() override { return st.reopen(); }
  [[nodiscard]] ICoinState::Consistency check(bool deep) override {
    return MapConsistency(deep ? st.check_consistency_full() : st.check_consistency());
  }

  LedgerReject apply_placed(const PlacedLedgerBlock& b,
                            std::vector<PlacedJournal>& journal,
                            AllocJournal& aj) override {
    return st.apply_block_placed(b, journal, aj);
  }
  void revert_placed(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) override {
    st.revert_placed(journal, aj);
  }
  [[nodiscard]] bool uses_alloc_journal() const override { return true; }
  [[nodiscard]] bool validate_placed_undo(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) override {
    return st.validate_placed_undo(journal, aj);
  }
  LedgerReject forward_placed(const std::vector<PlacedJournal>& journal,
                              std::vector<PlacedJournal>& out_journal,
                              AllocJournal& out_aj) override {
    out_journal.clear();
    out_aj.clear();
    std::set<uint64_t> consumed, created;
    for (const auto& e : journal) {
      const LedgerReject r = (e.ev == PlacedJournal::Created)
                                 ? st.create_at_placed(e.commitment, e.index, consumed, created, out_journal, out_aj)
                                 : st.spend_at_placed(e.commitment, e.index, consumed, created, out_journal, out_aj);
      if (r != LedgerReject::Ok)
        return r;
    }
    st.finish_block(out_aj);
    return LedgerReject::Ok;
  }
  void poison_io(const std::string& reason) override {
    st.tree.store.backend.poison(specie_core::EnginePoisoned::Cause::Io, reason);
  }
};

struct MemImpl final : ILedgerEngine {
  specie_core::LedgerState st;
  bool poisoned{false};
  std::string poison_cause;
  explicit MemImpl(int depth) : st(depth) {}
  void check_poison() const {
    if (poisoned)
      throw specie_core::EnginePoisoned(specie_core::EnginePoisoned::Cause::Io, poison_cause);
  }
  [[nodiscard]] W12 root() const override {
    check_poison();
    return st.root();
  }
  [[nodiscard]] bool contains(const W12& c) const override {
    check_poison();
    return st.map.count(c) != 0;
  }
  [[nodiscard]] bool live_slots(const W12& c, std::vector<uint64_t>& out) const override {
    check_poison();
    out.clear();
    auto it = st.map.find(c);
    if (it == st.map.end() || it->second.empty())
      return false;
    out.assign(it->second.begin(), it->second.end());
    return true;
  }
  [[nodiscard]] bool peek_creates(size_t n, std::vector<uint64_t>& out) const override {
    specie_core::LedgerAllocator scratch = st.alloc;
    out.clear();
    for (size_t i = 0; i < n; ++i) {
      uint64_t idx;
      bool fresh;
      if (!scratch.allocate(idx, fresh)) {
        out.clear();
        return false;
      }
      out.push_back(idx);
    }
    return true;
  }
  [[nodiscard]] bool alloc_snapshot(ICoinState::AllocatorSnapshot& out) const override {
    FillAllocSnapshot(st.alloc, out);
    return true;
  }
  void commit() override {
    check_poison();
    st.commit();
  }
  bool reopen() override {
    poisoned = false;
    poison_cause.clear();
    return true;
  }
  [[nodiscard]] ICoinState::Consistency check(bool) override { return ICoinState::Consistency::Ok; }

  LedgerReject apply_placed(const PlacedLedgerBlock& b,
                            std::vector<PlacedJournal>& journal,
                            AllocJournal& aj) override {
    check_poison();
    aj.clear();
    return specie_core::ledger_apply_block_placed(st, b, journal);
  }
  void revert_placed(const std::vector<PlacedJournal>& journal, const AllocJournal&) override {
    check_poison();
    specie_core::ledger_revert_placed(st, journal);
  }
  [[nodiscard]] bool uses_alloc_journal() const override { return false; }
  [[nodiscard]] bool validate_placed_undo(const std::vector<PlacedJournal>&, const AllocJournal&) override {
    check_poison();
    return true;
  }
  LedgerReject forward_placed(const std::vector<PlacedJournal>& journal,
                              std::vector<PlacedJournal>& out_journal,
                              AllocJournal& out_aj) override {
    check_poison();
    out_journal.clear();
    out_aj.clear();
    std::set<uint64_t> consumed, created;
    for (const auto& e : journal) {
      const LedgerReject r =
          (e.ev == PlacedJournal::Created)
              ? specie_core::placed_detail::create_at(st, e.commitment, e.index, consumed, created, out_journal)
              : specie_core::placed_detail::spend_at(st, e.commitment, e.index, consumed, created, out_journal);
      if (r != LedgerReject::Ok)
        return r;
    }
    st.alloc.commit_frees();
    return LedgerReject::Ok;
  }
  void poison_io(const std::string& reason) override {
    poisoned = true;
    poison_cause = reason;
  }
};
}

struct CoinState::Impl {
  std::unique_ptr<ILedgerEngine> engine;
  bool durable = false;
  Word persisted_root{};
  bool recovery_failed = false;
  fs::path dir;
  int depth = 0;
  leveldb::Env* env = nullptr;
#ifdef SPECIE_TEST_SEAMS
  bool test_fail_next_apply_bad_alloc = false;
#endif
};

namespace {
CoinStateStatus StorageFaultStatus(const specie_core::StorageError& e) {
  return dynamic_cast<const specie_core::LdbCorruptError*>(&e) ? CoinStateStatus::CORRUPT : CoinStateStatus::IO_ERROR;
}

}

void CoinState::OpenDurableInto(CoinState::Impl& impl, const fs::path& dir, int depth, leveldb::Env* env) {
  std::error_code ec;
  fs::create_directories(dir, ec);
  auto inc = std::make_unique<IncImpl>(depth);
  bool had_meta = false, poisoned = false;
  try {
    inc->st.open(dir.string(), env);
    had_meta = inc->st.reopen();
  } catch (const std::exception& e) {
    poisoned = true;
    std::fprintf(stderr,
                 "CoinState: open()/reopen() threw (%s) — failed open or corrupt/torn durable metadata; "
                 "refusing to expose the engine. Rebuild: delete the derived stores and resync.\n",
                 e.what());
  }
  impl.durable = true;
  impl.dir = dir;
  impl.depth = depth;
  impl.env = env;
  impl.engine = std::move(inc);
  if (poisoned) {
    impl.recovery_failed = true;
    return;
  }
  impl.persisted_root = W12ToWord(impl.engine->root());
  if (!had_meta) {
    const auto rgen = specie::consensus::RGenesisStateRootBytes();
    const bool empty_tree = std::memcmp(impl.persisted_root.data(), rgen.data(), 48) == 0;
    impl.recovery_failed = !empty_tree;
    if (!empty_tree)
      std::fprintf(stderr,
                   "CoinState: reopen() FAILED on a NONEMPTY tree (torn/malformed durable metadata) — "
                   "the allocator could not be recovered; refusing to expose. Rebuild: resync.\n");
    else
      std::fprintf(stderr,
                   "CoinState: reopen() reported NO durable metadata on an EMPTY tree (fresh datadir "
                   "or an I/O read error) — the startup consistency/recovery check decides fresh vs torn.\n");
  } else {
    impl.recovery_failed = false;
  }
}

CoinState::CoinState(int depth) : m_impl(std::make_unique<Impl>()) {
  m_impl->durable = false;
  m_impl->engine = std::make_unique<MemImpl>(depth);
  m_impl->persisted_root = W12ToWord(m_impl->engine->root());
}

CoinState::CoinState(fs::path dir, int depth) : m_impl(std::make_unique<Impl>()) {
  OpenDurableInto(*m_impl, dir, depth, nullptr);
}

CoinState::CoinState(fs::path dir, int depth, leveldb::Env* env) : m_impl(std::make_unique<Impl>()) {
  OpenDurableInto(*m_impl, dir, depth, env);
}

CoinState::~CoinState() = default;

CoinStateStatus CoinState::ApplyPlaced(const PlacedBlock& b, Word& out_root, std::vector<uint8_t>& out_record) {
  PlacedLedgerBlock pb;
  pb.coinbase_matured.reserve(b.coinbase_matured.size());
  for (const auto& [w, i] : b.coinbase_matured)
    pb.coinbase_matured.push_back({RdW12(w.data()), i});
  pb.txs.resize(b.txs.size());
  for (size_t t = 0; t < b.txs.size(); ++t) {
    for (const auto& [w, i] : b.txs[t].inputs)
      pb.txs[t].inputs.push_back({RdW12(w.data()), i});
    for (const auto& [w, i] : b.txs[t].outputs)
      pb.txs[t].outputs.push_back({RdW12(w.data()), i});
  }
  std::vector<PlacedJournal> journal;
  AllocJournal aj;
  try {
#ifdef SPECIE_TEST_SEAMS
    if (m_impl->test_fail_next_apply_bad_alloc) {
      m_impl->test_fail_next_apply_bad_alloc = false;
      throw std::bad_alloc();
    }
#endif
    const LedgerReject r = m_impl->engine->apply_placed(pb, journal, aj);
    if (r != LedgerReject::Ok)
      return CoinStateStatus::REJECTED;
    out_root = W12ToWord(m_impl->engine->root());
    out_record = specie::ledger::CombinePlacedRecord(specie::ledger::EncodePlacedJournal(journal),
                                                     specie_core::alloc_journal_encode(aj));
    return CoinStateStatus::OK;
  } catch (const specie_core::StorageError& e) {
    return StorageFaultStatus(e);
  } catch (const std::exception& e) {
    m_impl->engine->poison_io(std::string("ApplyPlaced unexpected exception: ") + e.what());
    return CoinStateStatus::IO_ERROR;
  } catch (...) {
    m_impl->engine->poison_io("ApplyPlaced unexpected unknown exception");
    return CoinStateStatus::IO_ERROR;
  }
}

CoinStateStatus CoinState::RevertPlaced(std::span<const uint8_t> record, Word& out_root) {
  std::vector<uint8_t> pj_bytes, aj_bytes;
  if (!specie::ledger::SplitPlacedRecord(record, pj_bytes, aj_bytes))
    return CoinStateStatus::MALFORMED;
  auto journal = specie::ledger::DecodePlacedJournal(pj_bytes);
  AllocJournal aj;
  if (!journal || !specie_core::alloc_journal_decode(aj_bytes, aj))
    return CoinStateStatus::MALFORMED;
  if (m_impl->engine->uses_alloc_journal()) {
    bool ok = false;
    try {
      ok = m_impl->engine->validate_placed_undo(*journal, aj);
    } catch (const specie_core::StorageError& e) {
      return StorageFaultStatus(e);
    } catch (const std::exception&) {
      return CoinStateStatus::CORRUPT;
    }
    if (!ok)
      return CoinStateStatus::MALFORMED;
  }
  try {
    m_impl->engine->revert_placed(*journal, aj);
    out_root = W12ToWord(m_impl->engine->root());
    return CoinStateStatus::OK;
  } catch (const specie_core::StorageError& e) {
    return StorageFaultStatus(e);
  } catch (const std::exception& e) {
    m_impl->engine->poison_io(std::string("RevertPlaced unexpected exception: ") + e.what());
    return CoinStateStatus::IO_ERROR;
  } catch (...) {
    m_impl->engine->poison_io("RevertPlaced unexpected unknown exception");
    return CoinStateStatus::IO_ERROR;
  }
}

CoinStateStatus CoinState::ApplyPlacedRecordForward(std::span<const uint8_t> record, Word& out_root) {
  std::vector<uint8_t> pj_bytes, aj_bytes;
  if (!specie::ledger::SplitPlacedRecord(record, pj_bytes, aj_bytes))
    return CoinStateStatus::MALFORMED;
  auto journal = specie::ledger::DecodePlacedJournal(pj_bytes);
  AllocJournal aj;
  if (!journal || !specie_core::alloc_journal_decode(aj_bytes, aj))
    return CoinStateStatus::MALFORMED;
  for (const specie_core::PlacedJournal& e : *journal)
    for (int i = 0; i < 12; ++i)
      if (e.commitment[i] >= specie_core::KB::P)
        return CoinStateStatus::CORRUPT;
  std::vector<PlacedJournal> pj2;
  AllocJournal aj2;
  try {
    const LedgerReject r = m_impl->engine->forward_placed(*journal, pj2, aj2);
    if (r != LedgerReject::Ok)
      return CoinStateStatus::CORRUPT;
    if (!PlacedJournalEq(pj2, *journal) || !AllocJournalEq(aj2, aj))
      return CoinStateStatus::CORRUPT;
    out_root = W12ToWord(m_impl->engine->root());
    return CoinStateStatus::OK;
  } catch (const specie_core::StorageError& e) {
    return StorageFaultStatus(e);
  } catch (const std::exception& e) {
    m_impl->engine->poison_io(std::string("ApplyPlacedRecordForward unexpected exception: ") + e.what());
    return CoinStateStatus::IO_ERROR;
  } catch (...) {
    m_impl->engine->poison_io("ApplyPlacedRecordForward unexpected unknown exception");
    return CoinStateStatus::IO_ERROR;
  }
}

bool CoinState::Contains(const uint8_t* commitment48) const {
  return m_impl->engine->contains(RdW12(commitment48));
}

bool CoinState::LiveSlots(const uint8_t* commitment48, std::vector<uint64_t>& out) const {
  return m_impl->engine->live_slots(RdW12(commitment48), out);
}

bool CoinState::Prove(const uint8_t* commitment48, MembershipProof& out) const {
  return m_impl->engine->prove(RdW12(commitment48), out);
}

bool CoinState::ProveIndex(uint64_t index, MembershipProof& out) const {
  return m_impl->engine->prove_index(index, out);
}

bool CoinState::PeekCreates(size_t n, std::vector<uint64_t>& out) const {
  return m_impl->engine->peek_creates(n, out);
}

Word CoinState::Root() const {
  return W12ToWord(m_impl->engine->root());
}

Word CoinState::PersistedRoot() const {
  return m_impl->persisted_root;
}

bool CoinState::IsDurable() const {
  return m_impl->durable;
}

#ifdef SPECIE_TEST_SEAMS
void CoinState::TestFailNextApplyWithBadAlloc(bool enable) {
  m_impl->test_fail_next_apply_bad_alloc = enable;
}
#endif

CoinStateStatus CoinState::Checkpoint() {
  specie::storage::MaybeKill("engine_commit_pre");
  try {
    m_impl->engine->commit();
  } catch (const specie_core::StorageError& e) {
    std::fprintf(stderr,
                 "CoinState::Checkpoint: durable commit THREW (%s) — engine poisoned, reporting %s\n",
                 e.what(),
                 StorageFaultStatus(e) == CoinStateStatus::CORRUPT ? "CORRUPT" : "IO_ERROR");
    return StorageFaultStatus(e);
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "CoinState::Checkpoint: durable commit THREW (%s) — reporting IO_ERROR (defense-in-depth)\n",
                 e.what());
    return CoinStateStatus::IO_ERROR;
  } catch (...) {
    std::fprintf(stderr,
                 "CoinState::Checkpoint: durable commit THREW (unknown) — reporting IO_ERROR (defense-in-depth)\n");
    return CoinStateStatus::IO_ERROR;
  }
  specie::storage::MaybeKill("engine_commit_post");
  m_impl->persisted_root = W12ToWord(m_impl->engine->root());
  return CoinStateStatus::OK;
}

ICoinState::Consistency CoinState::CheckConsistency(bool deep) {
  if (m_impl->recovery_failed)
    return Consistency::MissingHighWater;
  return m_impl->engine->check(deep);
}

bool CoinState::FailedOpen() const {
  return m_impl->recovery_failed;
}

bool CoinState::TestAllocatorSnapshot(AllocatorSnapshot& out) const {
  return m_impl->engine->alloc_snapshot(out);
}

bool CoinState::Reopen() {
  if (!m_impl->durable) {
    (void)m_impl->engine->reopen();
    m_impl->persisted_root = W12ToWord(m_impl->engine->root());
    m_impl->recovery_failed = false;
    return true;
  }
  m_impl->engine.reset();
  OpenDurableInto(*m_impl, m_impl->dir, m_impl->depth, m_impl->env);
  return !m_impl->recovery_failed;
}

}
