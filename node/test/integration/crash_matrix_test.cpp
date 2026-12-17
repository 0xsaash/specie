// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Crash-injection matrix: the acceptance gate for atomic block commit.
// It drives the real durable commit path (BlockCommit connect and disconnect over the real coin state
// and storage) and SIGKILLs the process at every labeled commit boundary. After restart, recovery must
// converge to one valid committed tip on one side of the boundary, never a torn state, and a later
// connect must succeed.
// The parent opens nothing (the coin state is a process-wide singleton and LevelDB holds a lock). For
// each scenario and kill point it forks three children on a fresh datadir: baseline (commit a chain),
// kill (one connect or disconnect with SPECIE_KILL_AT armed), verify (recover; check convergence,
// idempotence and the next operation).
// Built with -DSPECIE_CRASH_INJECT against the injection-enabled storage; the shipped node never

#include <chainstate/block_commit.hpp>
#include <chainstate/block_prescreen.hpp>
#include <chainstate/blake3_pow.hpp>
#include <chainstate/recovery.hpp>
#include <chainstate/state_recovery.hpp>
#include <ledger/i_coin_state.hpp>
#include <ledger/coin_state.hpp>
#include "../util/placed_record.hpp"
#include <tx/transaction.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/block_transition.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/fold/mock_release.hpp>
#include <consensus/consensus_constants.h>
#include <storage/block_db.hpp>
#include <consensus/genesis_roots.h>

#include <chain.h>
#include <chainstate/disk_index_codec.hpp>
#include <uint256.h>

#include <leveldb/env.h>
#include <leveldb/status.h>
#include <leveldb/slice.h>

#include <algorithm>
#include <array>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <filesystem>
#include <functional>
#include <utility>
#include <span>
#include <string>
#include <vector>

#include <atomic>
#include <memory>

#include <csignal>
#include <sys/wait.h>
#include <unistd.h>

using specie::chainstate::RecoveryResult;
namespace stdfs = std::filesystem;

namespace {
int g_fail = 0;

void Out(const char* fmt, ...) {
  char buf[512];
  va_list ap;
  va_start(ap, fmt);
  int n = std::vsnprintf(buf, sizeof buf, fmt, ap);
  va_end(ap);
  if (n > 0) {
    ssize_t w = ::write(STDOUT_FILENO, buf, std::min<size_t>(n, sizeof buf - 1));
    (void)w;
  }
}
void Check(bool c, const char* what) {
  Out("    [%s] %s\n", c ? "PASS" : "FAIL", what);
  if (!c)
    ++g_fail;
}

specie::ledger::ICoinState* g_engine = nullptr;
bool OpenEngine(const stdfs::path& dir) {
  const std::string ed = (dir / "coinstate").string();
  delete g_engine;
  g_engine = new specie::ledger::CoinState(ed);
  return true;
}

class FaultWritableFile : public leveldb::WritableFile {
  std::unique_ptr<leveldb::WritableFile> t_;
  std::atomic<bool>& fail_;

public:
  FaultWritableFile(leveldb::WritableFile* t, std::atomic<bool>& f) : t_(t), fail_(f) {}
  leveldb::Status Append(const leveldb::Slice& d) override {
    return fail_.load() ? leveldb::Status::IOError("injected write fault") : t_->Append(d);
  }
  leveldb::Status Flush() override {
    return fail_.load() ? leveldb::Status::IOError("injected flush fault") : t_->Flush();
  }
  leveldb::Status Sync() override {
    return fail_.load() ? leveldb::Status::IOError("injected sync fault") : t_->Sync();
  }
  leveldb::Status Close() override { return t_->Close(); }
  std::string GetName() const override { return t_->GetName(); }
};
class FaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> fail_{false};

public:
  FaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void ArmWriteFault(bool on) { fail_.store(on); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewWritableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewAppendableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_);
    return s;
  }
};

std::array<uint8_t, 48> Persisted() {
  const specie::ledger::Word r = g_engine->PersistedRoot();
  std::array<uint8_t, 48> a{};
  std::memcpy(a.data(), r.data(), 48);
  return a;
}
bool Eq(const std::array<uint8_t, 48>& a, const std::array<uint8_t, 48>& b) {
  return std::memcmp(a.data(), b.data(), 48) == 0;
}

std::array<uint8_t, 48> SaltKey(uint64_t height, uint32_t salt) {
  std::array<uint8_t, 48> key{};
  for (int i = 0; i < 8; ++i)
    key[i] = static_cast<uint8_t>((height >> (8 * i)) & 0xff);
  for (int i = 0; i < 4; ++i)
    key[8 + i] = static_cast<uint8_t>((salt >> (8 * i)) & 0xff);
  return key;
}

std::vector<uint8_t> CorpusEffects(uint64_t height, uint32_t salt) {
  std::vector<uint8_t> fx{1, 0, 0, 0, 0x00};
  const auto key = SaltKey(height, salt);
  fx.insert(fx.end(), key.begin(), key.end());
  return fx;
}

std::array<uint8_t, 48> PredictRoot(const std::vector<uint8_t>& fx) {
  specie::ledger::PlacedBlock pb;
  specie::testutil::PlacedBlockFromEffects(*g_engine, fx, pb);
  specie::ledger::Word applied{};
  std::vector<uint8_t> rec;
  g_engine->ApplyPlaced(pb, applied, rec);
  specie::ledger::Word back{};
  g_engine->RevertPlaced(rec, back);
  std::array<uint8_t, 48> a{};
  std::memcpy(a.data(), applied.data(), 48);
  return a;
}

bool BuildMaturedBody(uint64_t h,
                      uint32_t salt,
                      std::vector<uint8_t>& out_body,
                      std::vector<uint8_t>& out_effects,
                      std::array<uint8_t, 48>& out_root) {
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(h), specie::tx::Word{}});
  if (!specie::chainstate::AssignPlacement(bb, *g_engine, 1, h))
    return false;
  const auto key = SaltKey(h, salt);
  specie::tx::Word mc{};
  std::memcpy(mc.data(), key.data(), 48);
  const std::vector<specie::tx::Word> matured_cb{mc};
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps(matured_cb, bb, h, ops))
    return false;
  specie::chainstate::SerializeEffects(ops, out_effects);
  out_root = PredictRoot(out_effects);
  out_body = specie::tx::SerializeBlockBody(bb);
  return true;
}

bool BuildCoinbaseOnlyBody(uint64_t h,
                           std::vector<uint8_t>& out_body,
                           std::vector<uint8_t>& out_effects,
                           std::array<uint8_t, 48>& out_root) {
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(h), specie::tx::Word{}});
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, h, ops))
    return false;
  specie::chainstate::SerializeEffects(ops, out_effects);
  out_root = PredictRoot(out_effects);
  out_body = specie::tx::SerializeBlockBody(bb);
  return true;
}

CBlockHeader MkHeader(const uint256& prev, uint32_t t, const std::array<uint8_t, 48>& sroot) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot.SetNull();
  h.nTime = t;
  h.nBits = 0x207fffff;
  h.nNonce = 0;
  std::memcpy(h.stateRoot.data(), sroot.data(), 48);
  h.rulesVersion = 1;
  h.extraNonce = 0;
  return h;
}

specie::tx::Word HashWord(const uint256& h) {
  specie::tx::Word w{};
  std::memcpy(w.data(), h.data(), 32);
  return w;
}
uint64_t ExactFeeZero(const specie::tx::SpecieTransaction&) {
  return 0;
}

struct ChainSim {
  specie::chainstate::BodyStore& bodies;
  specie::storage::BlockDB& db;
  specie::chainstate::BlockCommit& commit;
  std::deque<CBlockIndex> spine;
  std::deque<uint256> hashes;
  specie::chainstate::BridgeState* bridge{nullptr};

  CBlockIndex* Tip() { return spine.empty() ? nullptr : &spine.back(); }

  CBlockIndex* Push(const CBlockHeader& h) {
    hashes.push_back(h.GetHash());
    spine.emplace_back(h);
    CBlockIndex* n = &spine.back();
    n->phashBlock = &hashes.back();
    return n;
  }

  void InitGenesis() {
    const auto rgen = specie::consensus::RGenesisStateRootBytes();
    CBlockHeader g = MkHeader(uint256(), 1000, rgen);
    CBlockIndex* gi = Push(g);
    gi->pprev = nullptr;
    gi->nHeight = 0;
    gi->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto e = EncodeDiskIndex(*gi);
    specie::storage::TipPointer tip;
    tip.height = 0;
    std::memcpy(tip.hash.data(), gi->GetBlockHash().data(), 32);
    std::memcpy(tip.root.data(), rgen.data(), 48);
    db.CommitConnect(std::span<const uint8_t>(gi->GetBlockHash().data(), 32),
                     std::span<const uint8_t>(e.data(), e.size()),
                     tip);
  }

  bool ConnectNext(uint32_t salt) {
    CBlockIndex* parent = Tip();
    const uint64_t h = static_cast<uint64_t>(parent->nHeight) + 1;
    std::vector<uint8_t> body, fx;
    std::array<uint8_t, 48> newroot{};
    if (!BuildMaturedBody(h, salt, body, fx, newroot))
      return false;
    CBlockHeader hdr = MkHeader(parent->GetBlockHash(), static_cast<uint32_t>(1000 + h), newroot);
    CBlockIndex* n = Push(hdr);
    n->pprev = parent;
    n->nHeight = static_cast<int>(h);
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto mk = [n](const FlatFilePos& pos) {
      n->nFile = pos.nFile;
      n->nDataPos = pos.nPos;
      n->nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(*n);
    };
    const auto r = commit.Connect(h,
                                  n->baseFee,
                                  std::span<const uint8_t>(n->GetBlockHash().data(), 32),
                                  std::span<const uint8_t>(n->stateRoot.data(), 48),
                                  std::span<const uint8_t>{},
                                  std::span<const uint8_t>{},
                                  mk,
                                  body,
                                  fx,
                                  {});
    if (r != specie::chainstate::CommitResult::OK) {
      spine.pop_back();
      return false;
    }
    if (bridge)
      bridge->Persist(h, std::span<const uint8_t>(n->GetBlockHash().data(), 32));
    return true;
  }

  bool ConnectCoinbaseOnly() {
    CBlockIndex* parent = Tip();
    const uint64_t h = static_cast<uint64_t>(parent->nHeight) + 1;
    std::vector<uint8_t> body, fx;
    std::array<uint8_t, 48> newroot{};
    if (!BuildCoinbaseOnlyBody(h, body, fx, newroot))
      return false;
    CBlockHeader hdr = MkHeader(parent->GetBlockHash(), static_cast<uint32_t>(1000 + h), newroot);
    CBlockIndex* n = Push(hdr);
    n->pprev = parent;
    n->nHeight = static_cast<int>(h);
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto mk = [n](const FlatFilePos& pos) {
      n->nFile = pos.nFile;
      n->nDataPos = pos.nPos;
      n->nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(*n);
    };
    const auto r = commit.Connect(h,
                                  n->baseFee,
                                  std::span<const uint8_t>(n->GetBlockHash().data(), 32),
                                  std::span<const uint8_t>(n->stateRoot.data(), 48),
                                  std::span<const uint8_t>{},
                                  std::span<const uint8_t>{},
                                  mk,
                                  body,
                                  fx,
                                  {});
    if (r != specie::chainstate::CommitResult::OK) {
      spine.pop_back();
      return false;
    }
    return true;
  }

  bool DisconnectTip() {
    CBlockIndex* tip = Tip();
    CBlockIndex* parent = tip->pprev;
    if (!parent)
      return false;
    const auto r = commit.Disconnect(static_cast<uint64_t>(tip->nHeight),
                                     std::span<const uint8_t>(tip->GetBlockHash().data(), 32),
                                     std::span<const uint8_t>(parent->GetBlockHash().data(), 32),
                                     std::span<const uint8_t>(parent->stateRoot.data(), 48));
    if (r != specie::chainstate::CommitResult::OK)
      return false;
    spine.pop_back();
    return true;
  }

  bool DisconnectToHeight(int target) {
    while (Tip() && Tip()->nHeight > target)
      if (!DisconnectTip())
        return false;
    return true;
  }
  bool ConnectBranch(uint32_t salt, int count) {
    for (int i = 0; i < count; ++i)
      if (!ConnectNext(salt))
        return false;
    return true;
  }

  bool ConnectPlainBridged(uint32_t salt) {
    CBlockIndex* parent = Tip();
    const uint64_t h = static_cast<uint64_t>(parent->nHeight) + 1;
    std::vector<uint8_t> body, fx;
    std::array<uint8_t, 48> newroot{};
    if (!BuildMaturedBody(h, salt, body, fx, newroot))
      return false;
    const specie::tx::Word bd{};
    const specie::tx::Word br = bridge->BridgeRoot(bd);
    CBlockHeader hdr = MkHeader(parent->GetBlockHash(), static_cast<uint32_t>(1000 + h), newroot);
    std::memcpy(hdr.bridgeRoot.data(), br.data(), 48);
    CBlockIndex* n = Push(hdr);
    n->pprev = parent;
    n->nHeight = static_cast<int>(h);
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto mk = [n](const FlatFilePos& pos) {
      n->nFile = pos.nFile;
      n->nDataPos = pos.nPos;
      n->nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(*n);
    };
    bridge->SnapshotFor(HashWord(n->GetBlockHash()));
    const auto r = commit.Connect(h,
                                  n->baseFee,
                                  std::span<const uint8_t>(n->GetBlockHash().data(), 32),
                                  std::span<const uint8_t>(n->stateRoot.data(), 48),
                                  std::span<const uint8_t>(br.data(), 48),
                                  std::span<const uint8_t>(bd.data(), 48),
                                  mk,
                                  body,
                                  fx,
                                  {});
    if (r != specie::chainstate::CommitResult::OK) {
      bridge->RemoveSnapshot(HashWord(n->GetBlockHash()));
      spine.pop_back();
      return false;
    }
    bridge->Persist(h, std::span<const uint8_t>(n->GetBlockHash().data(), 32));
    return true;
  }

  // Connects one block carrying the given releases, split into batches of the given sizes.
  bool ConnectReleaseBlock(const std::vector<specie::tx::BlockRelease>& rels,
                           const std::vector<uint32_t>& b_cnts,
                           std::vector<specie::consensus::ReleaseEffect>& out_effs) {
    CBlockIndex* parent = Tip();
    const uint64_t h = static_cast<uint64_t>(parent->nHeight) + 1;
    specie::tx::BlockBody bb;
    bb.releases = rels;
    for (const uint32_t n : b_cnts) {
      specie::tx::ReleaseWitness w;
      w.b_cnt = n;
      w.proof = {0xAB};
      w.vk = {0xCD};
      bb.witnesses.push_back(std::move(w));
    }
    bb.coinbase.push_back({specie::tx::Emission(h) + specie::chainstate::TotalReleaseFees(bb, h), specie::tx::Word{}});
    out_effs.assign(rels.size(), specie::consensus::ReleaseEffect{});
    for (size_t i = 0; i < rels.size(); ++i)
      if (specie::consensus::CheckRelease(rels[i], h, out_effs[i]) != specie::consensus::ReleaseGateError::Ok)
        return false;

    if (!specie::chainstate::AssignPlacement(bb, *g_engine, 0, h))
      return false;

    std::vector<specie::chainstate::TransitionOp> ops;
    if (!specie::chainstate::BuildBlockOps({}, bb, h, ops))
      return false;
    std::vector<uint8_t> effects;
    specie::chainstate::SerializeEffects(ops, effects);
    const auto newroot = PredictRoot(effects);
    const specie::tx::Word bd = specie::chainstate::ComputeBridgeOpDigest(ops);
    const auto projected = bridge->ProjectedRootFor(bb, ExactFeeZero, bd, h);
    if (!projected.has_value())
      return false;

    CBlockHeader hdr = MkHeader(parent->GetBlockHash(), static_cast<uint32_t>(1000 + h), newroot);
    std::memcpy(hdr.bridgeRoot.data(), projected->data(), 48);
    CBlockIndex* n = Push(hdr);
    n->pprev = parent;
    n->nHeight = static_cast<int>(h);
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    const auto mk = [n](const FlatFilePos& pos) {
      n->nFile = pos.nFile;
      n->nDataPos = pos.nPos;
      n->nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(*n);
    };
    bridge->SnapshotFor(HashWord(n->GetBlockHash()));
    const auto r = commit.Connect(h,
                                  n->baseFee,
                                  std::span<const uint8_t>(n->GetBlockHash().data(), 32),
                                  std::span<const uint8_t>(n->stateRoot.data(), 48),
                                  std::span<const uint8_t>(projected->data(), 48),
                                  std::span<const uint8_t>(bd.data(), 48),
                                  mk,
                                  body,
                                  effects,
                                  {});
    if (r != specie::chainstate::CommitResult::OK) {
      bridge->RemoveSnapshot(HashWord(n->GetBlockHash()));
      spine.pop_back();
      return false;
    }
    bridge->Persist(h, std::span<const uint8_t>(n->GetBlockHash().data(), 32));
    return true;
  }

  bool DisconnectTipBridged(const std::function<bool(CBlockIndex*)>& rebuild_to) {
    CBlockIndex* tip = Tip();
    CBlockIndex* parent = tip->pprev;
    if (!parent)
      return false;
    if (!bridge->RestoreTo(HashWord(tip->GetBlockHash()))) {
      if (!rebuild_to || !rebuild_to(parent))
        return false;
    }
    const auto r = commit.Disconnect(static_cast<uint64_t>(tip->nHeight),
                                     std::span<const uint8_t>(tip->GetBlockHash().data(), 32),
                                     std::span<const uint8_t>(parent->GetBlockHash().data(), 32),
                                     std::span<const uint8_t>(parent->stateRoot.data(), 48));
    if (r != specie::chainstate::CommitResult::OK)
      return false;
    bridge->Persist(static_cast<uint64_t>(parent->nHeight),
                    std::span<const uint8_t>(parent->GetBlockHash().data(), 32));
    spine.pop_back();
    return true;
  }

  bool DisconnectToHeightBridged(int target, const std::function<bool(CBlockIndex*)>& rebuild_to) {
    while (Tip() && Tip()->nHeight > target)
      if (!DisconnectTipBridged(rebuild_to))
        return false;
    return true;
  }
  bool ConnectBranchBridged(uint32_t salt, int count) {
    for (int i = 0; i < count; ++i)
      if (!ConnectPlainBridged(salt))
        return false;
    return true;
  }

  bool RebuildBridgeTo(CBlockIndex* target, const std::function<void(specie::chainstate::BridgeState&)>& reseed) {
    bridge->Reset();
    reseed(*bridge);
    if (!target || target->nHeight == 0)
      return true;
    std::vector<CBlockIndex*> chain;
    for (CBlockIndex* a = target; a && a->nHeight > 0; a = a->pprev)
      chain.push_back(a);
    std::reverse(chain.begin(), chain.end());
    specie::tx::Word target_bd{};
    for (CBlockIndex* idx : chain) {
      std::vector<uint8_t> e;
      if (!db.ReadIndex(std::span<const uint8_t>(idx->GetBlockHash().data(), 32), e))
        return false;
      ::CDiskBlockIndex d;
      if (!DecodeDiskIndex(e, d))
        return false;
      std::vector<uint8_t> raw;
      if (!bodies.ReadBody(FlatFilePos(d.nFile, d.nDataPos), raw))
        return false;
      specie::tx::BlockBody bb;
      if (!specie::tx::DeserializeBlockBody(raw, bb))
        return false;
      const uint64_t height = static_cast<uint64_t>(idx->nHeight);
      const auto fee_burned = specie::chainstate::BridgeState::BurnedFeeAt(idx->baseFee, height);
      bridge->SnapshotFor(HashWord(idx->GetBlockHash()), false);
      if (bridge->ApplyBlock(bb, fee_burned, height) != specie::chainstate::BridgeState::ApplyError::Ok)
        return false;
      std::vector<specie::chainstate::TransitionOp> bd_ops;
      if (specie::chainstate::BuildBlockOps({}, bb, height, bd_ops))
        target_bd = specie::chainstate::ComputeBridgeOpDigest(bd_ops);
    }
    const specie::tx::Word rebuilt = bridge->BridgeRoot(target_bd);
    if (std::memcmp(rebuilt.data(), target->bridgeRoot.data(), 48) != 0)
      return false;
    bridge->Persist(static_cast<uint64_t>(target->nHeight),
                    std::span<const uint8_t>(target->GetBlockHash().data(), 32));
    return true;
  }

  bool RebuildFromSubstrate() {
    spine.clear();
    specie::storage::TipPointer P;
    if (!db.ReadTip(P))
      return false;
    std::deque<std::pair<uint256, CBlockHeader>> chain;
    uint256 cur;
    std::memcpy(cur.data(), P.hash.data(), 32);
    while (true) {
      std::vector<uint8_t> e;
      if (!db.ReadIndex(std::span<const uint8_t>(cur.data(), 32), e))
        return false;
      ::CDiskBlockIndex d;
      if (!DecodeDiskIndex(e, d))
        return false;
      const CBlockHeader hh = HeaderFromDisk(d);
      chain.emplace_front(cur, hh);
      if (hh.hashPrevBlock.IsNull())
        break;
      cur = hh.hashPrevBlock;
    }
    int height = 0;
    for (auto& [hash, hh] : chain) {
      CBlockIndex* n = Push(hh);
      n->pprev = (spine.size() >= 2) ? &spine[spine.size() - 2] : nullptr;
      n->nHeight = height++;
    }
    return P.height == static_cast<uint64_t>(spine.back().nHeight);
  }
};

bool TipBodyReadable(specie::storage::BlockDB& db, specie::chainstate::BodyStore& bodies) {
  specie::storage::TipPointer P{};
  if (!db.ReadTip(P))
    return false;
  if (P.height == 0)
    return true;
  uint256 h;
  std::memcpy(h.data(), P.hash.data(), 32);
  std::vector<uint8_t> e;
  if (!db.ReadIndex(std::span<const uint8_t>(h.data(), 32), e))
    return false;
  ::CDiskBlockIndex d;
  if (!DecodeDiskIndex(e, d))
    return false;
  if (!(d.nStatus & BLOCK_HAVE_DATA))
    return false;
  std::vector<uint8_t> body;
  return bodies.ReadBody(FlatFilePos(d.nFile, d.nDataPos), body);
}

// Reads the committed chain (genesis first) from a closed datadir; empty if it cannot be walked.
// Opens the block db only for the duration of the call, so a later child can take the lock.
std::vector<uint256> ReadChain(const stdfs::path& dir) {
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  specie::storage::TipPointer P{};
  if (!db.ReadTip(P))
    return {};
  std::deque<uint256> chain;
  uint256 cur;
  std::memcpy(cur.data(), P.hash.data(), 32);
  while (true) {
    std::vector<uint8_t> e;
    if (!db.ReadIndex(std::span<const uint8_t>(cur.data(), 32), e))
      return {};
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(e, d))
      return {};
    chain.push_front(cur);
    const CBlockHeader hh = HeaderFromDisk(d);
    if (hh.hashPrevBlock.IsNull())
      break;
    cur = hh.hashPrevBlock;
  }
  if (chain.size() != P.height + 1)
    return {};
  return {chain.begin(), chain.end()};
}

// Every block on the spine is the block the reference chain has at that height.
// (ChainSim::hashes only grows; the spine is the live chain.)
bool SpineOnChain(const ChainSim& cs, const std::vector<uint256>& ref) {
  if (cs.spine.empty() || cs.spine.size() > ref.size())
    return false;
  for (size_t i = 0; i < cs.spine.size(); ++i)
    if (cs.spine[i].GetBlockHash() != ref[i] || cs.spine[i].nHeight != static_cast<int>(i))
      return false;
  return true;
}

// Every non-genesis block on the spine has a readable, decodable body behind its index entry.
bool AllSpineBodiesReadable(specie::storage::BlockDB& db, specie::chainstate::BodyStore& bodies, const ChainSim& cs) {
  for (size_t i = 1; i < cs.spine.size(); ++i) {
    std::vector<uint8_t> e;
    const uint256 h = cs.spine[i].GetBlockHash();
    if (!db.ReadIndex(std::span<const uint8_t>(h.data(), 32), e))
      return false;
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(e, d) || !(d.nStatus & BLOCK_HAVE_DATA))
      return false;
    std::vector<uint8_t> raw;
    if (!bodies.ReadBody(FlatFilePos(d.nFile, d.nDataPos), raw))
      return false;
    specie::tx::BlockBody bb;
    if (!specie::tx::DeserializeBlockBody(raw, bb))
      return false;
  }
  return true;
}

// The committed tip pointer agrees with the tip block's index entry (hash and header stateRoot).
bool TipMatchesIndex(const ChainSim& cs, const specie::storage::TipPointer& P) {
  if (cs.spine.empty())
    return false;
  const CBlockIndex& t = cs.spine.back();
  return std::memcmp(t.GetBlockHash().data(), P.hash.data(), 32) == 0 && t.nHeight == static_cast<int>(P.height) &&
         std::memcmp(t.stateRoot.data(), P.root.data(), 48) == 0;
}

bool HasPending(specie::storage::BlockDB& db) {
  uint64_t h = 0;
  std::array<uint8_t, 32> hh{};
  return db.ReadPendingConnect(h, hh);
}

const char* RecName(RecoveryResult r) {
  switch (r) {
  case RecoveryResult::FRESH:
    return "FRESH";
  case RecoveryResult::IN_SYNC:
    return "IN_SYNC";
  case RecoveryResult::REPAIRED_BEHIND:
    return "REPAIRED_BEHIND";
  case RecoveryResult::REPAIRED_AHEAD:
    return "REPAIRED_AHEAD";
  case RecoveryResult::LAST_RESORT:
    return "LAST_RESORT";
  }
  return "?";
}

void CheckRec(RecoveryResult got, RecoveryResult want) {
  char msg[160];
  std::snprintf(msg, sizeof msg, "recovery took the %s branch (got %s)", RecName(want), RecName(got));
  Check(got == want, msg);
}

int RunChild(const std::function<int()>& fn) {
  pid_t pid = fork();
  if (pid == 0) {
    int rc = fn();
    _exit(rc & 0xff);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  return status;
}
bool DiedBySigkill(int status) {
  return WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL;
}
int ExitCode(int status) {
  return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

int BuildBaseline(const stdfs::path& dir, int height) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();
  for (int h = 1; h <= height; ++h)
    if (!cs.ConnectNext(0))
      return 1;
  return 0;
}

int KillDuringConnect(const stdfs::path& dir, const char* point, uint64_t kill_bytes) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate())
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  if (kill_bytes != ~0ull) {
    char b[32];
    std::snprintf(b, sizeof b, "%llu", (unsigned long long)kill_bytes);
    setenv("SPECIE_KILL_AT_BYTES", b, 1);
  }
  cs.ConnectNext(0);
  return 7;
}

int KillDuringDisconnect(const stdfs::path& dir, const char* point) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate())
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  cs.DisconnectTip();
  return 7;
}

// After a crash: recovery takes exactly the expected branch, every store agrees on one committed tip
// that lies on the reference chain at the expected height, and the node keeps making progress.
// ref is the chain the crashed operation was moving along (pre side and post side share its prefix).
int VerifyRecovery(const stdfs::path& dir,
                   int expect_height,
                   RecoveryResult expect_rec,
                   const std::vector<uint256>& ref) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db)) {
    Check(false, "RepairBodyStore succeeded (refused ⇒ body store unsafe to continue on)");
    return g_fail;
  }
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  const auto rec = specie::chainstate::RecoverCoinState(*g_engine, db);
  CheckRec(rec, expect_rec);
  Check(!HasPending(db), "pending-connect marker cleared by the first recovery");

  specie::storage::TipPointer P{};
  Check(db.ReadTip(P), "committed tip readable");
  Check(static_cast<int>(P.height) == expect_height, "converged to the expected committed height");
  Check(Eq(Persisted(), P.root), "coin state root == committed tip root (snapshot invariant)");
  Check(TipBodyReadable(db, bodies), "committed tip's body reachable from its index entry (blk*.dat)");

  const auto root_before = Persisted();
  Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::IN_SYNC, "second recovery -> IN_SYNC");
  Check(Eq(Persisted(), root_before), "coin state root unchanged by the second pass");

  ChainSim cs{bodies, db, commit};
  Check(cs.RebuildFromSubstrate(), "spine rebuilt from substrate");
  Check(SpineOnChain(cs, ref), "every recovered block is the reference chain's block at its height");
  Check(TipMatchesIndex(cs, P), "tip pointer hash and root match the tip block's index entry and header");
  Check(AllSpineBodiesReadable(db, bodies, cs), "every committed block's body reads back and decodes");
  Check(cs.ConnectNext(1), "next connect after recovery succeeds");
  specie::storage::TipPointer P2{};
  Check(db.ReadTip(P2) && P2.height == P.height + 1, "tip advanced by one after the next connect");
  Check(Eq(Persisted(), P2.root) && TipMatchesIndex(cs, P2), "after the next connect the stores agree on its tip");
  Check(TipBodyReadable(db, bodies), "the next connect's body is reachable");
  return g_fail;
}

struct Pt {
  const char* point;
  int expect_height;
  uint64_t kill_bytes;
  RecoveryResult expect_rec;
};

// Commits the chain a builder produces in a scratch datadir and returns its hashes.
std::vector<uint256> GoldenChain(const char* tag, const std::function<int(const stdfs::path&)>& build) {
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-golden-") + tag);
  stdfs::remove_all(dir);
  std::vector<uint256> out;
  if (ExitCode(RunChild([&] { return build(dir); })) == 0)
    out = ReadChain(dir);
  stdfs::remove_all(dir);
  return out;
}

void RunConnect(const char* scenario, int baseline, const Pt& p) {
  Out("  %s @ %s (kill during connect of height %d):\n", scenario, p.point, baseline + 1);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-") + scenario + "-" + p.point);
  stdfs::remove_all(dir);
  // The connect under test is ConnectNext(0) on the baseline, which is what a baseline one longer commits.
  const auto ref = GoldenChain("connect", [&](const stdfs::path& d) { return BuildBaseline(d, baseline + 1); });
  Check(static_cast<int>(ref.size()) == baseline + 2, "reference chain built (baseline plus the connected block)");
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  Check(DiedBySigkill(RunChild([&] { return KillDuringConnect(dir, p.point, p.kill_bytes); })),
        "killed at the injected point");
  g_fail += ExitCode(RunChild([&] { return VerifyRecovery(dir, p.expect_height, p.expect_rec, ref); }));
  stdfs::remove_all(dir);
}

void RunDisconnect(const char* scenario, int baseline, const Pt& p) {
  Out("  %s @ %s (kill during disconnect of height %d):\n", scenario, p.point, baseline);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-") + scenario + "-" + p.point);
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  const auto ref = ReadChain(dir);
  Check(static_cast<int>(ref.size()) == baseline + 1, "baseline chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringDisconnect(dir, p.point); })), "killed at the injected point");
  g_fail += ExitCode(RunChild([&] { return VerifyRecovery(dir, p.expect_height, p.expect_rec, ref); }));
  stdfs::remove_all(dir);
}

int BuildBaselineNoopTip(const stdfs::path& dir, int height) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();
  for (int h = 1; h < height; ++h)
    if (!cs.ConnectNext(0))
      return 1;
  if (!cs.ConnectCoinbaseOnly())
    return 1;
  return 0;
}

int KillDuringConnectNoop(const stdfs::path& dir, const char* point, uint64_t kill_bytes) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate())
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  if (kill_bytes != ~0ull) {
    char b[32];
    std::snprintf(b, sizeof b, "%llu", (unsigned long long)kill_bytes);
    setenv("SPECIE_KILL_AT_BYTES", b, 1);
  }
  cs.ConnectCoinbaseOnly();
  return 7;
}

int CheckNoopCollisionReal(const stdfs::path& dir) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();
  Check(cs.ConnectNext(0), "A: a matured block connects (advances the S root)");
  const auto rootA = Persisted();
  const uint256 hashA = cs.Tip()->GetBlockHash();
  std::array<uint8_t, 48> srootA{};
  std::memcpy(srootA.data(), cs.Tip()->stateRoot.data(), 48);
  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  Check(std::memcmp(rootA.data(), rgen.data(), 48) != 0,
        "A actually moved the S root off genesis (non-vacuous baseline)");

  Check(cs.ConnectCoinbaseOnly(), "B: a coinbase-only block connects on A");
  const auto rootB = Persisted();
  std::array<uint8_t, 48> srootB{};
  std::memcpy(srootB.data(), cs.Tip()->stateRoot.data(), 48);
  Check(cs.Tip()->nHeight == 2, "B advanced the committed chain to height 2 (the chain is non-vacuous)");
  Check(cs.Tip()->GetBlockHash() != hashA, "B is a DISTINCT committed block, not A");
  Check(Eq(rootA, rootB), "coin-state root is UNCHANGED across B — the root collision is real");
  Check(Eq(srootA, srootB), "B's header stateRoot equals A's — the collision is committed into the header too");
  return g_fail;
}

int VerifyRecoveryNoop(const stdfs::path& dir, int expect_height, const std::vector<uint256>& ref) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db)) {
    Check(false, "RepairBodyStore succeeded");
    return g_fail;
  }
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  const auto rec = specie::chainstate::RecoverCoinState(*g_engine, db);
  Check(rec == RecoveryResult::IN_SYNC,
        "noop-root recovery takes the Re == P.root IN_SYNC branch (never a spurious +/-1 repair)");

  specie::storage::TipPointer P{};
  Check(db.ReadTip(P), "committed tip readable");
  Check(static_cast<int>(P.height) == expect_height, "converged to the expected committed height");
  Check(Eq(Persisted(), P.root), "coin state root == committed tip root (snapshot invariant)");
  Check(TipBodyReadable(db, bodies), "committed tip's body reachable from its index entry (blk*.dat)");

  uint64_t pc_h = 0;
  std::array<uint8_t, 32> pc_hash{};
  Check(!db.ReadPendingConnect(pc_h, pc_hash), "pending-connect marker cleared after recovery");

  const auto root_before = Persisted();
  if (!OpenEngine(dir)) {
    Check(false, "coin state reopens for the second restart");
    return g_fail;
  }
  Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::IN_SYNC,
        "second RESTART (reopened datadir) recovers IN_SYNC — idempotent across a real restart");
  Check(Eq(Persisted(), root_before), "coin state root unchanged across the restart");
  uint64_t pc_h2 = 0;
  std::array<uint8_t, 32> pc_hash2{};
  Check(!db.ReadPendingConnect(pc_h2, pc_hash2), "pending-connect marker still cleared after the restart");

  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  Check(cs.RebuildFromSubstrate(), "spine rebuilt from substrate");
  Check(SpineOnChain(cs, ref), "every recovered block is the reference chain's block at its height");
  Check(TipMatchesIndex(cs, P), "tip pointer hash and root match the tip block's index entry and header");
  Check(AllSpineBodiesReadable(db, bodies, cs), "every committed block's body reads back and decodes");
  Check(cs.ConnectNext(1), "next connect after recovery succeeds");
  specie::storage::TipPointer P2{};
  Check(db.ReadTip(P2) && P2.height == P.height + 1, "tip advanced by one after the next connect");
  Check(Eq(Persisted(), P2.root) && TipMatchesIndex(cs, P2), "after the next connect the stores agree on its tip");
  return g_fail;
}

void RunNoopCollisionReal() {
  Out("  reality: a coinbase-only block is a real committed advance over an unchanged coin-state root:\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-real";
  stdfs::remove_all(dir);
  g_fail += ExitCode(RunChild([&] { return CheckNoopCollisionReal(dir); }));
  stdfs::remove_all(dir);
}

void RunConnectNoop(const char* scenario, int baseline, const Pt& p) {
  Out("  %s @ %s (kill during connect of a COINBASE-ONLY noop-root block, height %d):\n",
      scenario,
      p.point,
      baseline + 1);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-") + scenario + "-" + p.point);
  stdfs::remove_all(dir);
  const auto ref = GoldenChain("noop", [&](const stdfs::path& d) { return BuildBaselineNoopTip(d, baseline + 1); });
  Check(static_cast<int>(ref.size()) == baseline + 2, "reference chain built (baseline plus the coinbase-only block)");
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  Check(DiedBySigkill(RunChild([&] { return KillDuringConnectNoop(dir, p.point, p.kill_bytes); })),
        "killed at the injected point");
  g_fail += ExitCode(RunChild([&] { return VerifyRecoveryNoop(dir, p.expect_height, ref); }));
  stdfs::remove_all(dir);
}

void RunDisconnectNoop(const char* scenario, int baseline, const Pt& p) {
  Out("  %s @ %s (kill during disconnect of a COINBASE-ONLY noop-root tip, height %d -> %d):\n",
      scenario,
      p.point,
      baseline + 1,
      baseline);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-") + scenario + "-" + p.point);
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildBaselineNoopTip(dir, baseline + 1); })) == 0, "baseline (noop tip) built");
  const auto ref = ReadChain(dir);
  Check(static_cast<int>(ref.size()) == baseline + 2, "baseline chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringDisconnect(dir, p.point); })), "killed at the injected point");
  g_fail += ExitCode(RunChild([&] { return VerifyRecoveryNoop(dir, p.expect_height, ref); }));
  stdfs::remove_all(dir);
}

int KillDuringReorg(const stdfs::path& dir, uint32_t b_salt, int b_len, const char* point, uint64_t kill_bytes) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate())
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  if (kill_bytes != ~0ull) {
    char b[32];
    std::snprintf(b, sizeof b, "%llu", (unsigned long long)kill_bytes);
    setenv("SPECIE_KILL_AT_BYTES", b, 1);
  }
  cs.DisconnectToHeight(0);
  cs.ConnectBranch(b_salt, b_len);
  return 7;
}

// The same reorg as KillDuringReorg, run to completion without a crash.
int BuildReorgGolden(const stdfs::path& dir, int a_len, uint32_t b_salt, int b_len) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();
  if (!cs.ConnectBranch(0, a_len) || !cs.DisconnectToHeight(0) || !cs.ConnectBranch(b_salt, b_len))
    return 1;
  return 0;
}

int VerifyReorgComplete(const stdfs::path& dir,
                        uint32_t b_salt,
                        int b_len,
                        int crash_height,
                        RecoveryResult crash_rec,
                        const std::vector<uint256>& crash_ref,
                        const std::vector<uint256>& golden_b) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db)) {
    Check(false, "RepairBodyStore succeeded (refused ⇒ body store unsafe to continue on)");
    return g_fail;
  }
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  CheckRec(specie::chainstate::RecoverCoinState(*g_engine, db), crash_rec);
  Check(!HasPending(db), "pending-connect marker cleared by recovery");
  specie::storage::TipPointer P{};
  Check(db.ReadTip(P) && Eq(Persisted(), P.root), "coin state root == committed tip root after recovery");
  Check(static_cast<int>(P.height) == crash_height, "crash left the tip at the expected height");

  ChainSim cs{bodies, db, commit};
  Check(cs.RebuildFromSubstrate(), "spine rebuilt from substrate");
  Check(SpineOnChain(cs, crash_ref), "every recovered block is on the side of the crash it should be");
  Check(TipMatchesIndex(cs, P), "tip pointer hash and root match the tip block's index entry and header");
  Check(AllSpineBodiesReadable(db, bodies, cs), "every committed block's body reads back and decodes");
  Check(cs.DisconnectToHeight(0), "disconnect to the fork point");
  Check(cs.ConnectBranch(b_salt, b_len), "re-drive the B-chain to completion");
  specie::storage::TipPointer P2{};
  Check(db.ReadTip(P2) && static_cast<int>(P2.height) == b_len, "reorg completed to the heavier B-tip height");
  Check(Eq(Persisted(), P2.root), "coin state root == final B-tip root");
  Check(TipBodyReadable(db, bodies), "committed B-tip body reachable from its index entry after completion");
  Check(SpineOnChain(cs, golden_b) && cs.spine.size() == golden_b.size(),
        "the completed chain is exactly the uncrashed reorg's B chain (hash identity)");
  Check(TipMatchesIndex(cs, P2), "B-tip pointer agrees with its index entry");
  return g_fail;
}

// crash_height/crash_rec: where the crash leaves the tip and which recovery branch repairs it.
// on_a: the crash landed in the disconnect phase (tip still on A), otherwise in the B connect phase.
void RunReorg(const char* scenario,
              int a_len,
              uint32_t b_salt,
              int b_len,
              const char* point,
              uint64_t kill_bytes,
              int crash_height,
              RecoveryResult crash_rec,
              bool on_a) {
  Out("  %s @ %s (kill mid-reorg A%d -> B%d):\n", scenario, point, a_len, b_len);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-") + scenario + "-" + point);
  stdfs::remove_all(dir);
  const auto golden_b =
      GoldenChain("reorg", [&](const stdfs::path& d) { return BuildReorgGolden(d, a_len, b_salt, b_len); });
  Check(static_cast<int>(golden_b.size()) == b_len + 1, "uncrashed reorg's B chain built");
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, a_len); })) == 0, "A-chain baseline built");
  const auto a_chain = ReadChain(dir);
  Check(static_cast<int>(a_chain.size()) == a_len + 1, "A chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringReorg(dir, b_salt, b_len, point, kill_bytes); })),
        "killed mid-reorg");
  const auto& crash_ref = on_a ? a_chain : golden_b;
  g_fail += ExitCode(
      RunChild([&] { return VerifyReorgComplete(dir, b_salt, b_len, crash_height, crash_rec, crash_ref, golden_b); }));
  stdfs::remove_all(dir);
}

int RecoverThenKill(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db))
    return 1;
  if (!OpenEngine(dir))
    return 1;
  setenv("SPECIE_KILL_AT", "recover_repaired", 1);
  specie::chainstate::RecoverCoinState(*g_engine, db);
  return 7;
}

void RunDoubleFault(int baseline) {
  Out("  @ c5_pre + recover_repaired (re-crash during recovery):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-double-fault";
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  const auto ref = ReadChain(dir);
  Check(static_cast<int>(ref.size()) == baseline + 1, "baseline chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringConnect(dir, "c5_pre", ~0ull); })),
        "fault 1: killed ahead-by-one");
  Check(DiedBySigkill(RunChild([&] { return RecoverThenKill(dir); })),
        "fault 2: killed mid-recovery (coin state repaired, PC not yet cleared)");
  g_fail += ExitCode(RunChild([&] { return VerifyRecovery(dir, baseline, RecoveryResult::IN_SYNC, ref); }));
  stdfs::remove_all(dir);
}

void RunDoubleFaultBehind(int baseline) {
  Out("  @ d4_pre + recover_repaired (re-crash during a BEHIND-by-one roll-forward recovery):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-double-fault-behind";
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  const auto ref = ReadChain(dir);
  Check(static_cast<int>(ref.size()) == baseline + 1, "baseline chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringDisconnect(dir, "d4_pre"); })),
        "fault 1: killed behind-by-one (disconnect pre-flip)");
  Check(DiedBySigkill(RunChild([&] { return RecoverThenKill(dir); })),
        "fault 2: killed mid-recovery on the BEHIND path (rolled forward, PC not yet cleared)");
  g_fail += ExitCode(RunChild([&] { return VerifyRecovery(dir, baseline, RecoveryResult::IN_SYNC, ref); }));
  stdfs::remove_all(dir);
}

int InProcessErrorPaths(const stdfs::path& dir) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();

  {
    std::vector<uint8_t> body, fx;
    std::array<uint8_t, 48> good{};
    Check(BuildMaturedBody(1, 0, body, fx, good), "build a row-O-acceptable matured block");
    auto bad = good;
    bad[0] ^= 0xff;
    CBlockHeader hdr = MkHeader(cs.Tip()->GetBlockHash(), 1001, bad);
    const uint256 nh = hdr.GetHash();
    CBlockIndex node(hdr);
    node.phashBlock = &nh;
    node.pprev = cs.Tip();
    node.nHeight = 1;
    node.nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto mk = [&node](const FlatFilePos& p) {
      node.nFile = p.nFile;
      node.nDataPos = p.nPos;
      node.nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(node);
    };
    const auto r = commit.Connect(1,
                                  node.baseFee,
                                  std::span<const uint8_t>(node.GetBlockHash().data(), 32),
                                  std::span<const uint8_t>(bad.data(), 48),
                                  std::span<const uint8_t>{},
                                  std::span<const uint8_t>{},
                                  mk,
                                  body,
                                  fx,
                                  {});
    Check(r == specie::chainstate::CommitResult::STATE_MISMATCH, "mismatched stateRoot -> STATE_MISMATCH");
    Check(Eq(Persisted(), rgen), "coin state not checkpointed (still at genesis root)");
    specie::storage::TipPointer P{};
    Check(db.ReadTip(P) && P.height == 0, "tip unchanged at genesis");
    Check(cs.ConnectNext(0), "a valid connect still succeeds (in-memory coin state cleanly reverted)");
  }

  {
    specie::storage::TipPointer tip{};
    db.ReadTip(tip);

    const std::string ed = (dir / "coinstate").string();
    FaultEnv fe;
    delete g_engine;
    g_engine = new specie::ledger::CoinState(ed, static_cast<int>(specie::consensus::TREE_DEPTH), &fe);
    specie::chainstate::BlockCommit commit_fault(bodies, db, *g_engine);

    const uint64_t h2 = 2;
    std::vector<uint8_t> body2, fx2;
    std::array<uint8_t, 48> root2{};
    if (!BuildMaturedBody(h2, 7, body2, fx2, root2)) {
      Check(false, "height-2 body built");
      return g_fail;
    }
    CBlockHeader hdr = MkHeader(cs.Tip()->GetBlockHash(), 1002, root2);
    const uint256 nh = hdr.GetHash();
    CBlockIndex node(hdr);
    node.phashBlock = &nh;
    node.pprev = cs.Tip();
    node.nHeight = 2;
    node.nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto mk = [&node](const FlatFilePos& p) {
      node.nFile = p.nFile;
      node.nDataPos = p.nPos;
      node.nStatus |= BLOCK_HAVE_DATA;
      return EncodeDiskIndex(node);
    };

    fe.ArmWriteFault(true);
    const auto r = commit_fault.Connect(h2,
                                        node.baseFee,
                                        std::span<const uint8_t>(node.GetBlockHash().data(), 32),
                                        std::span<const uint8_t>(root2.data(), 48),
                                        std::span<const uint8_t>{},
                                        std::span<const uint8_t>{},
                                        mk,
                                        body2,
                                        fx2,
                                        {});
    fe.ArmWriteFault(false);
    Check(r == specie::chainstate::CommitResult::COINSTATE_ERR, "checkpoint I/O fault -> COINSTATE_ERR (poison)");
    Check(OpenEngine(dir), "coin state re-open (poison-restart over fresh handles)");
    Check(Eq(Persisted(), tip.root), "coin state recovered to the last checkpoint (tip root)");
    Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::IN_SYNC,
          "coin state reconcile -> IN_SYNC");
  }
  return g_fail;
}

void RunInProcess() {
  Out("  in-process mismatch + poison-restart:\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-T3T11";
  stdfs::remove_all(dir);
  g_fail += ExitCode(RunChild([&] { return InProcessErrorPaths(dir); }));
  stdfs::remove_all(dir);
}

int KillDuringBridgePersist(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  specie::chainstate::BridgeState bridge(dir / "bridge");
  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  if (!cs.RebuildFromSubstrate())
    return 1;

  if (!bridge.Persist(static_cast<uint64_t>(cs.Tip()->nHeight),
                      std::span<const uint8_t>(cs.Tip()->GetBlockHash().data(), 32)))
    return 1;

  setenv("SPECIE_KILL_AT", "c5_post", 1);
  cs.ConnectNext(5);
  return 7;
}

void RunBridgePersistWindow() {
  Out("  @ c5_post (kill after the tip flip, before bridge.dat is rewritten):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-bridge-persist";
  stdfs::remove_all(dir);
  if (ExitCode(RunChild([&] { return BuildBaseline(dir, 2); })) != 0) {
    Check(false, "baseline");
    return;
  }

  const int baseline_h = [&] {
    specie::storage::BlockDB db(dir / "blockdb", false, false);
    specie::storage::TipPointer p{};
    return db.ReadTip(p) ? static_cast<int>(p.height) : -1;
  }();
  Check(baseline_h >= 0, "baseline tip readable");

  Check(DiedBySigkill(RunChild([&] { return KillDuringBridgePersist(dir); })), "killed at c5_post");

  specie::storage::BlockDB db(dir / "blockdb", false, false);
  specie::storage::TipPointer tip{};
  Check(db.ReadTip(tip), "committed tip readable after the crash");

  specie::chainstate::BridgeState reopened(dir / "bridge");
  specie::chainstate::BridgeState::Binding b{};
  const bool loaded = reopened.LoadBound(b);

  Out("    (tip height=%llu, bridge.dat height=%llu present=%d loaded=%d)\n",
      (unsigned long long)tip.height,
      (unsigned long long)b.height,
      (int)b.present,
      (int)loaded);

  Check(loaded && b.present,
        "bridge.dat still loads after a SIGKILL in the window — the crash costs freshness, not the file "
        "(a refused or unreadable file would take LoadBound's other branch and lose the binding entirely)");

  Check(tip.height == static_cast<uint64_t>(baseline_h) + 1,
        "the tip DID advance — otherwise the kill landed before the tip flip and this scenario proves nothing");
  Check(b.height == static_cast<uint64_t>(baseline_h),
        "bridge.dat still describes the PARENT: the window is real and the crash landed inside it");
  Check(std::memcmp(b.block_hash.data(), tip.hash.data(), 32) != 0,
        "and its block hash disagrees with the committed tip — this disagreement is the ONLY thing that "
        "makes startup rebuild rather than trust a bridge that is one block behind");
  stdfs::remove_all(dir);
}

int KillInsidePersist(const stdfs::path& dir, const char* point, uint64_t first_h, uint64_t second_h) {
  specie::chainstate::BridgeState bridge(dir / "bridge");
  std::array<uint8_t, 32> h1{}, h2{};
  for (int i = 0; i < 32; ++i) {
    h1[i] = static_cast<uint8_t>(0xA0 + i);
    h2[i] = static_cast<uint8_t>(0x50 + i);
  }
  if (!bridge.Persist(first_h, h1))
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  bridge.Persist(second_h, h2);
  return 7;
}

void RunPersistRename(const char* point, uint64_t expect_height) {
  Out("  @ %s (kill INSIDE Persist):\n", point);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-persist-") + point);
  stdfs::remove_all(dir);
  Check(DiedBySigkill(RunChild([&] { return KillInsidePersist(dir, point, 11, 22); })), "killed inside Persist");

  specie::chainstate::BridgeState reopened(dir / "bridge");
  specie::chainstate::BridgeState::Binding b{};
  const bool loaded = reopened.LoadBound(b);
  Out("    (loaded=%d present=%d height=%llu, expected %llu)\n",
      (int)loaded,
      (int)b.present,
      (unsigned long long)b.height,
      (unsigned long long)expect_height);
  Check(loaded && b.present,
        "bridge.dat is loadable — a crash inside Persist must never leave a file LoadBound refuses, which "
        "would discard the binding and force a rebuild instead of costing one block of freshness");
  Check(b.height == expect_height,
        expect_height == 11
            ? "the PREVIOUS snapshot survived intact: the rename had not happened, so the old file is still "
              "the live one — this is what writing in place would have destroyed"
            : "the NEW snapshot is live: the rename IS the commit point, so there is no third outcome");
  stdfs::remove_all(dir);
}

int VerifyD3(const stdfs::path& dir, bool expect_state_moved, int expect_height, const std::vector<uint256>& ref) {
  g_fail = 0;
  {
    specie::storage::BlockDB db(dir / "blockdb", false, false);
    specie::storage::TipPointer p{};
    if (!db.ReadTip(p)) {
      Check(false, "tip readable");
      return g_fail;
    }
    if (!OpenEngine(dir)) {
      Check(false, "coin state opens");
      return g_fail;
    }
    const bool moved = !Eq(Persisted(), p.root);
    Out("    (tip height=%llu | persisted root %s tip root)\n", (unsigned long long)p.height, moved ? "!=" : "==");
    Check(
        moved == expect_state_moved,
        expect_state_moved
            ? "the reverted state IS durable while the tip still names the child — the checkpoint committed, the tip flip did not"
            : "the durable state still matches the tip — the in-memory revert is IN-MEMORY, so a kill before the disconnect checkpoint "
              "leaves nothing half-reverted on disk");
  }
  // VerifyRecovery resets g_fail, so keep this check's count first.
  const int moved_fails = g_fail;
  const RecoveryResult want = expect_state_moved ? RecoveryResult::REPAIRED_BEHIND : RecoveryResult::IN_SYNC;
  return moved_fails + VerifyRecovery(dir, expect_height, want, ref);
}

void RunD3(const char* point, bool expect_state_moved, int baseline) {
  Out("  %s (kill inside the disconnect coin-state checkpoint, the disconnect's coin-state checkpoint):\n", point);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-d3-") + point);
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildBaseline(dir, baseline); })) == 0, "baseline built");
  const auto ref = ReadChain(dir);
  Check(static_cast<int>(ref.size()) == baseline + 1, "baseline chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringDisconnect(dir, point); })),
        "killed inside the disconnect coin-state checkpoint");
  g_fail += ExitCode(RunChild([&] { return VerifyD3(dir, expect_state_moved, baseline, ref); }));
  stdfs::remove_all(dir);
}

int KillDuringGenesisInit(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  setenv("SPECIE_KILL_AT", "engine_commit_post", 1);
  g_engine->Checkpoint();
  return 7;
}

int VerifyGenesisFresh(const stdfs::path& dir) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db)) {
    Check(false, "RepairBodyStore refused");
    return g_fail;
  }
  if (!OpenEngine(dir)) {
    Check(false, "coin state opens on the genesis checkpoint");
    return g_fail;
  }

  specie::storage::TipPointer p{};
  Check(!db.ReadTip(p), "no committed tip in the residue (tip-less)");
  Check(!db.HasTipKey(), "the tip key is ABSENT (not present-but-malformed)");
  Check(!db.AnyIndexEntry(), "no index entry landed");
  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  Check(Eq(Persisted(), rgen), "the durable coin-state root is R_GENESIS (the checkpoint landed)");

  Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::FRESH,
        "the checkpointed-but-tipless residue recovers as FRESH (not LAST_RESORT, not a torn-state refusal)");

  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  g_engine->Checkpoint();
  cs.InitGenesis();
  Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::IN_SYNC,
        "genesis re-init over the residue -> IN_SYNC");
  specie::storage::TipPointer p2{};
  Check(db.ReadTip(p2) && p2.height == 0, "committed tip is genesis (height 0)");
  return g_fail;
}

void RunGenesisInit() {
  Out("  @ engine_commit_post (kill during genesis init: checkpoint durable, tip not yet committed):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-genesis-init";
  stdfs::remove_all(dir);
  Check(DiedBySigkill(RunChild([&] { return KillDuringGenesisInit(dir); })),
        "killed after the genesis checkpoint is durable, before the tip commit");
  g_fail += ExitCode(RunChild([&] { return VerifyGenesisFresh(dir); }));
  stdfs::remove_all(dir);
}

constexpr size_t kRotMax = 4096;
constexpr size_t kRotChunk = 4096;
constexpr size_t kRotBody = 200;
constexpr size_t kRotFramed = kRotBody + specie::chainstate::BodyStore::FRAME_OVERHEAD;
constexpr int kRotFit = static_cast<int>(kRotMax / kRotFramed);

std::vector<uint8_t> RotBody(int i) {
  std::vector<uint8_t> b(kRotBody);
  for (size_t k = 0; k < b.size(); ++k)
    b[k] = static_cast<uint8_t>((i * 7 + k) & 0xff);
  return b;
}

int RotationBaseline(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks", kRotMax, kRotChunk);
  for (int i = 0; i < kRotFit; ++i)
    if (bodies.WriteBody(RotBody(i)).IsNull())
      return 1;
  return (bodies.CurrentFile() == 0) ? 0 : 1;
}

int KillAtRotation(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks", kRotMax, kRotChunk);
  setenv("SPECIE_KILL_AT", "c1_mid", 1);
  setenv("SPECIE_KILL_AT_BYTES", "60", 1);
  bodies.WriteBody(RotBody(999));
  return 7;
}

void RunRotationTear() {
  Out("  @ c1_mid on the FIRST record after a rotation (old file finalized, new file torn):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-rotation";
  stdfs::remove_all(dir);
  const stdfs::path f0 = dir / "blocks" / "blk00000.dat";
  const stdfs::path f1 = dir / "blocks" / "blk00001.dat";

  Check(ExitCode(RunChild([&] { return RotationBaseline(dir); })) == 0, "baseline filled file 0");
  const uint64_t f0_valid_before = specie::chainstate::BodyStore::ScanValidLength(f0);
  Check(f0_valid_before == static_cast<uint64_t>(kRotFit) * kRotFramed, "file 0 holds every baseline record");

  Check(DiedBySigkill(RunChild([&] { return KillAtRotation(dir); })), "killed mid-record after rotating");

  std::error_code ec;
  const uint64_t f0_size = stdfs::file_size(f0, ec);
  const uint64_t f1_size = stdfs::exists(f1, ec) ? stdfs::file_size(f1, ec) : 0;
  Out("    (file0 size=%llu valid=%llu | file1 size=%llu valid=%llu)\n",
      (unsigned long long)f0_size,
      (unsigned long long)specie::chainstate::BodyStore::ScanValidLength(f0),
      (unsigned long long)f1_size,
      (unsigned long long)specie::chainstate::BodyStore::ScanValidLength(f1));

  Check(specie::chainstate::BodyStore::ScanValidLength(f0) == f0_valid_before,
        "the OLD file's intact run is unchanged — a rotation-boundary tear must not reach backwards, and "
        "nothing would repair it if it did (RepairTail only ever looks at the highest-numbered file)");
  Check(f0_size == f0_valid_before,
        "and it was FINALIZED before the rotation: its pre-allocated zero tail is trimmed to the logical "
        "length, so the old file is complete at rest rather than merely readable");
  Check(specie::chainstate::BodyStore::ScanValidLength(f1) == 0,
        "the new file's only record is torn, so its intact run is empty — the record did NOT straddle the "
        "boundary (rotation moves the whole record or none of it)");

  specie::chainstate::BodyStore reopened(dir / "blocks", kRotMax, kRotChunk);
  Check(reopened.CurrentFile() == 1 && reopened.CurrentOffset() == 0, "reopen resumes at the start of the new file");
  const uint64_t dropped = reopened.RepairTail();
  Check(dropped > 0, "RepairTail removed the torn frame");
  Check(reopened.RepairTail() == 0, "and is idempotent");

  int recovered = 0;
  for (int i = 0; i < kRotFit; ++i) {
    std::vector<uint8_t> got;
    if (reopened.ReadBody(FlatFilePos(0, static_cast<uint32_t>(i * kRotFramed)), got) && got == RotBody(i))
      ++recovered;
  }
  Check(recovered == kRotFit,
        "every pre-rotation body still reads back at its original FlatFilePos — the index entries point "
        "into the OLD file, so losing them would condemn blocks whose bodies were durable before the crash");

  const FlatFilePos np = reopened.WriteBody(RotBody(1234));
  std::vector<uint8_t> back;
  Check(!np.IsNull() && np.nFile == 1 && np.nPos == 0, "the next body lands at the start of the new file");
  Check(reopened.ReadBody(np, back) && back == RotBody(1234), "and reads back intact");
  stdfs::remove_all(dir);
}

uint64_t g_rng = 0x9e3779b97f4a7c15ull;
uint32_t NextRand() {
  g_rng ^= g_rng << 13;
  g_rng ^= g_rng >> 7;
  g_rng ^= g_rng << 17;
  return static_cast<uint32_t>(g_rng >> 32);
}

const char* const kSoakPts[] = {"c1_mid", "c1_done", "c2_journal", "c2_done", "c5_pre", "c5_post"};

int SoakKill(const stdfs::path& dir, uint32_t r) {
  const char* const* kPts = kSoakPts;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate())
    return 1;
  const char* pt = kPts[r % 6];
  setenv("SPECIE_KILL_AT", pt, 1);
  if (std::strcmp(pt, "c1_mid") == 0) {
    char b[32];
    std::snprintf(b, sizeof b, "%u", (r % 30) + 4);
    setenv("SPECIE_KILL_AT_BYTES", b, 1);
  }
  cs.ConnectNext(2);
  return 7;
}
// Exit codes: 0 ok, 99 last resort, 2 wrong recovery branch or crash side, 1 other defect.
int SoakRecover(const stdfs::path& dir, int expect_height, RecoveryResult expect_rec) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db))
    return 1;
  if (!OpenEngine(dir))
    return 99;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  const auto rec = specie::chainstate::RecoverCoinState(*g_engine, db);
  if (rec == RecoveryResult::LAST_RESORT)
    return 99;
  specie::storage::TipPointer P{};
  if (!db.ReadTip(P) || !Eq(Persisted(), P.root) || !TipBodyReadable(db, bodies))
    return 1;
  if (rec != expect_rec || static_cast<int>(P.height) != expect_height || HasPending(db))
    return 2;
  ChainSim cs{bodies, db, commit};
  if (!cs.RebuildFromSubstrate() || !TipMatchesIndex(cs, P) || !cs.ConnectNext(0))
    return 1;
  return 0;
}

void RunSoak() {
  int rounds = 40;
  if (const char* e = std::getenv("SPECIE_SOAK_N")) {
    int v = std::atoi(e);
    if (v > 0)
      rounds = v;
  }
  Out("  soak: %d rounds of single-op crashes on a growing chain (set SPECIE_SOAK_N to scale):\n", rounds);
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-9";
  stdfs::remove_all(dir);
  if (ExitCode(RunChild([&] { return BuildBaseline(dir, 1); })) != 0) {
    Check(false, "soak baseline");
    return;
  }
  int last_resort = 0, defects = 0, wrong_side = 0, killed = 0;
  int height = 1;
  for (int i = 0; i < rounds; ++i) {
    const uint32_t r = NextRand();
    const char* pt = kSoakPts[r % 6];
    // Only a kill after the tip batch keeps the block; only a kill between the coin-state
    // checkpoint and the tip batch leaves the coin state one ahead.
    const int crash_h = height + (std::strcmp(pt, "c5_post") == 0 ? 1 : 0);
    const RecoveryResult want =
        std::strcmp(pt, "c5_pre") == 0 ? RecoveryResult::REPAIRED_AHEAD : RecoveryResult::IN_SYNC;
    if (DiedBySigkill(RunChild([&] { return SoakKill(dir, r); })))
      ++killed;
    const int rc = ExitCode(RunChild([&] { return SoakRecover(dir, crash_h, want); }));
    if (rc == 99)
      ++last_resort;
    else if (rc == 2)
      ++wrong_side;
    else if (rc != 0)
      ++defects;
    height = crash_h + 1;
  }
  Check(killed == rounds, "every soak round was actually killed at its boundary");
  Check(last_resort == 0, "zero last-resort activations across the soak");
  Check(wrong_side == 0, "every round recovered on the expected side of its boundary via the expected branch");
  Check(defects == 0, "snapshot invariant held + forward progress every round");
  stdfs::remove_all(dir);
}

int NegativeControl(const stdfs::path& dir) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  ChainSim cs{bodies, db, commit};
  cs.InitGenesis();
  const int N = 2;
  if (!cs.ConnectBranch(0, N)) {
    Check(false, "neg-control baseline");
    return g_fail;
  }

  CBlockIndex* parent = cs.Tip();
  const auto fx = CorpusEffects(N + 1, 0);
  const auto wouldbe = PredictRoot(fx);
  CBlockHeader hdr = MkHeader(parent->GetBlockHash(), 1000 + N + 1, wouldbe);
  const uint256 nh = hdr.GetHash();
  CBlockIndex node(hdr);
  node.phashBlock = &nh;
  node.pprev = parent;
  node.nHeight = N + 1;
  node.nStatus = BLOCK_VALID_TRANSACTIONS;
  const auto entry = EncodeDiskIndex(node);
  specie::storage::TipPointer bad{};
  bad.height = N + 1;
  std::memcpy(bad.hash.data(), node.GetBlockHash().data(), 32);
  std::memcpy(bad.root.data(), wouldbe.data(), 48);
  db.CommitConnect(std::span<const uint8_t>(node.GetBlockHash().data(), 32),
                   std::span<const uint8_t>(entry.data(), entry.size()),
                   bad);

  specie::storage::TipPointer P{};
  Check(db.ReadTip(P) && !Eq(Persisted(), P.root), "neg-control: planted state has coin state != committed tip");
  Check(specie::chainstate::RecoverCoinState(*g_engine, db) == RecoveryResult::LAST_RESORT,
        "T-NEG: planted ordering bug (journal lost after tip flip) is caught -> LAST_RESORT");
  return g_fail;
}

void RunNegativeControl() {
  Out("  T-NEG: planted ordering bug (journal write reordered after the tip flip):\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-TNEG";
  stdfs::remove_all(dir);
  g_fail += ExitCode(RunChild([&] { return NegativeControl(dir); }));
  stdfs::remove_all(dir);
}

namespace t16 {

specie::tx::Word Pat(uint8_t base) {
  specie::tx::Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}
const specie::tx::Word kDest = Pat(0x30);
const specie::tx::Word kNf = Pat(0x40);
constexpr uint64_t kNet = 40000;
constexpr uint64_t kReserve = 2000000;  // covers K releases of about kNet each
constexpr int kForkH = static_cast<int>(specie::consensus::AGG_LAG);
constexpr int kBLen = 2;
constexpr int kReleaseH = kForkH + 1;

specie::tx::SpecieTransaction::RegParams MakeParams() {
  specie::tx::SpecieTransaction::RegParams p{};
  p.burn_contract = Pat(0x33);
  p.anchor_genesis = Pat(0x44);
  p.recovery_rule = Pat(0x55);
  p.release_vk_commit = Pat(0x66);
  p.envelope_version = 1;
  p.staleness_window = 0;
  return p;
}
specie::tx::Word Cid() {
  return specie::tx::RegParamsChainId(MakeParams());
}

void SeedBridge(specie::chainstate::BridgeState& b) {
  b.SeedRegParamsForTest(MakeParams());
  b.CreditReserve(Cid(), kReserve);
}

// The release block carries g_n releases in g_batches equal batches. Release 0 is the original single
// release; release i differs in gross, destination and nullifier.
int g_n = 1;
int g_batches = 1;

specie::tx::BlockRelease Release(int i) {
  specie::tx::BlockRelease r{};
  r.chain_id = Cid();
  r.gross = kNet + static_cast<uint64_t>(i);
  r.dest = kDest;
  r.dest[1] = static_cast<uint8_t>(i);
  r.nf = kNf;
  r.nf[1] = static_cast<uint8_t>(i);
  return r;
}

std::vector<specie::tx::BlockRelease> Releases() {
  std::vector<specie::tx::BlockRelease> v;
  for (int i = 0; i < g_n; ++i)
    v.push_back(Release(i));
  return v;
}

std::vector<uint32_t> Batches() {
  return std::vector<uint32_t>(static_cast<size_t>(g_batches), static_cast<uint32_t>(g_n / g_batches));
}

uint64_t TotalGross() {
  uint64_t t = 0;
  for (const auto& r : Releases())
    t += r.gross;
  return t;
}

// The coin release i creates: derived by the release gate itself, from the net amount after the fee.
specie::tx::Word ExpectedCoin(int i) {
  specie::consensus::ReleaseEffect eff{};
  if (specie::consensus::CheckRelease(Release(i), static_cast<uint64_t>(kReleaseH), eff) !=
      specie::consensus::ReleaseGateError::Ok)
    std::abort();
  return eff.coin;
}

bool ConnectReleases(ChainSim& cs, std::vector<specie::consensus::ReleaseEffect>& effs) {
  return cs.ConnectReleaseBlock(Releases(), Batches(), effs);
}

specie::tx::Word SeededNullRoot() {
  specie::chainstate::BridgeState b;
  SeedBridge(b);
  return b.NullifierRoot();
}

// Whether release i alone would apply on top of bridge state b at the given height.
bool ReleaseStillApplies(const specie::chainstate::BridgeState& b, uint64_t height, int i) {
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(height), specie::tx::Word{}});
  bb.releases.push_back(Release(i));
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});
  std::vector<specie::chainstate::TransitionOp> ops;
  if (!specie::chainstate::BuildBlockOps({}, bb, height, ops))
    return false;
  return b.ProjectedRootFor(bb, ExactFeeZero, specie::chainstate::ComputeBridgeOpDigest(ops), height).has_value();
}

int CountApplying(const specie::chainstate::BridgeState& b, uint64_t height) {
  int n = 0;
  for (int i = 0; i < g_n; ++i)
    n += ReleaseStillApplies(b, height, i) ? 1 : 0;
  return n;
}

int CountCoinsIn(specie::ledger::ICoinState& eng) {
  int n = 0;
  for (int i = 0; i < g_n; ++i)
    n += eng.Contains(ExpectedCoin(i).data()) ? 1 : 0;
  return n;
}

}

int T16ReleaseReorgClean(const stdfs::path& dir) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  specie::chainstate::BridgeState bridge(dir / "bridge");
  t16::SeedBridge(bridge);
  commit.SetBridge(&bridge);
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);

  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  cs.InitGenesis();

  const int fork_h = static_cast<int>(specie::consensus::AGG_LAG);
  for (int h = 1; h <= fork_h; ++h)
    if (!cs.ConnectPlainBridged(0)) {
      Check(false, "filler connect");
      return g_fail;
    }

  const specie::tx::Word null_root_base = bridge.NullifierRoot();
  const uint64_t reserve_base = bridge.Balance(t16::Cid());
  const uint64_t release_h = static_cast<uint64_t>(fork_h) + 1;

  std::vector<specie::consensus::ReleaseEffect> effs;
  Check(t16::ConnectReleases(cs, effs), "the release block connects on branch A");
  uint64_t gross = 0;
  int coins_match = 0;
  for (int i = 0; i < t16::g_n; ++i) {
    gross += effs[static_cast<size_t>(i)].gross;
    coins_match += effs[static_cast<size_t>(i)].coin == t16::ExpectedCoin(i) ? 1 : 0;
  }
  Check(coins_match == t16::g_n, "A: the gate derived every release's coin as expected");
  Check(gross == t16::TotalGross(), "A: the effects add up to every release's gross");
  Check(bridge.Balance(t16::Cid()) == reserve_base - gross, "A: reserve debited GROSS by every release");
  Check(bridge.NullifierRoot() != null_root_base, "A: the nullifiers were spliced (release nfs SPENT)");
  Check(t16::CountCoinsIn(*g_engine) == t16::g_n, "A: every released coin is a member of S");
  Check(t16::CountApplying(bridge, release_h) == 0, "A: no release applies again (every nf spent)");
  {
    specie::storage::TipPointer P{};
    Check(db.ReadTip(P) && static_cast<int>(P.height) == static_cast<int>(release_h),
          "A: committed tip is the release block");
  }

  Check(cs.DisconnectTipBridged(nullptr), "disconnect the release (RestoreTo the pre-release snapshot)");
  Check(bridge.Balance(t16::Cid()) == reserve_base, "post-disconnect: reserve restored");
  for (int i = 0; i < 2; ++i)
    if (!cs.ConnectPlainBridged(1)) {
      Check(false, "B filler connect");
      return g_fail;
    }

  specie::storage::TipPointer P{};
  Check(db.ReadTip(P) && static_cast<int>(P.height) == fork_h + 2, "B: heavier tip won (height fork+2)");
  Check(Eq(Persisted(), P.root), "B: coin state root == committed B-tip root");
  Check(bridge.Balance(t16::Cid()) == reserve_base, "B: reserve balance fully restored");
  Check(bridge.NullifierRoot() == null_root_base, "B: nullifier root restored");
  Check(t16::CountCoinsIn(*g_engine) == 0, "B: every released coin is GONE from S");
  Check(t16::CountApplying(bridge, release_h) == t16::g_n, "B: every release applies again (nfs REUSABLE)");
  return g_fail;
}

void RunReleaseReorgClean() {
  Out("  T16 clean, %d release(s) in %d batch(es): a release-bearing reorg reverts reserve + nullifiers + released coins:\n",
      t16::g_n,
      t16::g_batches);
  const stdfs::path dir = stdfs::temp_directory_path() / ("specie-cm-T16-clean-" + std::to_string(t16::g_n));
  stdfs::remove_all(dir);
  g_fail += ExitCode(RunChild([&] { return T16ReleaseReorgClean(dir); }));
  stdfs::remove_all(dir);
}

int BuildReleaseBaseline(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  specie::chainstate::BridgeState bridge(dir / "bridge");
  t16::SeedBridge(bridge);
  commit.SetBridge(&bridge);
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);

  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  cs.InitGenesis();
  for (int h = 1; h <= t16::kForkH; ++h)
    if (!cs.ConnectPlainBridged(0))
      return 1;
  std::vector<specie::consensus::ReleaseEffect> effs;
  if (!t16::ConnectReleases(cs, effs))
    return 1;
  if (t16::CountCoinsIn(*g_engine) != t16::g_n || bridge.Balance(t16::Cid()) != t16::kReserve - t16::TotalGross())
    return 1;
  specie::storage::TipPointer P{};
  return (db.ReadTip(P) && static_cast<int>(P.height) == t16::kReleaseH) ? 0 : 1;
}

int KillDuringReleaseReorg(const stdfs::path& dir, const char* point, uint64_t kill_bytes) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  specie::chainstate::BridgeState bridge(dir / "bridge");
  commit.SetBridge(&bridge);
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);
  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  if (!cs.RebuildFromSubstrate())
    return 1;
  const auto rebuild = [&](CBlockIndex* parent) { return cs.RebuildBridgeTo(parent, t16::SeedBridge); };

  setenv("SPECIE_KILL_AT", point, 1);
  if (kill_bytes != ~0ull) {
    char b[32];
    std::snprintf(b, sizeof b, "%llu", (unsigned long long)kill_bytes);
    setenv("SPECIE_KILL_AT_BYTES", b, 1);
  }
  cs.DisconnectToHeightBridged(t16::kForkH, rebuild);
  cs.ConnectBranchBridged(1, t16::kBLen);
  return 7;
}

std::array<uint8_t, 32> g_golden_b_hash{};
std::array<uint8_t, 48> g_golden_b_root{};
std::vector<uint256> g_golden_b_chain;

int BuildGoldenB(const stdfs::path& dir) {
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, true);
  if (!OpenEngine(dir))
    return 1;
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  specie::chainstate::BridgeState bridge(dir / "bridge");
  t16::SeedBridge(bridge);
  commit.SetBridge(&bridge);
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);
  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  cs.InitGenesis();
  for (int h = 1; h <= t16::kForkH; ++h)
    if (!cs.ConnectPlainBridged(0))
      return 1;
  std::vector<specie::consensus::ReleaseEffect> effs;
  if (!t16::ConnectReleases(cs, effs))
    return 1;
  if (!cs.DisconnectTipBridged(nullptr))
    return 1;
  if (!cs.ConnectBranchBridged(1, t16::kBLen))
    return 1;
  specie::storage::TipPointer P{};
  return (db.ReadTip(P) && static_cast<int>(P.height) == t16::kForkH + t16::kBLen) ? 0 : 1;
}

bool EstablishGoldenB() {
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-cm-T16-golden";
  stdfs::remove_all(dir);
  bool ok = ExitCode(RunChild([&] { return BuildGoldenB(dir); })) == 0;
  if (ok) {
    g_golden_b_chain = ReadChain(dir);
    ok = static_cast<int>(g_golden_b_chain.size()) == t16::kForkH + t16::kBLen + 1;
  }
  if (ok) {
    specie::storage::BlockDB db(dir / "blockdb", false, false);
    specie::storage::TipPointer P{};
    ok = db.ReadTip(P) && static_cast<int>(P.height) == t16::kForkH + t16::kBLen;
    if (ok) {
      std::memcpy(g_golden_b_hash.data(), P.hash.data(), 32);
      std::memcpy(g_golden_b_root.data(), P.root.data(), 48);
    }
  }
  stdfs::remove_all(dir);
  return ok;
}

int VerifyReleaseReorg(const stdfs::path& dir,
                       int crash_height,
                       RecoveryResult crash_rec,
                       const std::vector<uint256>& crash_ref,
                       bool on_a) {
  g_fail = 0;
  specie::chainstate::BodyStore bodies(dir / "blocks");
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  if (!specie::chainstate::RepairBodyStore(bodies, db)) {
    Check(false, "RepairBodyStore succeeded (refused ⇒ the body store is unsafe to continue on)");
    return g_fail;
  }
  if (!OpenEngine(dir)) {
    Check(false, "coin state open");
    return g_fail;
  }
  specie::chainstate::BlockCommit commit(bodies, db, *g_engine);
  CheckRec(specie::chainstate::RecoverCoinState(*g_engine, db), crash_rec);
  Check(!HasPending(db), "pending-connect marker cleared by recovery");

  specie::storage::TipPointer P{};
  Check(db.ReadTip(P), "committed tip readable after the crash");
  Check(Eq(Persisted(), P.root), "coin state root == committed tip root after recovery");
  Check(static_cast<int>(P.height) == crash_height, "crash left the tip at the expected height");
  {
    const auto released = t16::CountCoinsIn(*g_engine);
    const bool on_release = on_a && crash_height == t16::kReleaseH;
    Check(released == (on_release ? t16::g_n : 0),
          on_release ? "tip is the release block: every released coin is in S"
                     : "tip is not the release block: no released coin is in S");
  }

  specie::chainstate::BridgeState bridge(dir / "bridge");
  specie::chainstate::BridgeState::Binding binding{};
  bridge.LoadBound(binding);
  commit.SetBridge(&bridge);
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  commit.SetReleaseVerifier(&mock);

  ChainSim cs{bodies, db, commit};
  cs.bridge = &bridge;
  Check(cs.RebuildFromSubstrate(), "spine rebuilt from substrate");
  Check(SpineOnChain(cs, crash_ref), "every recovered block is on the side of the crash it should be");
  Check(TipMatchesIndex(cs, P), "tip pointer hash and root match the tip block's index entry and header");
  Check(AllSpineBodiesReadable(db, bodies, cs), "every committed block's body reads back and decodes");

  if (!binding.present || std::memcmp(binding.block_hash.data(), P.hash.data(), 32) != 0)
    Check(cs.RebuildBridgeTo(cs.Tip(), t16::SeedBridge),
          "bridge reconciled from chain to the durable tip (root matches the tip's committed header)");

  const auto rebuild = [&](CBlockIndex* parent) { return cs.RebuildBridgeTo(parent, t16::SeedBridge); };
  Check(cs.DisconnectToHeightBridged(t16::kForkH, rebuild), "re-drive: disconnect to the fork point");
  Check(cs.ConnectBranchBridged(1, t16::kBLen), "re-drive: connect the heavier B branch to completion");

  specie::storage::TipPointer P2{};
  Check(db.ReadTip(P2), "committed tip readable after the reorg");
  Check(static_cast<int>(P2.height) == t16::kForkH + t16::kBLen,
        "the winning tip is at the heavier B height (fork + kBLen)");
  Check(std::memcmp(P2.hash.data(), g_golden_b_hash.data(), 32) == 0,
        "the winning tip HASH == the independent golden B-tip hash (identity, not merely height)");
  Check(std::memcmp(P2.root.data(), g_golden_b_root.data(), 48) == 0,
        "the committed tip STATE ROOT == the independent golden B-tip root (not just the engine's own persisted root)");
  Check(Eq(Persisted(), P2.root), "and the coin state's persisted root agrees with that committed tip root");
  Check(TipBodyReadable(db, bodies), "committed B-tip body reachable from its index entry");
  Check(SpineOnChain(cs, g_golden_b_chain) && cs.spine.size() == g_golden_b_chain.size(),
        "every block of the completed chain is the golden B chain's block");

  Check(bridge.Balance(t16::Cid()) == t16::kReserve, "reserve balance fully restored");
  Check(bridge.NullifierRoot() == t16::SeededNullRoot(), "nullifier root restored");
  Check(t16::CountCoinsIn(*g_engine) == 0, "every released coin is GONE from S");
  Check(t16::CountApplying(bridge, static_cast<uint64_t>(t16::kReleaseH)) == t16::g_n,
        "every release's nullifier is REUSABLE: each release applies again on the winning chain");
  return g_fail;
}

// crash_height/crash_rec: where the crash leaves the tip and which recovery branch repairs it.
// on_a: the crash landed in the disconnect phase (tip still on A), otherwise in the B connect phase.
void RunReleaseReorg(const char* point, uint64_t kill_bytes, int crash_height, RecoveryResult crash_rec, bool on_a) {
  Out("  T16 @ %s, %d release(s) in %d batch(es) (kill mid release-reorg A%d -> B%d, restart + complete):\n",
      point,
      t16::g_n,
      t16::g_batches,
      t16::kReleaseH,
      t16::kForkH + t16::kBLen);
  const stdfs::path dir =
      stdfs::temp_directory_path() / (std::string("specie-cm-T16-") + std::to_string(t16::g_n) + "-" + point);
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return BuildReleaseBaseline(dir); })) == 0, "branch-A-with-release baseline built");
  const auto a_chain = ReadChain(dir);
  Check(static_cast<int>(a_chain.size()) == t16::kReleaseH + 1, "branch-A chain read back");
  Check(DiedBySigkill(RunChild([&] { return KillDuringReleaseReorg(dir, point, kill_bytes); })), "killed mid-reorg");
  const auto& crash_ref = on_a ? a_chain : g_golden_b_chain;
  g_fail += ExitCode(RunChild([&] { return VerifyReleaseReorg(dir, crash_height, crash_rec, crash_ref, on_a); }));
  stdfs::remove_all(dir);
}

}

int KillDuringMarkFailed(const stdfs::path& dir, const char* point) {
  specie::storage::BlockDB db(dir / "blockdb", false, false);
  std::array<uint8_t, 32> h{};
  for (int i = 0; i < 32; ++i)
    h[i] = static_cast<uint8_t>(0xF0 + i);
  const std::vector<uint8_t> entry(24, 0xAB);
  setenv("SPECIE_KILL_AT", point, 1);
  db.MarkFailedAtomic(h, entry);
  return 7;
}

void RunMarkFailed(const char* point, bool expect_present) {
  Out("  @ %s (kill while condemning a block):\n", point);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-cm-markfailed-") + point);
  stdfs::remove_all(dir);
  {
    specie::storage::BlockDB db(dir / "blockdb", false, true);
  }
  Check(DiedBySigkill(RunChild([&] { return KillDuringMarkFailed(dir, point); })), "killed at the injected point");

  specie::storage::BlockDB db(dir / "blockdb", false, false);
  std::array<uint8_t, 32> h{};
  for (int i = 0; i < 32; ++i)
    h[i] = static_cast<uint8_t>(0xF0 + i);
  std::vector<uint8_t> got;
  const bool has_entry = db.ReadIndex(h, got);
  std::vector<std::array<uint8_t, 32>> marks;
  db.ReadFailedMarks(marks);
  const bool has_mark = std::find(marks.begin(), marks.end(), h) != marks.end();

  Out("    (entry=%d mark=%d)\n", (int)has_entry, (int)has_mark);
  Check(has_entry == has_mark,
        "entry and mark agree — a split state means the pair is not atomic, and an entry whose mark is "
        "missing is never reloaded at startup (ReloadFailedBlocks iterates the SET)");
  Check(has_entry == expect_present, "durability matches the boundary");
  stdfs::remove_all(dir);
}

int main() {
  const int N = 3;

  Out("== single connect (height %d) — kill at each C-boundary ==\n", N + 1);
  using RR = RecoveryResult;
  // Connect writes body, journal, pending marker, coin-state checkpoint, then the tip batch: only a
  // kill after the tip batch keeps the block, and only a kill between the checkpoint and the tip
  // batch leaves the coin state one ahead.
  RunConnect("T1", N, {"c1_mid", N, 8, RR::IN_SYNC});
  RunConnect("T1", N, {"c1_done", N, ~0ull, RR::IN_SYNC});
  RunConnect("T1", N, {"c2_journal", N, ~0ull, RR::IN_SYNC});
  RunConnect("T1", N, {"c2_done", N, ~0ull, RR::IN_SYNC});
  RunConnect("T1", N, {"engine_commit_pre", N, ~0ull, RR::IN_SYNC});
  RunConnect("T1", N, {"engine_commit_post", N, ~0ull, RR::REPAIRED_AHEAD});
  RunConnect("T1", N, {"c5_pre", N, ~0ull, RR::REPAIRED_AHEAD});
  RunConnect("T1", N, {"c5_post", N + 1, ~0ull, RR::IN_SYNC});

  Out("== single disconnect (height %d -> %d) — kill at each D-boundary ==\n", N, N - 1);
  RunDisconnect("T2", N, {"d4_pre", N, ~0ull, RR::REPAIRED_BEHIND});
  RunDisconnect("T2", N, {"d4_post", N - 1, ~0ull, RR::IN_SYNC});

  Out("== coinbase-only noop-root block — crash recovery over a coin-state ROOT COLLISION ==\n");
  RunNoopCollisionReal();
  RunConnectNoop("noop-connect", N, {"c2_done", N, ~0ull, RR::IN_SYNC});
  RunConnectNoop("noop-connect", N, {"c5_pre", N, ~0ull, RR::IN_SYNC});
  RunConnectNoop("noop-connect", N, {"c5_post", N + 1, ~0ull, RR::IN_SYNC});
  RunDisconnectNoop("noop-disconnect", N, {"d4_pre", N + 1, ~0ull, RR::IN_SYNC});
  RunDisconnectNoop("noop-disconnect", N, {"d4_post", N, ~0ull, RR::IN_SYNC});

  Out("== 2-deep reorg — kill at each phase, then re-drive ==\n");
  RunReorg("T4", 2, 1, 3, "d4_pre", ~0ull, 2, RR::REPAIRED_BEHIND, true);
  RunReorg("T4", 2, 1, 3, "d4_post", ~0ull, 1, RR::IN_SYNC, true);
  RunReorg("T4", 2, 1, 3, "c1_mid", 8, 0, RR::IN_SYNC, false);
  RunReorg("T4", 2, 1, 3, "c5_pre", ~0ull, 0, RR::REPAIRED_AHEAD, false);
  RunReorg("T4", 2, 1, 3, "c5_post", ~0ull, 1, RR::IN_SYNC, false);

  Out("== deeper reorg (A3 -> B4, fork at genesis) ==\n");
  RunReorg("T5", 3, 1, 4, "d4_post", ~0ull, 2, RR::IN_SYNC, true);
  RunReorg("T5", 3, 1, 4, "c5_pre", ~0ull, 0, RR::REPAIRED_AHEAD, false);

  Out("== MarkFailedAtomic — the condemn pair must be all-or-nothing ==\n");
  RunMarkFailed("markfailed_pre", false);
  RunMarkFailed("markfailed_post", true);

  Out("== bridge.dat — the -> Persist window leaves a DETECTABLY stale file ==\n");
  RunBridgePersistWindow();

  Out("== kill INSIDE Persist — temp-file + rename must cost freshness, never the file ==\n");
  RunPersistRename("bridge_persist_pre_rename", 11);
  RunPersistRename("bridge_persist_post_rename", 22);

  Out("== kill inside the disconnect coin-state checkpoint — the disconnect's coin-state checkpoint (dead injection points) ==\n");
  RunD3("engine_commit_pre", false, N);
  RunD3("engine_commit_post", true, N);

  Out("== kill during genesis-init checkpoint — the checkpointed-but-tipless FRESH residue ==\n");
  RunGenesisInit();

  Out("== torn frame at a ROTATION boundary — the tear must not reach the old file ==\n");
  RunRotationTear();

  Out("== double fault (re-crash during recovery) ==\n");
  RunDoubleFault(N);

  Out("== double fault on the BEHIND arm (re-crash during a roll-forward recovery) ==\n");
  RunDoubleFaultBehind(N);

  Out("== in-process error paths (mismatch, poison-restart) ==\n");
  RunInProcess();

  Out("== randomized soak ==\n");
  RunSoak();

  Out("== T-NEG: negative control (the matrix must have teeth) ==\n");
  RunNegativeControl();

  Out("== a release-bearing reorg reverts reserve + nullifier + released coin ==\n");
  RunReleaseReorgClean();

  Out("== crash: a release-bearing reorg interrupted by a crash at each durable boundary ==\n");
  Check(EstablishGoldenB(), "established the independent golden B-tip (hash + state root) for identity checks");
  // Once with a single release, once with K releases in M batches.
  const std::array<std::pair<int, int>, 2> shapes{{{1, 1},
                                                   {static_cast<int>(specie::consensus::MAX_BRIDGE_PROOFS),
                                                    static_cast<int>(specie::consensus::MAX_RELEASE_BATCHES)}}};
  for (const auto& [n, batches] : shapes) {
    t16::g_n = n;
    t16::g_batches = batches;
    if (n > 1)
      RunReleaseReorgClean();
    // The first durable step is the release block's disconnect, then the B connects.
    RunReleaseReorg("d4_pre", ~0ull, t16::kReleaseH, RR::REPAIRED_BEHIND, true);
    RunReleaseReorg("d4_post", ~0ull, t16::kForkH, RR::IN_SYNC, true);
    RunReleaseReorg("engine_commit_pre", ~0ull, t16::kReleaseH, RR::IN_SYNC, true);
    RunReleaseReorg("engine_commit_post", ~0ull, t16::kReleaseH, RR::REPAIRED_BEHIND, true);
    RunReleaseReorg("c1_mid", 8, t16::kForkH, RR::IN_SYNC, false);
    RunReleaseReorg("c5_pre", ~0ull, t16::kForkH, RR::REPAIRED_AHEAD, false);
    RunReleaseReorg("c5_post", ~0ull, t16::kForkH + 1, RR::IN_SYNC, false);
  }

  Out("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
