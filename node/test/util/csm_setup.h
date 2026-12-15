// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test harness around the chainstate manager (CSM) for tests that involve no transactions.
// CsmHarness uses a trivial commit sink in which every connect and disconnect commits and no coin
// state exists, so the CSM accepts, activates, reorgs and invalidates blocks purely on the block
// index. It runs on regtest with proof-of-work checks skipped; contextual nBits, median-time and
// future-time checks still run.
// The CSM's public methods require ::cs_main, so the harness holds it for its whole lifetime. That
// satisfies the lock assertions for harness methods and direct csm calls, which abort under the
// lock-order debug build.
// Also provides header builders, a recording signal sink and a fatal-error recorder.

#ifndef SPECIE_TEST_UTIL_CSM_SETUP_H
#define SPECIE_TEST_UTIL_CSM_SETUP_H

#include <chainstate_manager.hpp>
#include <chain_signal_sink.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/validation.hpp>
#include <consensus/consensus_constants.h>
#include <chain.h>
#include <arith_uint256.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <kernel/notifications_interface.h>
#include <util/translation.h>

#include <cstdint>
#include <memory>
#include <vector>
#include <map>
#include <set>

namespace specie::test {

inline uint256 CsmFill(uint8_t seed) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(seed + i);
  return w;
}

inline uint384 CsmFill384(uint8_t seed) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(seed + i);
  return w;
}

inline ::CBlockHeader CsmHeader(const uint256& prev, uint32_t nTime, int salt, uint32_t nBits) {
  ::CBlockHeader h;
  h.nVersion = 1;
  h.rulesVersion = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  h.hashPrevBlock = prev;
  h.payloadRoot = CsmFill(static_cast<uint8_t>(0x20 + salt));
  h.nTime = nTime;
  h.nBits = nBits;
  h.nNonce = static_cast<uint32_t>(salt);
  h.stateRoot = CsmFill384(static_cast<uint8_t>(0x30 + (salt & 0x0f)));
  return h;
}

struct RecordingSignalSink : specie::chainstate::IChainSignalSink {
  std::vector<int> connected;
  std::vector<uint256> connected_hashes;
  std::vector<int> disconnected;
  std::vector<int> tip_updates;
  std::vector<uint256> tip_hashes;
  std::vector<bool> tip_ibd;
  void OnBlockConnected(const ::CBlockIndex& i) override {
    connected.push_back(i.nHeight);
    connected_hashes.push_back(i.GetBlockHash());
  }
  void OnBlockDisconnected(const ::CBlockIndex& i) override { disconnected.push_back(i.nHeight); }
  void OnUpdatedBlockTip(const ::CBlockIndex& t, const ::CBlockIndex*, bool ibd) override {
    tip_updates.push_back(t.nHeight);
    tip_hashes.push_back(t.GetBlockHash());
    tip_ibd.push_back(ibd);
  }
  void clear() {
    connected.clear();
    connected_hashes.clear();
    disconnected.clear();
    tip_updates.clear();
    tip_hashes.clear();
    tip_ibd.clear();
  }
};

struct FatalRecorder : kernel::Notifications {
  bool fired{false};
  std::string message;
  void fatalError(const bilingual_str& msg) override {
    fired = true;
    message = msg.original;
  }
};

struct HeaderOnlyTestSink : specie::chainstate::IStateCommitSink {
  std::set<uint256> reject_at_connect;
  bool fail_invalid_persist{false};
  int invalid_persist_calls{0};
  Result OnConnect(::CBlockIndex& i) override {
    return reject_at_connect.count(i.GetBlockHash()) ? Result::REJECT_INVALID : Result::COMMITTED;
  }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
  bool OnInvalidBlock(const ::CBlockIndex&) override {
    ++invalid_persist_calls;
    return !fail_invalid_persist;
  }
  std::map<uint256, specie::chainstate::AdmissionVerdict> admission_verdict;
  specie::chainstate::AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) override {
    const auto it = admission_verdict.find(index.GetBlockHash());
    return it == admission_verdict.end() ? specie::chainstate::AdmissionVerdict::MATCH : it->second;
  }
};

struct CsmHarness {
  UniqueLock<RecursiveMutex> cs_main_lock;
  std::unique_ptr<specie::chainstate::ChainParams> params;
  HeaderOnlyTestSink commit_sink;
  std::unique_ptr<specie::chainstate::ChainstateManager> csm;
  uint32_t powbits{0};
  uint256 genesis_hash;
  uint32_t base_time{1700000000u};

  explicit CsmHarness(uint32_t genesis_time = 1700000000u) : cs_main_lock(::cs_main, "::cs_main", __FILE__, __LINE__) {
    params = specie::chainstate::ChainParams::CreateRegTest();
    powbits = UintToArith256(params->GetConsensus().powLimit).GetCompact();
    csm = std::make_unique<specie::chainstate::ChainstateManager>(*params);
    csm->SetCommitSink(&commit_sink);
    csm->TestSetSkipPoWChecks(true);
    base_time = genesis_time;
    ::CBlockHeader genesis = CsmHeader(uint256(), base_time, 0, powbits);
    genesis_hash = genesis.GetHash();
    csm->Initialize(genesis);
  }

  void SetSignalSink(specie::chainstate::IChainSignalSink* s) { csm->SetSignalSink(s); }

  ::CBlockIndex* Accept(const ::CBlockHeader& h) {
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = csm->AcceptBlockHeader(h, st);
    if (pi)
      csm->TryAddBlockIndexCandidate(pi);
    return pi;
  }

  void Activate() { csm->ActivateBestChain(); }

  bool Process(const ::CBlockHeader& h) {
    specie::validation::ValidationState st;
    return csm->ProcessNewBlockHeader(h, st);
  }

  const ::CBlockIndex* Tip() const { return csm->GetTip(); }
  const ::CBlockIndex* Lookup(const uint256& h) const { return csm->LookupBlockIndex(h); }

  ::CBlockIndex* BuildBranch(const uint256& parent, uint32_t parent_time, int count, int salt_base) {
    uint256 prev = parent;
    uint32_t t = parent_time;
    ::CBlockIndex* tip = nullptr;
    for (int k = 1; k <= count; ++k) {
      t += 600u;
      ::CBlockHeader h = CsmHeader(prev, t, salt_base + k, powbits);
      tip = Accept(h);
      prev = h.GetHash();
    }
    return tip;
  }
};

}

#endif
