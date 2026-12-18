// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CoinState: the durable ICoinState implementation, a C++ sparse-Merkle coin-state store.
// It owns a lazily loaded leveldb node store: one atomic write batch plus sync per checkpoint,
// lazy cold start, and a bounded-RAM cache. The root matches the ICoinState contract.
//
// The leveldb-backed tree is hidden behind a PIMPL so includers do not pull in leveldb.
// Each instance is independent (no process-global singleton). Roots and commitments are
// 48-byte width-24 Words in per-limb little-endian form. All calls come from the commit path,
// which the chain state manager serializes behind cs_main.
#ifndef SPECIE_LEDGER_COIN_STATE_HPP
#define SPECIE_LEDGER_COIN_STATE_HPP

#include <ledger/i_coin_state.hpp>
#include <consensus/consensus_constants.h>

#include <cstdint>
#include <filesystem>
#include <memory>
#include <span>
#include <vector>

namespace leveldb {
class Env;
}

namespace specie::ledger {

// Durable or in-memory coin-state store implementing ICoinState.
class CoinState : public ICoinState {
public:
  explicit CoinState(int depth = static_cast<int>(specie::consensus::TREE_DEPTH));

  explicit CoinState(std::filesystem::path dir, int depth = static_cast<int>(specie::consensus::TREE_DEPTH));

  CoinState(std::filesystem::path dir, int depth, leveldb::Env* env);

  ~CoinState() override;

  CoinStateStatus ApplyPlaced(const PlacedBlock& b, Word& out_root, std::vector<uint8_t>& out_record) override;
  CoinStateStatus RevertPlaced(std::span<const uint8_t> record, Word& out_root) override;
  CoinStateStatus ApplyPlacedRecordForward(std::span<const uint8_t> record, Word& out_root) override;

  CoinStateStatus Checkpoint() override;

  [[nodiscard]] bool Contains(const uint8_t* commitment48) const override;

  [[nodiscard]] bool LiveSlots(const uint8_t* commitment48, std::vector<uint64_t>& out) const override;

  [[nodiscard]] bool Prove(const uint8_t* commitment48, MembershipProof& out) const override;

  [[nodiscard]] bool ProveIndex(uint64_t index, MembershipProof& out) const override;

  [[nodiscard]] bool PeekCreates(size_t n, std::vector<uint64_t>& out) const override;

  [[nodiscard]] Word Root() const override;

  [[nodiscard]] Word PersistedRoot() const override;

  bool Reopen() override;

  [[nodiscard]] Consistency CheckConsistency(bool deep) override;
  [[nodiscard]] bool FailedOpen() const override;
  [[nodiscard]] bool TestAllocatorSnapshot(AllocatorSnapshot& out) const override;

  // True iff this instance is backed by an on-disk store.
  [[nodiscard]] bool IsDurable() const;

#ifdef SPECIE_TEST_SEAMS
  // Test-only seam: throw std::bad_alloc inside the next ApplyPlaced call.
  void TestFailNextApplyWithBadAlloc(bool enable = true);
#endif

private:
  struct Impl;
  static void OpenDurableInto(Impl& impl, const std::filesystem::path& dir, int depth, leveldb::Env* env);
  std::unique_ptr<Impl> m_impl;
};

}

#endif
