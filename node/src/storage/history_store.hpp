// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// HistoryStore: durable, byte-level storage for the history accumulator tree.
// Stores the tree levels and a (count, root) marker per generation in a key-value database.
// It never authenticates the leaves against the header chain; that is the caller's job.
// Every operation is serialized under one mutex, and a full rewrite publishes a new generation
// with a single atomic flip of the active-generation pointer, so a crash always recovers a
// complete generation. An append is bound to the caller's view of the current tip and adds only
// delta nodes, so a competing branch cannot be mixed into the stored prefix. Corrupt metadata is
// reported distinctly from a fresh store, and append is refused until a rewrite recovers.
#ifndef SPECIE_STORAGE_HISTORY_STORE_HPP
#define SPECIE_STORAGE_HISTORY_STORE_HPP

#include <array>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#include <utility>
#include <vector>

namespace specie::storage {

class HistoryStore {
public:
  using Word = std::array<uint8_t, 48>;
  using Levels = std::vector<std::vector<Word>>;

  // A frontier peak (level, index, word) proving an append extends the stored prefix.
  struct PeakRef {
    uint8_t level = 0;
    uint64_t index = 0;
    Word word{};
  };

  // Maximum leaf count; a stored count above this is treated as corrupt.
  static constexpr uint64_t kMaxCount = (uint64_t{1} << 24) - 1;

  enum class LoadStatus { Fresh, Loaded, Corrupt };

  HistoryStore(const std::filesystem::path& dir, bool memory_only = false, bool wipe = false);
  ~HistoryStore();
  HistoryStore(const HistoryStore&) = delete;
  HistoryStore& operator=(const HistoryStore&) = delete;

  struct Loaded {
    LoadStatus status = LoadStatus::Fresh;
    uint64_t count = 0;
    Word root{};
    Levels levels;
    bool Ok() const { return status == LoadStatus::Loaded; }
  };

  // Reads the active generation as Fresh, Loaded or Corrupt, without authenticating it.
  Loaded Load();

  // Peak byte-matching proves prefix compatibility only for internally consistent trees; the
  // caller must build every node by hashing its children.
  // Atomically appends delta nodes if the stored tip matches the expected count and root.
  bool PersistAppend(uint64_t expect_count,
                     const Word& expect_root,
                     const Levels& delta,
                     const std::vector<PeakRef>& prefix_peaks,
                     uint64_t new_count,
                     const Word& new_root);

  // Atomically truncates tail nodes past fork_count and appends the new branch delta in one
  // synced batch within the active generation, after verifying the stored prefix peaks at fork_count.
  bool PersistReorg(uint64_t expect_count,
                    const Word& expect_root,
                    uint64_t fork_count,
                    const std::vector<PeakRef>& fork_peaks,
                    const Levels& delta,
                    uint64_t new_count,
                    const Word& new_root);

  // Replaces the whole tree in a new generation, published by one atomic pointer flip.
  bool PersistRewrite(const Levels& levels, uint64_t count, const Word& root);

  // Returns the active generation id, 0 if none is committed.
  uint64_t Generation() const;
  // True if metadata was malformed; append is refused until a rewrite recovers.
  bool Corrupt() const;

  void SetStopBeforeFlipForTest(bool stop);
  std::optional<std::pair<uint64_t, Word>> ReadGenerationMarkerForTest(uint64_t gen) const;
  void WriteRawMarkerForTest(uint64_t gen, uint64_t count, const Word& root);
  void WriteRawGenPointerForTest(const std::vector<uint8_t>& raw);
  void WriteUndecodableGenPointerForTest();
  void WriteRawNodeForTest(size_t level, uint64_t index, const Word& w);
  void EraseNodeForTest(size_t level, uint64_t index);
  void SetFailNextAppendForTest(bool fail);
  void SetThrowNextAppendForTest(bool thr);

private:
  bool RewriteLocked(const Levels& levels, uint64_t count, const Word& root);
  void GcGeneration(uint64_t gen);

  struct Impl;
  std::unique_ptr<Impl> m_impl;
  mutable std::mutex m_mu;
  uint64_t m_gen = 0;
  uint64_t m_count = 0;
  Word m_root{};
  bool m_corrupt = false;
  bool m_test_stop_before_flip = false;
  bool m_test_fail_next_append = false;
  bool m_test_throw_next_append = false;
};

}

#endif
