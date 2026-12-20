// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin header-chain tracker used by both the node and the specie-anchord sidecar.
// A stateful light client built on the bitcoin-spv primitives: it accepts 80-byte headers, links
// each to a known parent, enforces Bitcoin's 2016-block retarget rule, block version (>= 4),
// median-time-past, and 2-hour future-time limit, sums earned
// work, and follows the most-work chain through reorgs. It answers whether the block carrying an
// anchor is buried deep enough on that chain.
// The chain starts from a trusted checkpoint header on a retarget boundary. Only at Bitcoin
// mainnet difficulty does acceptance resist forgery; testnet's min-difficulty exception and signet
// block-signing challenges are not enforced, so value-bearing networks accept mainnet rules only.

#ifndef SPECIE_ANCHOR_SPV_CHAIN_H
#define SPECIE_ANCHOR_SPV_CHAIN_H

#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <uint256.h>

#include <cstdint>
#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace specie::spv {

// Bitcoin's MAX_FUTURE_BLOCK_TIME (2 hours).
inline constexpr int64_t kMaxFutureBlockTimeSeconds = 2 * 60 * 60;
// Minimum Bitcoin block version after BIP34/BIP66/BIP65 activation (mainnet height 388,381).
inline constexpr int32_t kMinBitcoinBlockVersion = 4;

// Minimum single-block proof work (2^64 hashes) required for operator-supplied Bitcoin checkpoints
// on value-bearing networks, rejecting diff-1 (2^32) and signet/testnet headers while accepting
// modern Bitcoin mainnet blocks.
inline arith_uint256 MinBitcoinMainnetCheckpointWork() {
  return arith_uint256(1) << 64;
}

struct SpvChainParams {
  uint256 pow_limit = MainnetPowLimit();
  int64_t retarget_interval = 2016;
  // Bitcoin regtest never retargets: every header keeps its parent's bits.
  bool no_retargeting = false;
  // Minimum accepted Bitcoin header nVersion (BIP34/66/65 require >= 4 on modern mainnet).
  int32_t min_version = kMinBitcoinBlockVersion;
  // Maximum seconds a header timestamp may exceed local time (<= 0 disables the check).
  int64_t max_future_drift = kMaxFutureBlockTimeSeconds;
};

// Light-client Bitcoin header chain with most-work fork choice, rooted at a checkpoint.
class SpvHeaderChain {
public:
  enum class Accept {
    Accepted,
    Duplicate,
    NoParent,
    BadPoW,
    BadBits,
    BeforeCheckpoint,
    BadVersion,
    BadTime,
  };

  // Roots the chain at a trusted checkpoint; throws if its height is off-boundary or its PoW fails.
  SpvHeaderChain(const BtcHeader& checkpoint, int64_t checkpoint_height, SpvChainParams params = {});

  // Validates and stores one header, then re-selects the most-work tip.
  // now_secs overrides wall-clock time for the future-time bound (default: current system clock).
  Accept AddHeader(const BtcHeader& h, std::optional<int64_t> now_secs = std::nullopt);

  struct NewHeader {
    const BtcHeader& header;
    uint256 hash;
    int64_t height;
  };
  // Counts the accepted prefix (including duplicates). If persisting its new headers throws,
  // restore the original tip and remove every new header, including headers on side branches.
  size_t AddHeaders(std::span<const BtcHeader> headers,
                    int64_t now_secs,
                    const std::function<void(std::span<const NewHeader>)>& persist);

  const uint256& Tip() const { return m_tip; }
  int64_t TipHeight() const;
  uint32_t TipTime() const;
  arith_uint256 TipWork() const;

  size_t Size() const { return m_index.size(); }
  bool Contains(const uint256& hash) const { return m_index.find(hash) != m_index.end(); }
  std::optional<int64_t> HeightOf(const uint256& hash) const;
  // Returns the stored PoW-validated header for a known block, or nullopt.
  std::optional<BtcHeader> GetHeader(const uint256& hash) const;
  int64_t CheckpointHeight() const { return m_checkpoint_height; }
  const uint256& CheckpointHash() const { return m_checkpoint_hash; }

  bool OnActiveChain(const uint256& hash) const;
  std::optional<uint256> ActiveHashAt(int64_t height) const;

  // Confirmation count of a block on the active chain (tip counts 1), or nullopt if absent.
  std::optional<int64_t> Depth(const uint256& hash) const;
  // True if the block is on the active chain with at least min_depth confirmations.
  bool IsBuried(const uint256& hash, int64_t min_depth) const;

  // Exports all headers strictly above the checkpoint sorted by ascending height for persistence.
  std::vector<std::pair<int64_t, BtcHeader>> ExportHeadersAfterCheckpoint() const;

private:
  struct Node {
    BtcHeader header;
    uint256 hash;
    uint256 parent;
    int64_t height{0};
    arith_uint256 chain_work;
  };

  const Node* Find(const uint256& hash) const;
  Accept AddHeader(const BtcHeader& h, std::optional<int64_t> now_secs, std::vector<NewHeader>* added);
  const Node* Ancestor(const Node* n, int64_t target_height) const;
  int64_t MedianTimePast(const Node& n) const;
  uint32_t ExpectedBits(const Node& parent) const;
  void SetTip(const uint256& new_tip);

  SpvChainParams m_params;
  arith_uint256 m_pow_limit;
  int64_t m_checkpoint_height;
  uint256 m_checkpoint_hash;
  std::map<uint256, Node> m_index;
  uint256 m_tip;
  std::vector<uint256> m_active;
};

// Atomically persists the tracked headers above the checkpoint to a versioned binary file.
bool SaveSpvChainToFile(const SpvHeaderChain& chain, const std::filesystem::path& path);

// Replays headers from a persisted file matching chain's checkpoint; returns count replayed.
size_t LoadSpvChainFromFile(SpvHeaderChain& chain,
                            const std::filesystem::path& path,
                            std::optional<int64_t> now_secs = std::nullopt);

}

#endif
