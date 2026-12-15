// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin header-chain tracker for the specie-anchord sidecar (spec §12 item 4).
// A stateful light client built on the bitcoin-spv primitives: it accepts 80-byte headers, links
//     each to
// a known parent, enforces the 2016-block retarget rule, sums earned work, and follows the most-work
// chain (not the longest) through reorgs. It answers whether the block carrying an anchor is
//     buried deep
// enough on that chain.
// The chain starts from a trusted checkpoint header on a retarget boundary. It checks PoW against the
// configured pow_limit only: no timestamp rules, testnet min-difficulty rule or signet challenge.
//     Only at
// the mainnet pow_limit does it resist forgery; on low-PoW networks treat acceptance as a test, not
// authorization. The node re-verifies every anchor itself, so the tracker affects liveness, not
//     safety.

#ifndef SPECIE_ANCHOR_SPV_CHAIN_H
#define SPECIE_ANCHOR_SPV_CHAIN_H

#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <uint256.h>

#include <cstdint>
#include <map>
#include <optional>
#include <vector>

namespace specie::spv {

struct SpvChainParams {
  uint256 pow_limit = MainnetPowLimit();
  int64_t retarget_interval = 2016;
  // Bitcoin regtest never retargets: every header keeps its parent's bits.
  bool no_retargeting = false;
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
  };

  // Roots the chain at a trusted checkpoint; throws if its height is off-boundary or its PoW fails.
  SpvHeaderChain(const BtcHeader& checkpoint, int64_t checkpoint_height, SpvChainParams params = {});

  // Validates and stores one header, then re-selects the most-work tip.
  Accept AddHeader(const BtcHeader& h);

  const uint256& Tip() const { return m_tip; }
  int64_t TipHeight() const;
  arith_uint256 TipWork() const;

  size_t Size() const { return m_index.size(); }
  bool Contains(const uint256& hash) const { return m_index.find(hash) != m_index.end(); }
  std::optional<int64_t> HeightOf(const uint256& hash) const;
  // Returns the stored PoW-validated header for a known block, or nullopt.
  std::optional<BtcHeader> GetHeader(const uint256& hash) const;
  int64_t CheckpointHeight() const { return m_checkpoint_height; }

  bool OnActiveChain(const uint256& hash) const;
  std::optional<uint256> ActiveHashAt(int64_t height) const;

  // Confirmation count of a block on the active chain (tip counts 1), or nullopt if absent.
  std::optional<int64_t> Depth(const uint256& hash) const;
  // True if the block is on the active chain with at least min_depth confirmations.
  bool IsBuried(const uint256& hash, int64_t min_depth) const;

private:
  struct Node {
    BtcHeader header;
    uint256 hash;
    uint256 parent;
    int64_t height{0};
    arith_uint256 chain_work;
  };

  const Node* Find(const uint256& hash) const;
  const Node* Ancestor(const Node* n, int64_t target_height) const;
  uint32_t ExpectedBits(const Node& parent) const;
  void SetTip(const uint256& new_tip);

  SpvChainParams m_params;
  arith_uint256 m_pow_limit;
  int64_t m_checkpoint_height;
  std::map<uint256, Node> m_index;
  uint256 m_tip;
  std::vector<uint256> m_active;
};

}

#endif
