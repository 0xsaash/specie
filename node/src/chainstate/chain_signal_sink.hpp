// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Chain-to-network notification interface.
// IChainSignalSink receives the block events the chainstate manager emits when the tip moves:
// block connected, block disconnected, and tip updated. Calls are made with ::cs_main held and
// must only enqueue work. The node's implementation re-fires them as validation callbacks for
// block relay, keeping the chain layer free of those dependencies. With no sink, nothing is fired.

#ifndef SPECIE_CHAINSTATE_CHAIN_SIGNAL_SINK_HPP
#define SPECIE_CHAINSTATE_CHAIN_SIGNAL_SINK_HPP

class CBlockIndex;

namespace specie::chainstate {

// Receiver of the chain's block-connected, block-disconnected and tip-updated events.
class IChainSignalSink {
public:
  virtual ~IChainSignalSink() = default;

  // A block was connected to the active chain.
  virtual void OnBlockConnected(const ::CBlockIndex& index) = 0;

  // A block was disconnected from the active chain.
  virtual void OnBlockDisconnected(const ::CBlockIndex& index) = 0;

  // The active tip changed; fork is the fork point or nullptr.
  virtual void OnUpdatedBlockTip(const ::CBlockIndex& new_tip, const ::CBlockIndex* fork, bool is_initial_download) = 0;
};

}

#endif
