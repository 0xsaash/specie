// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// PeerStack implementation; see peer_stack.hpp.
// This is the one translation unit where the node's live chainstate meets the vendored net stack
// and its shims. It is compiled with the shim include path first, so <validation.h>, <txmempool.h>
// and <primitives/block.h> resolve to the shims, as in net_processing.cpp.
// It wires aggregate-proof and release-batch relay from NodeContext into PeerManager, and
// advertises NODE_RELEASE_RELAY when a release verifier is installed.

#include "peer_stack.hpp"
#include "node_context.hpp"

#include <validation.h>
#include <txmempool.h>
#include <node/blockstorage.h>
#include <net_processing.h>
#include <common/args.h>
#include <net.h>
#include <net_permissions.h>
#include <util/translation.h>
#include <chainparams.h>
#include <chainparamsbase.h>
#include <netbase.h>
#include <netgroup.h>
#include <addrman.h>
#include <addrdb.h>
#include <chainstate/chainparams.hpp>
#include <banman.h>
#include <scheduler.h>
#include <util/thread.h>
#include <node/warnings.h>
#include <protocol.h>
#include <random.h>
#include <validationinterface.h>
#include <kernel/types.h>
#include <primitives/block.h>

#include <chainstate/chainstate_manager.hpp>
#include <chainstate/chain_signal_sink.hpp>
#include <chainstate/body_store.hpp>
#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>
#include <kernel/cs_main.h>

#include <cstring>

#include <filesystem>
#include <thread>

namespace specie::node {

static std::unique_ptr<AddrMan> MakeAddrman(NetGroupManager& ng, bool persist) {
  if (persist) {
    if (auto loaded{LoadAddrman(ng, gArgs)})
      return std::move(*loaded);
  }
  return std::make_unique<AddrMan>(ng, false, 0);
}

struct PeerStack::Impl : public specie::chainstate::IChainSignalSink {
  specie::chainstate::ChainstateManager& live_mgr;
  ::node::Warnings warnings;
  CTxMemPool mempool;
  ::node::BlockManager blockman;
  ChainstateManager chainman;
  NetGroupManager netgroup{NetGroupManager::NoAsmap()};
  std::unique_ptr<AddrMan> addrman;
  BanMan banman;
  CScheduler scheduler;
  ValidationSignals signals;
  std::unique_ptr<CConnman> connman;
  std::unique_ptr<PeerManager> peerman;
  std::thread scheduler_thread;
  bool started{false};

  Impl(specie::chainstate::ChainstateManager& live,
       specie::chainstate::BodyStore& bodies,
       const std::filesystem::path& datadir,
       uint64_t seed0,
       uint64_t seed1,
       specie::chainstate::IAggregateRelay* agg_relay,
       specie::chainstate::IReleaseBatchRelay* relbatch_relay)
      : live_mgr(live), warnings(), mempool(CTxMemPool::Options{}), blockman(), chainman(live, blockman),
        addrman(MakeAddrman(netgroup, live.GetParams().GetChainType() != specie::chainstate::ChainType::REGTEST)),
        banman(datadir / "banlist", nullptr, 24 * 60 * 60), signals(std::make_unique<SerialTaskRunner>(scheduler)) {
    blockman.BindLive(live, bodies);
    chainman.ActiveChainstate().m_mempool = &mempool;

    connman = std::make_unique<CConnman>(seed0, seed1, *addrman, netgroup, chainman.GetParams(), true);
    PeerManager::Options opts{};
    opts.aggregate_relay = agg_relay;
    opts.release_batch_relay = relbatch_relay;
    opts.specie_params = &live.GetParams();
    if (const int64_t t = gArgs.GetIntArg("-aggpulltimeout", 0); t > 0) {
      opts.agg_pull_timeout = std::chrono::seconds{t};
    }
    if (const int64_t w = gArgs.GetIntArg("-aggunsolicitedwindow", 0); w > 0) {
      opts.agg_unsolicited_window = std::chrono::seconds{w};
    }
    peerman = PeerManager::make(*connman, *addrman, &banman, chainman, mempool, warnings, opts);
  }

  void OnBlockConnected(const ::CBlockIndex& index) override {
    auto pblock = std::make_shared<CBlock>();
    blockman.ReadBlock(*pblock, index);
    signals.BlockConnected(kernel::ChainstateRole{}, pblock, &index);
  }
  void OnBlockDisconnected(const ::CBlockIndex& index) override {
    auto pblock = std::make_shared<CBlock>();
    blockman.ReadBlock(*pblock, index);
    signals.BlockDisconnected(pblock, &index);
  }
  void OnUpdatedBlockTip(const ::CBlockIndex& new_tip,
                         const ::CBlockIndex* fork,
                         bool is_initial_download) override NO_THREAD_SAFETY_ANALYSIS {
    chainman.m_best_header = const_cast<::CBlockIndex*>(live_mgr.GetBestHeader());
    signals.UpdatedBlockTip(&new_tip, fork, is_initial_download);
  }
};

PeerStack::PeerStack(NodeContext& node) {
  SetGlobalChainParams(MakeSpecieChainParams(node.Chainstate().GetParams()));

  FastRandomContext rng;
  m_impl = std::make_unique<Impl>(node.Chainstate(),
                                  node.Bodies(),
                                  node.Datadir(),
                                  rng.rand64(),
                                  rng.rand64(),
                                  &node,
                                  &node);
  m_impl->chainman.SetBlockSubmitter(
      [&node](const std::vector<uint8_t>& bytes, bool min_pow_checked, bool force_processing) {
        return node.SubmitBlock(bytes, min_pow_checked, force_processing);
      });
  m_impl->chainman.SetChainActivator([&node]() { return node.ActivateBestChain(); });
  m_impl->chainman.SetValidationSignals(&m_impl->signals);

  m_impl->mempool.BindSpecie({
      .accept = [&node](const std::vector<uint8_t>& bytes, uint256& out_txid) -> int {
        AssertLockHeld(::cs_main);
        specie::tx::SpecieTransaction t;
        if (!specie::tx::Deserialize(bytes, t)) {
          if (!bytes.empty() && !specie::tx::IsKnownTxVersion(bytes[0]))
            return 2;
          return -1;
        }
        specie::tx::Word id{};
        if (specie::tx::Txid(t,
                             node.SigningNetworkId(),
                             static_cast<uint64_t>(node.Height() < 0 ? 0 : node.Height()) + 1,
                             id))
          std::memcpy(out_txid.begin(), id.data(), 32);
        using A = specie::mempool::AcceptResult;
        const A r = node.Mempool().Accept(t);
        // EXHAUSTIVE: the no-default switch called here is inlined from a header, and this file
        // builds with -Werror=switch, so a new enum value fails to compile here.
        return specie::mempool::RejectNetCategory(r);
      },
      .get_bytes = [&node](const uint256& txid, std::vector<uint8_t>& out) -> bool {
        AssertLockHeld(::cs_main);
        specie::tx::Word w{};
        if (!node.Mempool().FindByPrefix32(txid.begin(), w))
          return false;
        specie::tx::SpecieTransaction t;
        if (!node.Mempool().Get(w, t))
          return false;
        out = specie::tx::Serialize(t);
        return true;
      },
      .have = [&node](const uint256& txid) -> bool {
        AssertLockHeld(::cs_main);
        specie::tx::Word w{};
        return node.Mempool().FindByPrefix32(txid.begin(), w);
      },
      .txids = [&node]() -> std::vector<uint256> {
        AssertLockHeld(::cs_main);
        std::vector<uint256> out;
        for (const auto& w : node.Mempool().Txids()) {
          uint256 u;
          std::memcpy(u.begin(), w.data(), 32);
          out.push_back(u);
        }
        return out;
      },
  });

  m_node = &node;
  node.SetTxRelay([this](const specie::tx::Word& w) {
    uint256 u;
    std::memcpy(u.begin(), w.data(), 32);
    m_impl->peerman->RelaySpecieTx(u);
  });
  node.SetAggRelay([this](const uint256& ancestor) { m_impl->peerman->RelayAggregate(ancestor); });
  node.SetReleaseBatchRelay([this](const uint256& batch_id, int64_t exclude_peer) {
    m_impl->peerman->RelayReleaseBatch(batch_id, exclude_peer);
  });
  node.SetReleaseBatchP2pFinished(
      [this](const uint256& batch_id) { m_impl->peerman->OnReleaseBatchP2pFinished(batch_id); });
  node.SetReleaseBatchPeerPenalty([this](int64_t peer_id, int score, const std::string& reason) {
    m_impl->peerman->PenalizeReleaseBatchPeer(peer_id, score, reason);
  });
}

PeerStack::~PeerStack() {
  Stop();
}

bool PeerStack::Start(const StartOptions& sopts) {
  Impl& I = *m_impl;
  if (I.started)
    return true;

  SelectBaseParams(I.chainman.GetParams().GetChainType());
  SetGlobalChainParams(MakeSpecieChainParams(I.live_mgr.GetParams()));

  I.scheduler_thread = std::thread(&util::TraceThread, "scheduler", [&I] { I.scheduler.serviceQueue(); });

  const bool discovery = sopts.discover && sopts.connect_nodes.empty() && !sopts.seed_nodes.empty();
  const std::vector<std::string>& manual_nodes = sopts.connect_nodes.empty() ? sopts.add_nodes : sopts.connect_nodes;
  const bool networking = sopts.listen_port.has_value() || !manual_nodes.empty() || discovery;
  m_networking = networking;

  CConnman::Options copts;
  copts.m_msgproc = I.peerman.get();
  copts.m_banman = &I.banman;
  ServiceFlags local_services = NODE_NETWORK;
  if (m_node && m_node->ReleaseRelayEnabled()) {
    local_services = ServiceFlags(local_services | NODE_RELEASE_RELAY);
  }
  copts.m_local_services = local_services;
  copts.nSendBufferMaxSize = 1000 * 1000;
  copts.nReceiveFloodSize = 1000 * 1000;
  copts.m_max_automatic_connections = networking ? (sopts.max_connections > 0 ? sopts.max_connections : 64) : 0;
  copts.m_use_addrman_outgoing = discovery;
  copts.vSeedNodes = discovery ? sopts.seed_nodes : std::vector<std::string>{};
  copts.m_added_nodes = manual_nodes;
  copts.bind_on_any = false;
  copts.m_i2p_accept_incoming = false;
  if (sopts.listen_port) {
    const std::string bind = sopts.bind_address.empty() ? "127.0.0.1" : sopts.bind_address;
    copts.vBinds.push_back(LookupNumeric(bind, *sopts.listen_port));
  }

  for (const std::string& net : gArgs.GetArgs("-whitelist")) {
    NetWhitelistPermissions subnet;
    ConnectionDirection dir;
    bilingual_str err;
    if (!NetWhitelistPermissions::TryParse(net, subnet, dir, err)) {
      LogError("-whitelist: %s\n", err.original);
      Stop();
      return false;
    }
    if (dir & ConnectionDirection::In)
      copts.vWhitelistedRangeIncoming.push_back(subnet);
    if (dir & ConnectionDirection::Out)
      copts.vWhitelistedRangeOutgoing.push_back(subnet);
  }

  if (!I.connman->Start(I.scheduler, copts)) {
    Stop();
    return false;
  }
  I.peerman->StartScheduledTasks(I.scheduler);
  I.signals.RegisterValidationInterface(I.peerman.get());
  I.live_mgr.SetSignalSink(&I);
  I.started = true;
  return true;
}

size_t PeerStack::PeerCount() const {
  return m_impl->connman ? m_impl->connman->GetNodeCount(ConnectionDirection::Both) : 0;
}

CConnman& PeerStack::Connman() const {
  return *m_impl->connman;
}
PeerManager& PeerStack::Peerman() const {
  return *m_impl->peerman;
}
BanMan& PeerStack::Banman() const {
  return m_impl->banman;
}
AddrMan& PeerStack::Addrman() const {
  return *m_impl->addrman;
}
CTxMemPool& PeerStack::Mempool() const {
  return m_impl->mempool;
}
NetGroupManager& PeerStack::Netgroup() const {
  return m_impl->netgroup;
}

::node::Warnings& PeerStack::Warnings() const {
  return m_impl->warnings;
}

void PeerStack::Stop() {
  if (m_node) {
    m_node->SetTxRelay(nullptr);
    m_node->SetAggRelay(nullptr);
    m_node->SetReleaseBatchRelay(nullptr);
    m_node->SetReleaseBatchP2pFinished(nullptr);
    m_node->SetReleaseBatchPeerPenalty(nullptr);
    m_node = nullptr;
  }
  Impl& I = *m_impl;
  if (I.started) {
    I.live_mgr.SetSignalSink(nullptr);
    if (I.peerman)
      I.signals.UnregisterValidationInterface(I.peerman.get());
    if (I.connman) {
      I.connman->Interrupt();
      I.connman->Stop();
    }
  }
  I.scheduler.stop();
  if (I.scheduler_thread.joinable())
    I.scheduler_thread.join();
  if (I.started) {
    I.signals.FlushBackgroundCallbacks();
    I.started = false;
  }
}

}
