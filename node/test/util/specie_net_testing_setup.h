// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// SpecieRegTestingSetup: the net test harness, the Specie analog of Bitcoin's RegTestingSetup.
// It assembles the node graph (chainstate manager, mempool, addrman, banman, peer manager,
// validation signals and a ConnmanTestMsg in-process message injector) over a live NodeContext
// with the real chain state manager, coin state and body store. It mirrors the production peer
// stack wiring, with CConnman replaced by ConnmanTestMsg and the members exposed to tests.
// The including translation unit must be compiled with the p2p shim include directory before src,
// so <validation.h>, <txmempool.h> and <primitives/block.h> resolve to the shims.
#ifndef SPECIE_TEST_UTIL_NET_TESTING_SETUP_H
#define SPECIE_TEST_UTIL_NET_TESTING_SETUP_H

#include "net.h"

#include <node/node_context.hpp>
#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>
#include <kernel/cs_main.h>
#include <cstring>

#include <validation.h>
#include <txmempool.h>
#include <node/blockstorage.h>
#include <net_processing.h>
#include <netgroup.h>
#include <addrman.h>
#include <banman.h>
#include <chainparams.h>
#include <chainparamsbase.h>
#include <scheduler.h>
#include <node/warnings.h>
#include <validationinterface.h>
#include <util/thread.h>

#include <chainstate/chainstate_manager.hpp>
#include <chainstate/chain_signal_sink.hpp>
#include <chainstate/body_store.hpp>
#include <kernel/types.h>
#include <chainstate/chainparams.hpp>

#include <filesystem>
#include <memory>
#include <thread>

namespace specie::test {

// Forwards live chainstate tip events to ValidationSignals, as the production peer stack does.
struct ChainSignalBridge final : specie::chainstate::IChainSignalSink {
  ::node::BlockManager& blockman;
  ValidationSignals& signals;
  ChainSignalBridge(::node::BlockManager& bm, ValidationSignals& s) : blockman(bm), signals(s) {}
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
  void OnUpdatedBlockTip(const ::CBlockIndex& new_tip, const ::CBlockIndex* fork, bool is_initial_download) override {
    signals.UpdatedBlockTip(&new_tip, fork, is_initial_download);
  }
};

// Owns a live regtest node plus the vendored net graph built over it.
struct SpecieRegTestingSetup {
  // Declaration order is construction order: later members hold references to earlier ones.
  std::unique_ptr<specie::node::NodeContext> node;

  ::node::Warnings warnings;
  CTxMemPool mempool;
  ::node::BlockManager blockman;
  std::unique_ptr<ChainstateManager> chainman;
  NetGroupManager netgroup{NetGroupManager::NoAsmap()};
  AddrMan addrman;
  BanMan banman;
  CScheduler scheduler;
  ValidationSignals signals;
  std::unique_ptr<ConnmanTestMsg> connman;
  std::unique_ptr<PeerManager> peerman;
  std::unique_ptr<ChainSignalBridge> signal_bridge;
  std::thread scheduler_thread;

  explicit SpecieRegTestingSetup(const std::filesystem::path& datadir)
      : warnings(), mempool(CTxMemPool::Options{}), blockman(), addrman(netgroup, false, 0),
        banman(datadir / "banlist", nullptr, 24 * 60 * 60), signals(std::make_unique<SerialTaskRunner>(scheduler)) {
    node = specie::node::NodeContext::Create("regtest", datadir);
    node->Startup();

    blockman.BindLive(node->Chainstate(), node->Bodies());
    chainman = std::make_unique<ChainstateManager>(node->Chainstate(), blockman);
    chainman->ActiveChainstate().m_mempool = &mempool;

    // Binds the shim mempool to the live mempool so net tx handlers reach it; unbound, every tx is
    // rejected as malformed and a relay test cannot tell invalid from unbound.
    auto* nc = node.get();
    mempool.BindSpecie({
        .accept = [nc](const std::vector<uint8_t>& bytes, uint256& out_txid) -> int {
          AssertLockHeld(::cs_main);
          specie::tx::SpecieTransaction t;
          if (!specie::tx::Deserialize(bytes, t))
            return -1;
          specie::tx::Word id{};
          if (specie::tx::Txid(t, 3u, 0, id))
            std::memcpy(out_txid.begin(), id.data(), 32);
          using A = specie::mempool::AcceptResult;
          return specie::mempool::RejectNetCategory(nc->Mempool().Accept(t));
        },
        .get_bytes = [nc](const uint256& txid, std::vector<uint8_t>& out) -> bool {
          AssertLockHeld(::cs_main);
          specie::tx::Word id{};
          std::memcpy(id.data(), txid.begin(), 32);
          specie::tx::SpecieTransaction t;
          if (!nc->Mempool().Get(id, t))
            return false;
          out = specie::tx::Serialize(t);
          return true;
        },
        .have = [nc](const uint256& txid) -> bool {
          AssertLockHeld(::cs_main);
          specie::tx::Word id{};
          std::memcpy(id.data(), txid.begin(), 32);
          return nc->Mempool().Exists(id);
        },
        .txids = [nc]() -> std::vector<uint256> {
          AssertLockHeld(::cs_main);
          std::vector<uint256> out;
          for (const auto& w : nc->Mempool().Txids()) {
            uint256 u;
            std::memcpy(u.begin(), w.data(), 32);
            out.push_back(u);
          }
          return out;
        },
    });

    SelectBaseParams(chainman->GetParams().GetChainType());
    SetGlobalChainParams(MakeSpecieChainParams(node->Chainstate().GetParams()));
    chainman->SetBlockSubmitter([this](const std::vector<uint8_t>& bytes, bool min_pow_checked, bool force_processing) {
      return node->SubmitBlock(bytes, min_pow_checked, force_processing);
    });
    chainman->SetChainActivator([this]() { return node->ActivateBestChain(); });
    chainman->SetValidationSignals(&signals);

    connman = std::make_unique<ConnmanTestMsg>(0x1337u, 0x1337u, addrman, netgroup, chainman->GetParams(), true);
    PeerManager::Options opts{};
    opts.aggregate_relay = node.get();
    peerman = PeerManager::make(*connman, addrman, &banman, *chainman, mempool, warnings, opts);

    CConnman::Options copts;
    copts.m_msgproc = peerman.get();
    copts.m_banman = &banman;
    copts.m_local_services = ServiceFlags(NODE_NETWORK);
    copts.nSendBufferMaxSize = 1000 * 1000;
    copts.nReceiveFloodSize = 1000 * 1000;
    connman->Init(copts);

    signals.RegisterValidationInterface(peerman.get());

    signal_bridge = std::make_unique<ChainSignalBridge>(blockman, signals);
    node->Chainstate().SetSignalSink(signal_bridge.get());

    scheduler_thread = std::thread(util::TraceThread, "scheduler", [this] { scheduler.serviceQueue(); });
  }

  ~SpecieRegTestingSetup() {
    node->Chainstate().SetSignalSink(nullptr);
    scheduler.stop();
    if (scheduler_thread.joinable())
      scheduler_thread.join();
    signals.FlushBackgroundCallbacks();
    if (peerman)
      signals.UnregisterValidationInterface(peerman.get());
  }
};

}

#endif
