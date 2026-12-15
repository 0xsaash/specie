// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// aggproof_failed_rounds_net_test: P2P-handler coverage for getaggproofinfo.failed_rounds.
// failed_rounds is the proof-starvation signal. The test drives PeerManagerImpl::ProcessMessages and
// SendMessages over ConnmanTestMsg with crafted GETAGGTIP, AGGPROOF and NOTFOUND messages, and checks
// that each terminal outcome updates the accounting on a live NodeContext (wired as IAggregateRelay):
//   - a solicited NOTFOUND(MSG_AGGPROOF) adds 1 (the network could not supply a proof)
//   - an unsolicited AGGPROOF adds 0 (exchange-once: discarded unverified)
//   - a solicited reply with an unknown ancestor adds 1 (no usable proof supplied)
//   - a solicited reply that cannot be verified (VK_UNAVAILABLE) adds 0 (a local fault, counted apart)
//   - a peer disconnecting while a GETAGGTIP is outstanding adds 1 (counted in FinalizeNode)
// Each case uses a fresh peer to avoid the per-peer pull backoff, and checks that exactly one GETAGGTIP
// went out on the wire first, so a "counts nothing" case cannot pass because no pull was issued.

#include "util/specie_net_testing_setup.h"

#include <consensus/consensus_constants.h>
#include <consensus/fold/aggregate_verifier.hpp>
#include <net.h>
#include <netmessagemaker.h>
#include <protocol.h>
#include <node/connection_types.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <uint256.h>

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <netinet/in.h>
#include <optional>
#include <vector>

using specie::test::SpecieRegTestingSetup;

namespace {
int g_fail = 0;
void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

struct AcceptingVerifier final : specie::consensus::fold::AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return 0;
  }
};
struct VkUnavailableVerifier final : specie::consensus::fold::AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return specie::consensus::fold::VK_UNAVAILABLE;
  }
};

CNode* MakePeer(SpecieRegTestingSetup& s, NodeId id, uint32_t ip_be) {
  in_addr ina{};
  ina.s_addr = ip_be;
  CAddress addr{CService{CNetAddr{ina}, 18444}, NODE_NONE};
  CNode* node = new CNode(id, nullptr, addr, 0, 0, CAddress(), "", ConnectionType::INBOUND, false, 0);
  s.connman->AddTestNode(*node);
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.connman->Handshake(*node, true, ServiceFlags(NODE_NETWORK), ServiceFlags(NODE_NETWORK), PROTOCOL_VERSION, true);
  }
  return node;
}

int64_t FailedRounds(SpecieRegTestingSetup& s) {
  return s.node->GetAggproofStatus().failed_rounds;
}

// Runs a send pass and returns how many GETAGGTIP messages are on the wire to the peer since it was
// created (the handshake's own send pass may already have issued the pull).
int FirePull(SpecieRegTestingSetup& s, CNode& peer) {
  auto sent = s.connman->CaptureSentMessages(peer);
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->SendMessages(peer);
  }
  const auto more = s.connman->CaptureSentMessages(peer);
  sent.insert(sent.end(), more.begin(), more.end());
  int n = 0;
  for (const auto& [type, payload] : sent)
    if (type == NetMsgType::GETAGGTIP)
      ++n;
  return n;
}
void Deliver(SpecieRegTestingSetup& s, CNode& peer, CSerializedNetMsg&& msg) {
  s.connman->FlushSendBuffer(peer);
  s.connman->ReceiveMsgFrom(peer, std::move(msg));
  std::atomic<bool> interrupt{false};
  LOCK(NetEventsInterface::g_msgproc_mutex);
  s.peerman->ProcessMessages(peer, interrupt);
}
}

int main() {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-failed-rounds-net";
  std::filesystem::remove_all(dir);
  SpecieRegTestingSetup s(dir);

  AcceptingVerifier accepting;
  s.node->SetAggregateVerifier(&accepting);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  if (!s.node->MineTo(LAG + 5)) {
    std::printf("FAIL: MineTo\n");
    return 1;
  }
  s.signals.SyncWithValidationInterfaceQueue();
  {
    LOCK(::cs_main);
    s.chainman->m_best_header = const_cast<::CBlockIndex*>(s.node->Chainstate().GetBestHeader());
  }

  const uint256 hint = WITH_LOCK(::cs_main, return s.node->Chainstate().ActiveTip()->GetBlockHash());

  const uint256 unknown = uint256::FromHex("00000000000000000000000000000000000000000000000000000000deadbeef").value();

  {
    CNode* p = MakePeer(s, 11, 0x0100007f);
    Check(FirePull(s, *p) == 1, "pull issued: one GETAGGTIP sent (NOTFOUND case)");
    const int64_t before = FailedRounds(s);
    Deliver(s, *p, NetMsg::Make(NetMsgType::NOTFOUND, std::vector<CInv>{CInv(MSG_AGGPROOF, hint)}));
    Check(FailedRounds(s) == before + 1, "solicited NOTFOUND counts one failed round");
    s.peerman->FinalizeNode(*p);
  }

  {
    CNode* p = MakePeer(s, 12, 0x0200007f);
    Check(FirePull(s, *p) == 1, "pull issued: one GETAGGTIP sent (exchange-once case)");
    const int64_t first_before = FailedRounds(s);
    Deliver(s, *p, NetMsg::Make(NetMsgType::AGGPROOF, unknown, std::vector<uint8_t>{0x01, 0x02}));
    Check(FailedRounds(s) == first_before + 1, "the first (solicited) reply is counted, so the pull was live");
    const int64_t before = FailedRounds(s);
    Deliver(s, *p, NetMsg::Make(NetMsgType::AGGPROOF, unknown, std::vector<uint8_t>{0x01, 0x02}));
    Check(FailedRounds(s) == before, "a second (unsolicited) reply counts nothing — exchange-once");
    s.peerman->FinalizeNode(*p);
  }

  {
    CNode* p = MakePeer(s, 13, 0x0300007f);
    Check(FirePull(s, *p) == 1, "pull issued: one GETAGGTIP sent (unknown-ancestor case)");
    const int64_t before = FailedRounds(s);
    Deliver(s, *p, NetMsg::Make(NetMsgType::AGGPROOF, unknown, std::vector<uint8_t>{0x01, 0x02}));
    Check(FailedRounds(s) == before + 1, "a solicited reply with an unknown ancestor counts one failed round");
    s.peerman->FinalizeNode(*p);
  }

  {
    CNode* p = MakePeer(s, 14, 0x0400007f);
    Check(FirePull(s, *p) == 1, "pull issued: one GETAGGTIP sent (disconnect case)");
    const int64_t before = FailedRounds(s);
    s.peerman->FinalizeNode(*p);
    Check(FailedRounds(s) == before + 1, "disconnect while a GETAGGTIP is outstanding counts one failed round");
  }

  {
    VkUnavailableVerifier vk_unavail;
    s.node->SetAggregateVerifier(&vk_unavail);
    uint256 known_anc;
    {
      LOCK(::cs_main);
      const ::CBlockIndex* tip = s.node->Chainstate().ActiveTip();
      known_anc = tip->GetAncestor(tip->nHeight - LAG)->GetBlockHash();
    }
    CNode* p = MakePeer(s, 15, 0x0500007f);
    Check(FirePull(s, *p) == 1, "pull issued: one GETAGGTIP sent (VK_UNAVAILABLE case)");
    const int64_t before = FailedRounds(s);
    Deliver(s, *p, NetMsg::Make(NetMsgType::AGGPROOF, known_anc, std::vector<uint8_t>{0x01, 0x02}));
    Check(FailedRounds(s) == before,
          "a reply we cannot verify (VK_UNAVAILABLE) is a LOCAL fault — not counted in failed_rounds");
    s.peerman->FinalizeNode(*p);
    s.node->SetAggregateVerifier(&accepting);
  }

  {
    uint256 live_best, mirror_anc;
    {
      LOCK(::cs_main);
      const ::CBlockIndex* live = s.node->Chainstate().GetBestHeader();
      live_best = live->GetBlockHash();
      const ::CBlockIndex* anc = live->GetAncestor(live->nHeight - 3);
      mirror_anc = anc->GetBlockHash();
      s.chainman->m_best_header = const_cast<::CBlockIndex*>(anc);
    }
    Check(live_best != mirror_anc, "non-vacuity: the two best-header values must actually differ");

    CNode* p = MakePeer(s, 16, 0x0600007f);
    const auto sent = s.connman->CaptureSentMessages(*p);

    std::optional<uint256> asked_for;
    size_t getaggtip_count = 0;
    for (const auto& [type, payload] : sent) {
      if (type != NetMsgType::GETAGGTIP)
        continue;
      ++getaggtip_count;
      Check(payload.size() == 32, "a GETAGGTIP payload is one 32-byte block hash");
      if (payload.size() == 32) {
        uint256 h;
        std::memcpy(h.begin(), payload.data(), 32);
        asked_for = h;
      }
    }
    Check(getaggtip_count == 1, "exactly one GETAGGTIP was SENT on the wire for a fresh peer");
    Check(asked_for.has_value() && *asked_for == live_best,
          "the GETAGGTIP names the branch the cursor side chose (the live best header), not the net "
          "shim's lagging mirror — the trigger must read the chain state, not the mirror");
    s.peerman->FinalizeNode(*p);

    {
      LOCK(::cs_main);
      s.chainman->m_best_header = const_cast<::CBlockIndex*>(s.node->Chainstate().GetBestHeader());
    }
  }

  s.connman->ClearTestNodes();
  s.node->SetAggregateVerifier(nullptr);
  std::filesystem::remove_all(dir);
  std::printf("%s\n", g_fail ? "aggproof_failed_rounds_net_test: FAILED" : "aggproof_failed_rounds_net_test: OK");
  return g_fail ? 1 : 0;
}
