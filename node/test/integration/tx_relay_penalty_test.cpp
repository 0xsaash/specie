// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test for the negative path of P2P tx relay (the tx analogue of the bad-block test).
// A peer that relays a consensus-invalid tx (bad signature, mutated amount, below-floor amount) is
// discouraged and disconnected, and the tx stays out of the mempool. A peer relaying the valid tx is
// not punished and the tx enters the mempool.
// The whole net path runs in-process over ConnmanTestMsg: TX message, message processing, mempool
// accept (invalid category), Misbehaving("bad-txns-invalid"), then disconnect on the send pass.
// Byte-specific rejects must drop only the supplying peer's candidate, so an honest announcer of the
// same txid is still asked for the tx without any new announcement.
// Each bad tx's mempool verdict is pinned (a dry-run accept) so the penalty is known to come from the
// intended rule, and a punished peer must be both disconnected and discouraged in the ban manager.
// Coin setup: the height-1 coinbase paid to the fixture owner is the spent coin; mining past coinbase
// maturity makes it live and takes the node out of initial block download.

#include "util/specie_net_testing_setup.h"

#include <tx/transaction.hpp>
#include <mempool/mempool.hpp>
#include "util/mempool_fixture.hpp"

#include <net.h>
#include <netmessagemaker.h>
#include <protocol.h>
#include <node/connection_types.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <netinet/in.h>
#include <vector>

using specie::test::SpecieRegTestingSetup;

namespace {
int g_fail = 0;
void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

using specie::tx::Word;

bool LoadFixture(const char* path, Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  while (f) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (!f)
      break;
    uint32_t n = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(n);
    f.read(reinterpret_cast<char*>(s.data()), n);
    if (!f)
      break;
    sigs.push_back(std::move(s));
  }
  return true;
}

// Adds a handshaked inbound tx-relay peer with a distinct address so discouragement can disconnect it.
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

// Delivers serialized tx bytes to the node as if from the peer, then runs the handler and send passes.
void RelayTx(SpecieRegTestingSetup& s, CNode& node, const std::vector<uint8_t>& txbytes) {
  std::atomic<bool> interrupt{false};
  s.connman->FlushSendBuffer(node);
  s.connman->ReceiveMsgFrom(node, NetMsg::Make(NetMsgType::TX, txbytes));
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->ProcessMessages(node, interrupt);
  }
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->SendMessages(node);
  }
}

bool MempoolHas(SpecieRegTestingSetup& s, const Word& id) {
  LOCK(::cs_main);
  return s.node->Mempool().Exists(id);
}

// The live mempool's verdict on the tx without admitting it.
specie::mempool::AcceptResult DryRunVerdict(SpecieRegTestingSetup& s, const std::vector<uint8_t>& bytes) {
  specie::tx::SpecieTransaction t;
  if (!specie::tx::Deserialize(bytes, t))
    return specie::mempool::AcceptResult::REJECT_STRUCTURE;
  LOCK(::cs_main);
  return s.node->Mempool().Accept(t, true);
}
using AR = specie::mempool::AcceptResult;

// Has the peer announce a txid via INV so the download tracker records it as a candidate source.
void AnnounceTx(SpecieRegTestingSetup& s, CNode& node, const uint256& wire_id) {
  s.connman->FlushSendBuffer(node);
  std::vector<CInv> inv{CInv(MSG_TX, wire_id)};
  (void)s.connman->ReceiveMsgFrom(node, NetMsg::Make(NetMsgType::INV, inv));
  std::atomic<bool> interrupt{false};
  LOCK(NetEventsInterface::g_msgproc_mutex);
  s.peerman->ProcessMessages(node, interrupt);
}

// Returns whether a GETDATA for the given 32-byte id was sent to the peer in the latest send round.
bool RequestedFrom(SpecieRegTestingSetup& s, CNode& node, const uint256& wire_id) {
  s.connman->FlushSendBuffer(node);
  {
    LOCK(NetEventsInterface::g_msgproc_mutex);
    s.peerman->SendMessages(node);
  }
  std::vector<uint8_t> sent;
  LOCK(node.cs_vSend);
  while (true) {
    const auto& [to_send, _more, _t] = node.m_transport->GetBytesToSend(false);
    if (to_send.empty())
      break;
    sent.insert(sent.end(), to_send.begin(), to_send.end());
    node.m_transport->MarkBytesSent(to_send.size());
  }
  for (const auto& msg : node.vSendMsg)
    sent.insert(sent.end(), msg.data.begin(), msg.data.end());
  return std::search(sent.begin(), sent.end(), wire_id.begin(), wire_id.end()) != sent.end();
}
}

int main() {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-txrelay-penalty";
  fs::remove_all(dir);

  SpecieRegTestingSetup s(dir);
  Check(s.node && s.node->Height() == 0, "regtest node up at genesis");

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  if (!LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) || sigs.empty()) {
    Check(false, "load node/test/fixtures/mempool_keys.bin");
    std::printf("\nFAILED: %d failure(s)\n", g_fail);
    return 1;
  }

  constexpr int REGTEST_MATURITY = 8;
  const int matured_tip = 1 + REGTEST_MATURITY;
  Check(s.node->ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}), "mined coin1 coinbase @ height 1");
  for (int hh = 2; hh <= matured_tip; ++hh)
    Check(s.node->ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}),
          "mined coinbase to mature coin1");
  Check(s.node->Height() == matured_tip, "tip at h1+MATURITY (coin1 now live)");
  Check(!s.chainman->IsInitialBlockDownload(), "node out of IBD (TX handler will process, not early-return)");

  CNode* bad = MakePeer(s, 0, 0x04030201);
  CNode* good = MakePeer(s, 1, 0x08070605);
  Check(bad->fSuccessfullyConnected && good->fSuccessfullyConnected, "two tx-relay peers handshaked");

  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  const std::vector<uint8_t> valid_bytes = specie::tx::Serialize(m.t1);
  Word valid_id{};
  specie::tx::Txid(m.t1, 3u, 0u, valid_id);

  specie::testfix::MechanicsTxs m2 = specie::testfix::BuildMechanicsTxs(owner);
  m2.t1.inputs[0].sig = sigs[0];
  m2.t1.inputs[0].sig[sigs[0].size() / 2] ^= 0xFF;
  const std::vector<uint8_t> bad_bytes = specie::tx::Serialize(m2.t1);

  std::printf("== peer relays a BAD-SIGNATURE tx -> discouraged + disconnected, tx not pooled ==\n");
  {
    Check(DryRunVerdict(s, bad_bytes) == AR::REJECT_SIGNATURE, "bad-signature tx verdict is REJECT_SIGNATURE");
    RelayTx(s, *bad, bad_bytes);
    Check(bad->fDisconnect, "sending peer disconnected (Misbehaving bad-txns-invalid)");
    Check(s.banman.IsDiscouraged(bad->addr), "sending peer's address DISCOURAGED");
    Check(!MempoolHas(s, valid_id), "the invalid tx did NOT enter the mempool");
    Check(s.node->Height() == matured_tip, "tip unmoved; node alive — tx-DoS is non-fatal");
    Check(!s.node->HadFatalError(), "node alive (no halt)");
  }

  std::printf("== two announcers + a MUTATED-AMOUNT copy -> per-peer drop, honest re-fetch (no re-announce) ==\n");
  {
    specie::testfix::MechanicsTxs mc = specie::testfix::BuildMechanicsTxs(owner);
    mc.t1.inputs[0].sig = sigs[0];
    // The floating output amount is not part of the txid: inflating it keeps the id and signature,
    // but breaks conservation, a byte-specific reject.
    mc.t1.outputs[0].amount = specie::testfix::COIN1_AMOUNT + 1000;
    const std::vector<uint8_t> mutated_bytes = specie::tx::Serialize(mc.t1);
    uint256 wire_id;
    std::memcpy(wire_id.begin(), valid_id.data(), 32);

    CNode* atk2 = MakePeer(s, 2, 0x0c0b0a09);
    CNode* hon2 = MakePeer(s, 3, 0x100f0e0d);
    Check(atk2->fSuccessfullyConnected && hon2->fSuccessfullyConnected, "two announcers handshaked");

    {
      Word mid{};
      specie::tx::Txid(mc.t1, 3u, 0u, mid);
      Check(mid == valid_id, "the mutated-amount copy keeps the valid txid");
    }
    Check(DryRunVerdict(s, mutated_bytes) == AR::REJECT_CONSERVATION,
          "mutated-amount tx verdict is REJECT_CONSERVATION");
    AnnounceTx(s, *atk2, wire_id);
    AnnounceTx(s, *hon2, wire_id);
    Check(RequestedFrom(s, *atk2, wire_id), "node requested the tx from the (attacker) announcer");

    RelayTx(s, *atk2, mutated_bytes);
    Check(atk2->fDisconnect, "mutated-amount peer disconnected (bad-txns-invalid)");
    Check(s.banman.IsDiscouraged(atk2->addr), "mutated-amount peer's address DISCOURAGED");
    Check(!MempoolHas(s, valid_id), "the mutated tx did NOT enter the mempool");

    Check(RequestedFrom(s, *hon2, wire_id),
          "honest announcer STILL requested after the mutated-amount reject (no re-announcement needed)");
    Check(!hon2->fDisconnect && !s.banman.IsDiscouraged(hon2->addr), "honest announcer not punished");

    s.peerman->FinalizeNode(*atk2);
    s.peerman->FinalizeNode(*hon2);
  }

  std::printf("== two announcers + a BELOW-FLOOR floating amount (last=0) -> per-peer drop, honest re-fetch ==\n");
  {
    specie::testfix::MechanicsTxs mf = specie::testfix::BuildMechanicsTxs(owner);
    mf.t1.inputs[0].sig = sigs[0];
    // This tx has new outputs and fee_max, so its txid differs from t1's and the fixture signature
    // does not verify for it. The floor check runs before signature verification, and the verdict pin
    // below confirms REJECT_FLOOR is the rule that fires. A generous fee_max stops the fee check from
    // pre-empting the floor check.
    mf.t1.fee_max = 1'000'000;
    mf.t1.outputs.clear();
    mf.t1.outputs.push_back({specie::testfix::COIN1_AMOUNT / 2, specie::testfix::Wd(0xF0), specie::testfix::Wd(0xF1)});
    mf.t1.outputs.push_back({0, specie::testfix::Wd(0xF2), specie::testfix::Wd(0xF3)});
    const std::vector<uint8_t> floor_bytes = specie::tx::Serialize(mf.t1);
    Word floor_id{};
    specie::tx::Txid(mf.t1, 3u, 0u, floor_id);
    uint256 floor_wire;
    std::memcpy(floor_wire.begin(), floor_id.data(), 32);

    CNode* atk3 = MakePeer(s, 4, 0x14131211);
    CNode* hon3 = MakePeer(s, 5, 0x18171615);
    Check(atk3->fSuccessfullyConnected && hon3->fSuccessfullyConnected, "two announcers handshaked (floor case)");

    Check(DryRunVerdict(s, floor_bytes) == AR::REJECT_FLOOR, "below-floor tx verdict is REJECT_FLOOR");
    AnnounceTx(s, *atk3, floor_wire);
    AnnounceTx(s, *hon3, floor_wire);
    Check(RequestedFrom(s, *atk3, floor_wire), "node requested the tx from the (attacker) announcer (floor case)");

    RelayTx(s, *atk3, floor_bytes);
    Check(atk3->fDisconnect, "below-floor-amount peer disconnected (bad-txns-invalid)");
    Check(s.banman.IsDiscouraged(atk3->addr), "below-floor-amount peer's address DISCOURAGED");
    Check(!MempoolHas(s, floor_id), "the below-floor tx did NOT enter the mempool");

    Check(RequestedFrom(s, *hon3, floor_wire),
          "honest announcer STILL requested after the below-floor-amount reject (no re-announcement needed)");
    Check(!hon3->fDisconnect && !s.banman.IsDiscouraged(hon3->addr), "honest announcer not punished (floor case)");

    s.peerman->FinalizeNode(*atk3);
    s.peerman->FinalizeNode(*hon3);
  }

  std::printf("== another peer relays the VALID tx -> not punished, tx lands in the mempool ==\n");
  {
    Check(DryRunVerdict(s, valid_bytes) == AR::ACCEPTED, "valid tx verdict is ACCEPTED");
    {
      LOCK(::cs_main);
      Check(s.node->Mempool().Size() == 0, "mempool empty before the valid relay (no bad copy was admitted)");
    }
    RelayTx(s, *good, valid_bytes);
    Check(!good->fDisconnect, "valid-tx peer NOT punished");
    Check(!s.banman.IsDiscouraged(good->addr), "valid-tx peer NOT discouraged");
    Check(MempoolHas(s, valid_id), "the valid tx entered the mempool (AcceptSpecieTx category 0)");
    {
      LOCK(::cs_main);
      specie::tx::SpecieTransaction got;
      Check(s.node->Mempool().Size() == 1 && s.node->Mempool().Get(valid_id, got) &&
                specie::tx::Serialize(got) == valid_bytes,
            "the mempool holds exactly the relayed tx, byte for byte");
    }
  }

  s.peerman->FinalizeNode(*bad);
  s.peerman->FinalizeNode(*good);
  s.connman->ClearTestNodes();
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
