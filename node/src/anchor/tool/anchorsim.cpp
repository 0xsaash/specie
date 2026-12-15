// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-anchorsim: simulation of Bitcoin-anchored finality using the real anchor code.
//
// Drives EncodeAnchorScript, ExtractAnchorsFromBlock and AnchorState with a mock Bitcoin chain
// (blocks shaped like `getblock 2`, carrying anchor OP_RETURNs) and a mock Specie chain.
// It checks that a node confirms its own validated chain against Bitcoin-timestamped anchors,
// advances a finality floor, ignores anchors with a wrong id, and refuses a reorg below the floor.
// Needs no Bitcoin node or network; exits non-zero if any scenario misbehaves, so it doubles as an
// integration test.

#include "anchor/anchor.h"
#include "anchor/anchor_watcher.h"

#include <script/script.h>
#include <uint256.h>
#include <univalue.h>
#include <util/strencodings.h>

#include <cstdint>
#include <cstdio>
#include <optional>
#include <string>
#include <vector>

using namespace specie::anchor;

namespace {
int g_fail = 0;
void Check(bool ok, const std::string& what) {
  std::printf("  [%s] %s\n", ok ? "ok " : "FAIL", what.c_str());
  if (!ok)
    ++g_fail;
}

AnchorId SpecieId(uint64_t h) {
  AnchorId r{};
  for (int i = 0; i < 32; ++i)
    r[i] = static_cast<uint8_t>((h * 2654435761u + i * 131u) & 0xff);
  return r;
}

UniValue MockBtcBlock(int64_t btc_height, int64_t confs, uint64_t H, const AnchorId& id) {
  UniValue block(UniValue::VOBJ);
  block.pushKV("height", btc_height);
  block.pushKV("confirmations", confs);
  UniValue txs(UniValue::VARR), tx(UniValue::VOBJ), vout(UniValue::VARR);
  tx.pushKV("txid", std::string(64, 'b'));
  for (int i = 0; i < 2; ++i) {
    UniValue o(UniValue::VOBJ), spk(UniValue::VOBJ);
    const CScript s = (i == 1) ? EncodeAnchorScript(H, id)
                               : (CScript() << OP_DUP << OP_HASH160 << std::vector<uint8_t>(20, 0x07) << OP_EQUALVERIFY
                                            << OP_CHECKSIG);
    spk.pushKV("hex", HexStr(s));
    o.pushKV("scriptPubKey", spk);
    vout.push_back(o);
  }
  tx.pushKV("vout", vout);
  txs.push_back(tx);
  block.pushKV("tx", txs);
  return block;
}
}

int main() {
  std::printf("specie-anchorsim: Bitcoin-anchored finality against the REAL anchor logic\n\n");

  const uint64_t validated_tip = 300;
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    if (h <= validated_tip)
      return SpecieId(h);
    return std::nullopt;
  };
  AnchorState node(0, 6);

  std::printf("Scenario 1 — honest anchoring advances the Bitcoin-final floor\n");
  {
    const UniValue btc = MockBtcBlock(800000, 10, 100, SpecieId(100));
    const auto found = ExtractAnchorsFromBlock(btc);
    Check(found.size() == 1, "extracted the anchor from the mock Bitcoin block");
    Ingest r = found.empty() ? Ingest::Conflict : node.Observe(found[0], id_at, validated_tip);
    Check(r == Ingest::Advanced, "anchor self-confirms (matches our validated id@100) -> Advanced");
    Check(node.FinalityFloor() == 100, "finality floor advanced to 100");
  }

  std::printf("\nScenario 2 — a DEEP REORG past the floor is rejected (the Blake3 attack, defeated)\n");
  {
    const bool allowed = node.ReorgAllowedTo(50);
    Check(!allowed, "reorg to height 50 REJECTED (would cross the Bitcoin-final floor 100)");
  }

  std::printf("\nScenario 3 — an attacker's WRONG-ID anchor is inert (no notary needed)\n");
  {
    const AnchorId wrong = SpecieId(999999);
    const UniValue btc_bad = MockBtcBlock(800010, 20, 150, wrong);
    const auto found = ExtractAnchorsFromBlock(btc_bad);
    Check(found.size() == 1, "attacker anchor is a well-formed OP_RETURN (extracts fine)");
    Ingest r = found.empty() ? Ingest::Advanced : node.Observe(found[0], id_at, validated_tip);
    Check(r == Ingest::Conflict, "wrong id != our validated id@150 -> Conflict (alert, NEVER auto-reorg)");
    Check(node.FinalityFloor() == 100, "floor UNCHANGED — the bad anchor is inert");
  }

  std::printf("\nScenario 4 — a SHALLOW anchor waits (Bitcoin confirmation-depth gate)\n");
  {
    const UniValue btc = MockBtcBlock(800020, 3, 200, SpecieId(200));
    const auto found = ExtractAnchorsFromBlock(btc);
    Ingest r = found.empty() ? Ingest::Advanced : node.Observe(found[0], id_at, validated_tip);
    Check(r == Ingest::NotDeepEnough, "only 3 Bitcoin confs (< 6) -> NotDeepEnough, wait");
    Check(node.FinalityFloor() == 100, "floor UNCHANGED until it buries deeper");
  }

  std::printf("\nScenario 5 — the RECENT (post-anchor) window still reorgs normally under Blake3\n");
  {
    Check(node.ReorgAllowedTo(120), "fork at height 120 (> floor 100) allowed — normal most-work choice");
    Check(node.ReorgAllowedTo(100), "fork AT the floor (keeps block 100) allowed");
    Check(!node.ReorgAllowedTo(99), "fork below the floor (would disconnect block 100) REJECTED");
  }

  std::printf("\nScenario 6 — later, a deeper honest anchor advances finality further\n");
  {
    const UniValue btc = MockBtcBlock(800030, 8, 250, SpecieId(250));
    const auto found = ExtractAnchorsFromBlock(btc);
    Ingest r = found.empty() ? Ingest::Conflict : node.Observe(found[0], id_at, validated_tip);
    Check(r == Ingest::Advanced && node.FinalityFloor() == 250, "floor advances 100 -> 250 on the next honest anchor");
  }

  std::printf("\n%s (%d check%s failed)\n",
              g_fail == 0 ? "ALL SCENARIOS PASSED" : "SCENARIOS FAILED",
              g_fail,
              g_fail == 1 ? "" : "s");
  return g_fail == 0 ? 0 : 1;
}
