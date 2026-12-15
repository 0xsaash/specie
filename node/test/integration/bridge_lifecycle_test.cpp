// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_lifecycle_test: bridge state when a block is disconnected or the bridge cache is lost.
// The bridge is a cache derived from the chain: advanced on connect, rewound from a per-block snapshot
// on disconnect, and rebuilt from the chain when that snapshot is missing. This test covers the undo
// and rebuild directions on a chain that actually contains bridge operations.
// Undo of a release matters most, because a release splices a nullifier that makes it unrepeatable.
// A residue nullifier left after its block is disconnected freezes the legitimate re-release forever.
// A nullifier removed while its block is still on the chain permits replay and drains the reserve.
// Neither failure is visible to a forward-only test, and both need a reserve built from real chain
// history, since SeedBridgeForTest cannot produce nullifier history.
// Every step checks the reserve, the nullifier flags, the registry entry and bridgeRoot against
// literal expected values, with the 8 bps release fee and the coinbase that collects it. It also
// checks the K = 32 slot ceiling and the M = 4 batch limit, and a restart followed by a disconnect
// that has to rebuild the bridge from the chain.
// Cost: about 8 XMSS signatures and two restarts (about 12 s), so the test is marked slow.
#include <chainstate/block.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <node/node_context.hpp>
#include <tx/transaction.hpp>
#include <univalue.h>
#include <chain.h>
#include <sync.h>

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <memory>
#include <sstream>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::SpecieTransaction;
using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;

namespace {

int g_fail = 0;
void Check(bool c, const std::string& what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what.c_str());
  std::fflush(stdout);
  if (!c)
    ++g_fail;
}

Word Wd(uint8_t b) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(b + i);
  return w;
}

bool GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  if (!h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE))
    return false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      const auto ser = h.Serialize();
      std::copy(ser.begin(), ser.end(), blk.begin());
      return true;
    }
  }
  return false;
}

std::string Hex48(const Word& w) {
  static const char* k = "0123456789abcdef";
  std::string o;
  for (uint8_t b : w) {
    o.push_back(k[b >> 4]);
    o.push_back(k[b & 0xf]);
  }
  return o;
}

// Release fee below the first halving: 8 bps of gross (twice the 4 bps security fee), floored.
uint64_t ExpectedReleaseFee(uint64_t gross) {
  return gross * 8 / 10'000;
}

// Security fee below the first halving: 4 bps of the input sum, floored.
uint64_t ExpectedSecFee(uint64_t sum_in) {
  return sum_in * 4 / 10'000;
}

specie::tx::ReleaseWitness Witness() {
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = Wd(static_cast<uint8_t>(0x51 + i));
  return w;
}

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("bridge_lifecycle: reorg undo and cache rebuild, on a chain that actually carries bridge ops\n");

  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: an owner we can sign for");

  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-lifecycle";
  sfs::remove_all(dir);

  std::unique_ptr<specie::node::NodeContext> node;

  const auto open_node = [&]() {
    node = specie::node::NodeContext::Create("regtest", dir);
    if (!node->Startup())
      return false;
    if (!node->EnableMockProof())
      return false;
    node->SetAggproofEnforce(true);
    node->SetMiningOwner(owner);
    return true;
  };
  if (!open_node()) {
    std::printf("FAILED: node startup\n");
    return 1;
  }

  const auto mine_auto = [&]() {
    auto b = node->AssembleTemplateBlockBytes(owner);
    if (!b || !GrindTemplate(*b))
      return false;
    if (node->SubmitBlock(*b) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };
  const auto mine_with_witnesses = [&](const std::vector<specie::tx::BlockRelease>& rels,
                                       const std::vector<specie::tx::ReleaseWitness>& wits) {
    auto b = node->AssembleTemplateBlockBytesWithReleases(owner, rels, wits);
    if (!b || !GrindTemplate(*b))
      return false;
    if (node->SubmitBlock(*b) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };
  const auto mine_with_releases = [&](const std::vector<specie::tx::BlockRelease>& rels) {
    auto b = node->AssembleTemplateBlockBytesWithReleases(owner, rels, {Witness()});
    if (!b || !GrindTemplate(*b))
      return false;
    if (node->SubmitBlock(*b) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };

  constexpr int kRegtestMaturity = 8;
  Check(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2), "mine through the aggproof ramp");
  const int first_ours = node->Height() + 1;
  constexpr int kOurCoinbases = 8;
  for (int i = 0; i < kOurCoinbases + kRegtestMaturity + 1; ++i)
    if (!mine_auto()) {
      std::printf("FAILED: could not build the coinbase pool\n");
      return 1;
    }

  int next_cb = first_ours;
  const auto take_coinbase = [&]() {
    specie::tx::TxInput in{};
    const uint64_t h = static_cast<uint64_t>(next_cb++);
    in.amount = specie::tx::Emission(h);
    in.owner = owner;
    in.salt = specie::tx::CoinbaseSalt(h, 0);
    return in;
  };
  const auto sign_into = [&](SpecieTransaction& tx) {
    Word dig{};
    if (!specie::tx::Txid(tx, 3u, 0u, dig))
      return false;
    size_t n = 0;
    specie_sig_sign(seed.data(), dig.data(), nullptr, &n);
    std::vector<uint8_t> sig(n);
    if (specie_sig_sign(seed.data(), dig.data(), sig.data(), &n) != 1)
      return false;
    sig.resize(n);
    tx.inputs[0].sig = sig;
    return true;
  };
  constexpr uint64_t kExpiry = 1'000'000;
  uint8_t salt_seq = 0x80;
  const auto build_lock = [&](const Word& cid, uint64_t amt) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = kExpiry;
    t.inputs.push_back(take_coinbase());
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, Wd(0x50), Wd(salt_seq++)});
    t.a_lock = amt;
    t.chain_id = cid;
    t.mint_selector = 6;
    t.dest = Wd(0x60);
    t.nonce = Wd(0x61);
    sign_into(t);
    return t;
  };
  SpecieTransaction::RegParams kat_params;
  {
    std::ifstream f("conformance/tx_kats.json");
    if (!f.good()) {
      std::printf("FAILED: cannot open conformance/tx_kats.json\n");
      return 1;
    }
    std::stringstream ss;
    ss << f.rdbuf();
    UniValue j;
    if (!j.read(ss.str())) {
      std::printf("FAILED: tx_kats.json does not parse\n");
      return 1;
    }
    const UniValue& vs = j["vectors"];
    std::string hex;
    for (size_t i = 0; i < vs.size(); ++i)
      if (vs[i]["name"].get_str() == "bridge_register_1in1out")
        hex = vs[i]["serialized_hex"].get_str();
    std::vector<uint8_t> raw(hex.size() / 2);
    for (size_t i = 0; i < raw.size(); ++i)
      raw[i] = static_cast<uint8_t>(std::strtoul(hex.substr(i * 2, 2).c_str(), nullptr, 16));
    SpecieTransaction kat;
    if (hex.empty() || !specie::tx::Deserialize(raw, kat)) {
      std::printf("FAILED: KAT vector\n");
      return 1;
    }
    kat_params = kat.reg_params;
  }
  const auto build_register = [&](uint8_t anchor) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.expiry_height = kExpiry;
    t.inputs.push_back(take_coinbase());
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, Wd(0x40), Wd(salt_seq++)});
    t.reg_params = kat_params;
    t.reg_params.anchor_genesis = Wd(anchor);
    sign_into(t);
    return t;
  };
  const auto txid_of = [](const SpecieTransaction& t) {
    Word d{};
    specie::tx::Txid(t, 3u, 0u, d);
    return d;
  };
  const auto pool = [&](const SpecieTransaction& t) {
    return node->Mempool().Accept(t) == specie::mempool::AcceptResult::ACCEPTED;
  };
  const auto mine_named = [&](const std::vector<Word>& ids) {
    std::string h;
    if (node->GenerateBlock(owner, ids, h) != specie::node::NodeContext::MintOutcome::Connected)
      return false;
    node->WaitForProducerIdle();
    return true;
  };

  const auto regA = build_register(0x70);
  const Word cidA = specie::tx::RegParamsChainId(regA.reg_params);
  Check(pool(regA) && mine_named({txid_of(regA)}), "chain A registered on chain");
  constexpr uint64_t kFund = 2'000'000;
  const auto lockA = build_lock(cidA, kFund);
  Check(pool(lockA) && mine_named({txid_of(lockA)}), "chain A funded by a mined lock");
  Check(node->BridgeBalanceForTest(cidA) == kFund, "the reserve is the product of a real op-3");

  const uint64_t f_fee = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS);
  const auto release_of = [&](uint64_t gross, uint8_t nf) {
    specie::tx::BlockRelease r;
    r.chain_id = cidA;
    r.gross = gross;
    r.dest = Wd(0xD0);
    r.nf = Wd(nf);
    return r;
  };
  const auto refuses_release = [&](const specie::tx::BlockRelease& r) {
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    const int h_before = node->Height();
    auto b = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
    bool refused = !b.has_value();
    if (b) {
      if (!GrindTemplate(*b))
        return false;
      refused = node->SubmitBlock(*b) != O::CONNECTED;
    }
    return refused && node->BridgeBalanceForTest(cidA) == before && node->Height() == h_before;
  };

  const auto nf_spent = [&](const Word& cid, const Word& nf) {
    const auto e = node->GetBridgeEligibility(cid, {nf});
    return e.nullifiers_spent.size() == 1 && e.nullifiers_spent[0];
  };
  // Coinbase of the tip block must equal emission + security fees of its txs + the given release fees.
  const auto tip_coinbase_ok = [&](uint64_t release_fees) {
    specie::tx::BlockBody b;
    int h = 0;
    if (!node->GetBlockBody(node->BestBlockHashHex(), b, h))
      return false;
    uint64_t want = specie::tx::Emission(static_cast<uint64_t>(h)) + release_fees;
    for (const auto& t : b.txs) {
      uint64_t sin = 0;
      for (const auto& in : t.inputs)
        sin += in.amount;
      want += ExpectedSecFee(sin);
    }
    uint64_t got = 0;
    for (const auto& c : b.coinbase)
      got += c.amount;
    if (got != want)
      std::printf("      (coinbase %llu, expected %llu)\n",
                  static_cast<unsigned long long>(got),
                  static_cast<unsigned long long>(want));
    return got == want;
  };

  std::printf("\n== disconnecting a release block\n");
  constexpr uint64_t kGross = 50'000;
  const auto rel1 = release_of(kGross, 0x44);
  const uint64_t rel_h = static_cast<uint64_t>(node->Height()) + 1;
  specie::consensus::ReleaseEffect rel1_eff{};
  Check(specie::consensus::CheckRelease(rel1, rel_h, rel1_eff) == specie::consensus::ReleaseGateError::Ok,
        "release gate ok");
  Check(ExpectedReleaseFee(kGross) == 40 && rel1_eff.fee == 40 && rel1_eff.net == 49'960 && rel1_eff.gross == kGross,
        "release of 50,000 at 8 bps: fee 40, net 49,960 (ad valorem, not the flat F_FEE)");
  const Word coin1 = specie::consensus::DeriveReleasedCoin(49'960, Wd(0xD0), Wd(0x44));
  Check(coin1 == rel1_eff.coin, "the gate's coin is the coin of net 49,960");

  const uint64_t reserve_before = node->BridgeBalanceForTest(cidA);
  Check(reserve_before == kFund, "reserve before the release is exactly the funding lock, 2,000,000");
  const Word root_before_rel = node->BridgeRoot();
  Check(!nf_spent(cidA, rel1.nf), "the release nullifier is unspent before its block");
  Check(mine_with_releases({rel1}), "the release block connects");
  Check(node->BridgeBalanceForTest(cidA) == 1'950'000, "the reserve was debited GROSS: 2,000,000 - 50,000");
  Check(node->CoinIsLive(coin1.data()) == 1, "the released coin of net 49,960 is live");
  Check(tip_coinbase_ok(40), "the release block's coinbase took the 40-unit release fee");
  Check(nf_spent(cidA, rel1.nf), "the release nullifier is spent");
  Check(!(node->BridgeRoot() == root_before_rel), "bridgeRoot moved with the release");
  Check(refuses_release(rel1), "and while that block is on the chain, the replay is refused");

  Check(node->DisconnectTip(), "disconnect the release block");
  Check(node->BridgeBalanceForTest(cidA) == reserve_before,
        "the reserve is RESTORED — a disconnected release must give its value back to the pool");
  Check(!nf_spent(cidA, rel1.nf), "the nullifier is unspent again after the disconnect");
  Check(node->BridgeRoot() == root_before_rel, "bridgeRoot is back to its pre-release value");
  Check(node->CoinIsLive(coin1.data()) != 1,
        "and the released coin is gone from the coin state — it was minted by a block that no longer exists");

  Check(mine_auto(), "the node can still mine an ordinary block after the disconnect (control)");
  {
    auto probe = node->AssembleTemplateBlockBytesWithReleases(owner, {rel1}, {Witness()});
    std::printf("      (re-release probe: assembled=%d)\n", static_cast<int>(probe.has_value()));
  }
  Check(mine_with_releases({rel1}),
        "THE SAME RELEASE CAN BE RE-MINED — the nullifier was un-spliced by the disconnect. A residue "
        "here would freeze this release permanently, with every gate correctly reporting 'already spent'");
  Check(node->BridgeBalanceForTest(cidA) == 1'950'000, "and it debits the reserve exactly once, not twice");
  Check(node->CoinIsLive(coin1.data()) == 1, "the coin is live again, minted by the new block");
  Check(nf_spent(cidA, rel1.nf), "and the nullifier is spent again");
  (void)f_fee;

  Check(refuses_release(rel1),
        "and the replay is refused AGAIN — the undo restored the nullifier discipline, it did not "
        "trade a freeze for a permanent replay hole");

  std::printf("\n== disconnecting a block of K releases in four batches\n");
  std::vector<specie::tx::BlockRelease> rels_k;
  {
    const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
    for (uint32_t i = 0; i < K; ++i)
      rels_k.push_back(release_of(kGross + i, static_cast<uint8_t>(0xA0 + i)));
    std::vector<specie::tx::ReleaseWitness> wits;
    for (int b = 0; b < 4; ++b) {
      auto w = Witness();
      w.b_cnt = K / 4;
      wits.push_back(w);
    }
    const auto mine_k = [&]() {
      auto b = node->AssembleTemplateBlockBytesWithReleases(owner, rels_k, wits);
      if (!b || !GrindTemplate(*b))
        return false;
      if (node->SubmitBlock(*b) != O::CONNECTED)
        return false;
      node->WaitForProducerIdle();
      return true;
    };
    const uint64_t h = static_cast<uint64_t>(node->Height()) + 1;
    uint64_t sum = 0;
    uint64_t fees = 0;
    std::vector<Word> coins;
    bool gate_all = true;
    for (uint32_t i = 0; i < K; ++i) {
      const auto& r = rels_k[i];
      specie::consensus::ReleaseEffect eff{};
      const uint64_t net = 49'960 + i;
      gate_all = gate_all && specie::consensus::CheckRelease(r, h, eff) == specie::consensus::ReleaseGateError::Ok &&
                 eff.fee == 40 && eff.net == net;
      coins.push_back(specie::consensus::DeriveReleasedCoin(net, r.dest, r.nf));
      sum += r.gross;
      fees += ExpectedReleaseFee(r.gross);
    }
    Check(K == 32, "K is 32 bridge-op slots per block");
    Check(gate_all, "every one of the K gates passes with fee 40 and net 49,960 + i");
    Check(sum == 1'600'496 && fees == 1'280, "the K grosses sum to 1,600,496 and their fees to 1,280");
    const auto spent_count = [&]() {
      size_t n = 0;
      for (const auto& r : rels_k)
        n += nf_spent(cidA, r.nf) ? 1 : 0;
      return n;
    };

    const auto live = [&]() {
      size_t n = 0;
      for (const auto& c : coins)
        n += node->CoinIsLive(c.data()) == 1 ? 1 : 0;
      return n;
    };
    {
      // The over-ceiling and over-batch cases run while the reserve can back them, so only the
      // slot ceiling K or the batch limit M can be the reason for refusal.
      std::vector<specie::tx::BlockRelease> over;
      for (uint32_t i = 0; i <= K; ++i)
        over.push_back(release_of(25'000, static_cast<uint8_t>(0xC0 + i)));
      std::vector<specie::tx::ReleaseWitness> w4;
      for (int b = 0; b < 4; ++b) {
        auto w = Witness();
        w.b_cnt = (b == 3) ? K / 4 + 1 : K / 4;
        w4.push_back(w);
      }
      std::vector<specie::tx::BlockRelease> five;
      std::vector<specie::tx::ReleaseWitness> wit5;
      for (int b = 0; b < 5; ++b) {
        five.push_back(release_of(kGross, static_cast<uint8_t>(0x30 + b)));
        wit5.push_back(Witness());
      }
      const uint64_t bal = node->BridgeBalanceForTest(cidA);
      const int hh = node->Height();
      Check(bal >= 33 * 25'000 && bal >= 5 * kGross, "the reserve can back K+1 small releases and five 50,000 ones");
      Check(!node->AssembleTemplateBlockBytesWithReleases(owner, over, w4).has_value(),
            "K+1 releases split 8/8/8/9 over four batches: the node builds no template (slot ceiling K = 32)");
      Check(!node->AssembleTemplateBlockBytesWithReleases(owner, five, wit5).has_value(),
            "five batches of one release each: the node builds no template (at most M = 4 batches)");
      Check(node->BridgeBalanceForTest(cidA) == bal && node->Height() == hh, "and neither refusal changed state");
      five.pop_back();
      wit5.pop_back();
      Check(mine_with_witnesses(five, wit5), "four batches of one release each connect (M = 4 exactly)");
      bool four_spent = true;
      for (const auto& r : five)
        four_spent = four_spent && nf_spent(cidA, r.nf);
      Check(four_spent && node->BridgeBalanceForTest(cidA) == bal - 4 * kGross,
            "all four batch nullifiers are spent and the reserve fell by 200,000");
      Check(tip_coinbase_ok(4 * 40), "the coinbase took four release fees, 160");
    }
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    const Word root_before_k = node->BridgeRoot();
    Check(before >= sum, "the reserve can back all K releases");
    Check(mine_k(), "a block of K releases in four batches of K/4 connects");
    Check(node->BridgeBalanceForTest(cidA) == before - sum, "the reserve was debited the gross of all K");
    Check(live() == K, "all K released coins are live");
    Check(spent_count() == K, "all K nullifiers are spent");
    Check(tip_coinbase_ok(1'280), "the coinbase took all K release fees, 1,280");
    Check(refuses_release(rels_k[0]) && refuses_release(rels_k[K / 2]) && refuses_release(rels_k[K - 1]),
          "a release from the start, middle or end of that block cannot be replayed");

    Check(node->DisconnectTip(), "disconnect the K-release block");
    Check(node->BridgeBalanceForTest(cidA) == before, "the whole debit is restored, not part of it");
    Check(live() == 0, "and none of the K coins survives the disconnect");
    Check(spent_count() == 0, "and none of the K nullifiers stays spent");
    Check(node->BridgeRoot() == root_before_k, "bridgeRoot is back to its pre-block value");

    Check(mine_auto(), "control: an ordinary block still mines");
    Check(mine_k(), "the same K releases mine again: every nullifier, in every batch, was un-spliced");
    Check(node->BridgeBalanceForTest(cidA) == before - sum && live() == K && spent_count() == K,
          "debited once, all K coins live and all K nullifiers spent again");
  }

  std::printf("\n== disconnecting a lock block\n");
  {
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    Check(before == 149'504, "reserve before the lock: 2,000,000 - 50,000 - 200,000 - 1,600,496 = 149,504");
    const Word root_before_lock = node->BridgeRoot();
    const auto lk = build_lock(cidA, 300'000);
    Check(pool(lk) && mine_named({txid_of(lk)}), "a lock mines");
    Check(node->BridgeBalanceForTest(cidA) == 449'504, "the reserve is credited by a_lock: 449,504");
    Check(node->DisconnectTip(), "disconnect it");
    Check(node->BridgeBalanceForTest(cidA) == before && node->BridgeRoot() == root_before_lock,
          "straight after the disconnect the credit is gone and bridgeRoot is back");
    Check(mine_auto(), "control — the node still mines after the disconnect");
    Check(node->BridgeBalanceForTest(cidA) == before,
          "the credit is REVERSED — a reserve that kept a disconnected lock's value would be backed "
          "by a lock that never happened");
    if (!WITH_LOCK(::cs_main, return node->Mempool().Exists(txid_of(lk))))
      Check(pool(lk), "re-pool the disconnected lock");
    Check(mine_named({txid_of(lk)}) && node->BridgeBalanceForTest(cidA) == before + 300'000,
          "and re-mining the same lock re-credits exactly once");
  }

  std::printf("\n== disconnecting a registration block\n");
  {
    const auto regC = build_register(0x76);
    const Word cidC = specie::tx::RegParamsChainId(regC.reg_params);
    const Word root_before_reg = node->BridgeRoot();
    Check(!node->GetBridgeRegistrationDetails(cidC).registered, "chain C is unknown before its registration");
    Check(pool(regC) && mine_named({txid_of(regC)}), "chain C is registered");
    {
      const auto d = node->GetBridgeRegistrationDetails(cidC);
      Check(d.registered && d.balance == 0 && d.anchor == Hex48(Wd(0x76)) &&
                d.vk_commit == Hex48(kat_params.release_vk_commit) &&
                d.burn_contract == Hex48(kat_params.burn_contract),
            "the registry records C's anchor, release vk commitment and burn contract from the mined tx");
    }

    const auto lockC = build_lock(cidC, 400'000);
    Check(pool(lockC) && mine_named({txid_of(lockC)}), "and a lock into C mines");
    Check(node->BridgeBalanceForTest(cidC) == 400'000, "crediting C's reserve");

    Check(node->DisconnectTip(), "disconnect the lock");
    Check(node->BridgeBalanceForTest(cidC) == 0, "C's reserve is back to empty");
    Check(node->DisconnectTip(), "disconnect the registration itself");
    Check(!node->GetBridgeRegistrationDetails(cidC).registered && node->BridgeRoot() == root_before_reg,
          "C is unregistered again and bridgeRoot is back to its pre-registration value");

    const auto lockA_ctl = build_lock(cidA, 220'000);
    const uint64_t a_before = node->BridgeBalanceForTest(cidA);
    Check(pool(lockA_ctl) && mine_named({txid_of(lockA_ctl)}) && node->BridgeBalanceForTest(cidA) == a_before + 220'000,
          "control — a lock into the STILL-registered chain A mines by the same named path after both disconnects");

    if (!WITH_LOCK(::cs_main, return node->Mempool().Exists(txid_of(lockC))))
      Check(pool(lockC), "re-pool the lock into C");

    Check(!mine_named({txid_of(lockC)}),
          "and it can no longer be mined — the registration was UNDONE, not just emptied. A balance "
          "check cannot see this: an unregistered chain and a registered-but-empty one both read 0");

    if (!WITH_LOCK(::cs_main, return node->Mempool().Exists(txid_of(regC))))
      pool(regC);
    Check(mine_named({txid_of(regC)}), "re-register C");
    Check(mine_named({txid_of(lockC)}) && node->BridgeBalanceForTest(cidC) == 400'000,
          "and the very same lock mines again — the refusal was the missing registration, nothing else");
  }

  std::printf("\n== losing the bridge cache and rebuilding it from the chain\n");
  {
    const uint64_t bal_a = node->BridgeBalanceForTest(cidA);
    const Word root_before = node->BridgeRoot();
    const int height_before = node->Height();

    node.reset();
    const sfs::path bfile = dir / "bridge" / "bridge.dat";
    Check(sfs::exists(bfile), "the bridge cache exists on disk");
    sfs::remove(bfile);
    Check(!sfs::exists(bfile), "delete it — the node must now have nothing but the chain to go on");

    Check(open_node(), "the node restarts WITHOUT halting on the missing cache");
    Check(!node->HadFatalError(), "and without faulting");
    Check(node->Height() == height_before, "the chain is intact");
    Check(node->BridgeRoot() == root_before,
          "THE REBUILT bridgeRoot IS THE ONE THE HEADERS COMMITTED TO — this is the assertion that "
          "was missing: a rebuild that produced a different root is what the detect-and-refuse gate "
          "exists to catch, and nothing had ever shown the rebuild getting it RIGHT");
    Check(node->BridgeBalanceForTest(cidA) == bal_a, "reserves survived the rebuild");

    Check(refuses_release(rel1),
          "and a release already spent BEFORE the rebuild is still refused — the nullifier set was "
          "reconstructed, not silently emptied");
    Check(refuses_release(rels_k.back()), "including the last release of the K-release block");
    Check(mine_with_releases({release_of(kGross, 0x45)}),
          "while a FRESH release still works, so the rebuild did not simply refuse everything");
  }

  std::printf("\n== restart with the cache intact, then disconnect a release block\n");
  {
    // After a restart the per-block snapshots are gone, so this disconnect has to rebuild the
    // bridge from the chain up to the parent block.
    const auto rel = release_of(60'000, 0x46);
    const uint64_t bal_pre = node->BridgeBalanceForTest(cidA);
    const Word root_pre = node->BridgeRoot();
    const Word coin = specie::consensus::DeriveReleasedCoin(59'952, Wd(0xD0), Wd(0x46));
    Check(ExpectedReleaseFee(60'000) == 48, "release of 60,000: fee 48, net 59,952");
    Check(mine_with_releases({rel}), "a release of 60,000 connects");
    const Word root_post = node->BridgeRoot();
    const int h_post = node->Height();
    Check(node->BridgeBalanceForTest(cidA) == bal_pre - 60'000 && nf_spent(cidA, rel.nf) &&
              node->CoinIsLive(coin.data()) == 1,
          "reserve debited 60,000, nullifier spent, coin of net 59,952 live");

    node.reset();
    Check(open_node(), "the node restarts on its own datadir");
    Check(node->Height() == h_post && node->BridgeRoot() == root_post, "height and bridgeRoot survive the restart");
    Check(node->BridgeBalanceForTest(cidA) == bal_pre - 60'000 && nf_spent(cidA, rel.nf) && nf_spent(cidA, rel1.nf) &&
              node->CoinIsLive(coin.data()) == 1,
          "reserve, both nullifiers and the released coin survive the restart");
    const uint64_t rebuilds = node->BridgeRebuildCountForTest();
    Check(node->DisconnectTip(), "disconnect the release block after the restart");
    Check(node->BridgeRebuildCountForTest() - rebuilds == 1,
          "with no snapshot in memory, the disconnect rebuilt the bridge from the chain exactly once");
    Check(node->BridgeBalanceForTest(cidA) == bal_pre, "the reserve is restored to its pre-release value");
    Check(!nf_spent(cidA, rel.nf) && nf_spent(cidA, rel1.nf),
          "the disconnected release's nullifier is unspent; an older one stays spent");
    Check(node->BridgeRoot() == root_pre, "bridgeRoot equals its pre-release value");
    Check(node->CoinIsLive(coin.data()) != 1, "and the released coin is gone");
    // DisconnectTip invalidates the block, so mine a different block first: an identical re-mine in
    // the same second would hash to the invalidated block.
    Check(mine_auto(), "control: an ordinary block mines after the disconnect");
    Check(mine_with_releases({rel}) && node->BridgeBalanceForTest(cidA) == bal_pre - 60'000 && nf_spent(cidA, rel.nf),
          "the same release mines again and debits once");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
