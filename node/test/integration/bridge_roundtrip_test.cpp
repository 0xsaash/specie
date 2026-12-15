// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_roundtrip_test: a bridge-out lock built entirely on chain, then opened as a destination
// chain would open it.
//
// Other bridge tests fund the reserve out of band, so getbridgemembership cannot replay the chain
// to the header's bridgeRoot and refuses. Here the state is built by ordinary paths
// (mempool, assemble, grind, SubmitBlock), so the membership triple is derivable over a real leaf.
//
// Steps: mine to an owner whose key the test holds; a signed BRIDGE_REGISTER (op-5); a signed
// BRIDGE_LOCK (op-3) that funds the reserve and adds a lock leaf; open that leaf against the header;
// then an op-4 release (coin minted, reserve debited gross, release leaf openable, replayed

#include <chainstate/block_transition.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/exec_root.hpp>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <node/fee_assembly.hpp>
#include <node/node_context.hpp>
#include <tx/transaction.hpp>
#include <uint256.h>
#include <chainstate/pow.hpp>
#include <chainstate/block.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chain.h>
#include <sync.h>

#include <array>
#include <sstream>
#include <fstream>
#include <univalue.h>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <memory>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::SpecieTransaction;
using specie::tx::Word;

namespace {

int g_fail = 0;
void Check(bool c, const char* what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what);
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

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("bridge_roundtrip: on-chain register -> lock -> destination-side membership\n");

  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: an owner we can sign for");

  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-roundtrip";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  if (!node->Startup()) {
    std::printf("FAILED: node startup\n");
    return 1;
  }
  if (!node->EnableMockProof()) {
    std::printf("FAILED: EnableMockProof (regtest only)\n");
    return 1;
  }
  node->SetAggproofEnforce(true);
  node->SetMiningOwner(owner);

  const auto mine_one = [&]() {
    auto bytes = node->AssembleTemplateBlockBytes(owner);
    if (!bytes)
      return false;
    if (!GrindTemplate(*bytes))
      return false;
    if (node->SubmitBlock(*bytes) != specie::chainstate::BlockSubmitOutcome::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };

  constexpr int kRegtestMaturity = 8;
  Check(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2), "mine through the aggproof ramp");
  const int first_ours = node->Height() + 1;
  constexpr int kOurCoinbases = 5;
  for (int i = 0; i < kOurCoinbases; ++i)
    Check(mine_one(), "assemble a block whose coinbase pays an owner WE hold the key for");
  for (int i = 0; i < kRegtestMaturity + 1; ++i)
    Check(mine_one(), "bury it past coinbase maturity");

  const auto coinbase_at = [&](uint64_t h) {
    specie::tx::TxInput in{};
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
  const uint64_t reg_height = static_cast<uint64_t>(node->Height() + 1);
  SpecieTransaction reg;
  reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  reg.expiry_height = kExpiry;
  reg.inputs.push_back(coinbase_at(static_cast<uint64_t>(first_ours)));
  {
    const uint64_t sin = reg.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, reg.version, 1, 1);
    const uint64_t sec = specie_sec_fee(reg_height, sin);
    reg.fee_max = realized * 1000 + sec + 1000;
    const uint64_t burn = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
    reg.outputs.push_back({sin - burn - realized - sec, Wd(0x40), Wd(0x41)});
  }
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
    if (hex.empty()) {
      std::printf("FAILED: no bridge_register_1in1out vector\n");
      return 1;
    }
    std::vector<uint8_t> raw(hex.size() / 2);
    for (size_t i = 0; i < raw.size(); ++i)
      raw[i] = static_cast<uint8_t>(std::strtoul(hex.substr(i * 2, 2).c_str(), nullptr, 16));
    SpecieTransaction kat;
    if (!specie::tx::Deserialize(raw, kat)) {
      std::printf("FAILED: KAT vector does not deserialize\n");
      return 1;
    }
    reg.reg_params = kat.reg_params;
  }
  const Word chain_id = specie::tx::RegParamsChainId(reg.reg_params);
  Check(sign_into(reg), "sign the v3 registration with our key");
  {
    SpecieTransaction bad_sig = reg;
    bad_sig.inputs[0].sig[bad_sig.inputs[0].sig.size() / 2] ^= 0x01;
    Check(node->Mempool().Accept(bad_sig) == specie::mempool::AcceptResult::REJECT_SIGNATURE,
          "a registration with one signature bit flipped is refused as a bad signature");
    SpecieTransaction bad_params = reg;
    bad_params.reg_params.staleness_window += 1;
    Check(node->Mempool().Accept(bad_params) == specie::mempool::AcceptResult::REJECT_SIGNATURE,
          "a registration whose params changed after signing is refused as a bad signature");
    Check(node->Mempool().Size() == 0, "neither forged registration is pooled");
  }
  Check(!node->GetBridgeRegistrationDetails(chain_id).registered, "the chain is unknown before its registration");
  {
    const auto ar = node->Mempool().Accept(reg);

    Check(ar == specie::mempool::AcceptResult::ACCEPTED, "the registration is ADMITTED to the mempool");
  }
  Check(mine_one(), "and mines into a block");
  Check(node->BridgeBalanceForTest(chain_id) == 0,
        "the chain is registered ON CHAIN with an empty reserve — no SeedBridgeForTest anywhere in this file");
  {
    const auto d = node->GetBridgeRegistrationDetails(chain_id);
    Check(d.registered && d.anchor == Hex48(reg.reg_params.anchor_genesis) &&
              d.vk_commit == Hex48(reg.reg_params.release_vk_commit) &&
              d.burn_contract == Hex48(reg.reg_params.burn_contract),
          "the registry holds the signed anchor, release vk commitment and burn contract");
  }

  constexpr uint64_t kLockAmt = 300'000;
  SpecieTransaction lock;
  lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  lock.expiry_height = kExpiry;
  lock.inputs.push_back(coinbase_at(static_cast<uint64_t>(first_ours + 1)));
  {
    const uint64_t sin = lock.inputs[0].amount;
    const uint64_t lh = static_cast<uint64_t>(node->Height() + 1);
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, lock.version, 1, 1);
    const uint64_t sec = specie_sec_fee(lh, sin);
    lock.fee_max = realized * 1000 + sec + 1000;
    lock.outputs.push_back({sin - kLockAmt - realized - sec, Wd(0x50), Wd(0x51)});
  }
  lock.a_lock = kLockAmt;
  lock.chain_id = chain_id;
  lock.mint_selector = 6;
  lock.dest = Wd(0x60);
  lock.nonce = Wd(0x61);
  Check(sign_into(lock), "sign the v2 lock with our key");
  {
    const auto ar = node->Mempool().Accept(lock);
    Check(ar == specie::mempool::AcceptResult::ACCEPTED, "the lock is ADMITTED to the mempool");
  }
  Check(mine_one(), "and mines into a block");
  Check(node->BridgeBalanceForTest(chain_id) == kLockAmt,
        "the LOCK credited the reserve ON CHAIN — the state the membership triple is replayed from");

  const std::string lock_block = node->BestBlockHashHex();

  const auto m = node->GetBridgeMembership(lock_block);
  Check(m.found && m.serveable,
        "the node SERVES membership for a chain-derived block — the replay reproduced the header");
  if (!m.serveable)
    std::printf("      reason: %s\n", m.reason.c_str());

  Check(m.leaves.size() == 1u, "exactly one bridge-op leaf is revealed");
  Check(!m.leaves.empty() && m.leaves[0].op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE,
        "the revealed leaf is the op-3 LOCK — what a destination is looking for");

  const auto W48 = [](const std::string& hex) {
    Word w{};
    for (size_t i = 0; i < 48 && i * 2 + 1 < hex.size(); ++i)
      w[i] = static_cast<uint8_t>(std::stoul(hex.substr(i * 2, 2), nullptr, 16));
    return w;
  };

  specie_exec::W12 acc{};
  for (const auto& L : m.leaves) {
    specie_exec::W12 a{};
    a[0] = L.op_type;
    a[1] = L.tx_index;
    const uint32_t idx =
        (L.op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE || L.op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT)
            ? 0u
            : L.index;
    a[2] = idx & 0xFFFFu;
    a[3] = idx >> 16;
    const specie_exec::W12 leaf = specie_exec::h2(a, specie::chainstate::WordToW12(W48(L.pair).data()));
    Word lw{};
    specie::chainstate::W12ToWord(leaf, lw.data());
    Check(lw == W48(L.leaf), "each revealed leaf == h2(op_word[op_type,tx_index,idx_lo,idx_hi,0^8], pair)");
    acc = specie_exec::h2(acc, leaf);
  }
  Word folded{};
  specie::chainstate::W12ToWord(acc, folded.data());
  Check(folded == W48(m.bridge_op_digest),
        "the revealed leaves FOLD BACK to the committed bridge_op_digest — NON-VACUOUSLY, over one real "
        "op-3 leaf. This is what makes the revelation binding rather than a claim the node could fabricate");

  const specie_exec::W12 rebound = specie_exec::h2(specie::chainstate::WordToW12(W48(m.bridge_state_root).data()),
                                                   specie::chainstate::WordToW12(W48(m.bridge_op_digest).data()));
  Word rebound_w{};
  specie::chainstate::W12ToWord(rebound, rebound_w.data());
  Check(rebound_w == W48(m.bridge_root),
        "bridgeRoot == h2(bridgeStateRoot, bridge_op_digest) — the destination's binding check");

  {
    const Word lock_mint = lock.derived_mint_commitment();
    const specie_exec::W12 want_pair =
        specie_exec::h2(specie::chainstate::WordToW12(specie::tx::LockWord(kLockAmt).data()),
                        specie::chainstate::WordToW12(lock_mint.data()));
    Word want_w{};
    specie::chainstate::W12ToWord(want_pair, want_w.data());
    Check(!m.leaves.empty() && want_w == W48(m.leaves[0].pair),
          "the revealed pair IS h2(lock_word, mint_commitment) — the destination finds its own mint here");
  }

  const auto build_lock = [&](uint64_t cb_height, const Word& cid, uint64_t amt) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = kExpiry;
    t.inputs.push_back(coinbase_at(cb_height));
    const uint64_t sin = t.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, t.version, 1, 1);
    const uint64_t sec = specie_sec_fee(cb_height, sin);
    t.fee_max = realized * 1000 + sec + 1000;
    t.outputs.push_back({sin - amt - realized - sec, Wd(0x50), Wd(0x51)});
    t.a_lock = amt;
    t.chain_id = cid;
    t.mint_selector = 6;
    t.dest = Wd(0x60);
    t.nonce = Wd(0x61);
    sign_into(t);
    return t;
  };

  {
    Word unknown = chain_id;
    unknown[0] ^= 0xFF;
    const auto bad = build_lock(static_cast<uint64_t>(first_ours + 2), unknown, kLockAmt);
    const auto ar = node->Mempool().Accept(bad);
    std::printf("      (unregistered lock: mempool AcceptResult=%d, pool size=%zu)\n",
                static_cast<int>(ar),
                node->Mempool().Size());
    {
      auto t = node->AssembleTemplateBlockBytes(owner);
      std::printf("      (assemble with it pooled: has_value=%d)\n", static_cast<int>(t.has_value()));
    }
    const int before = node->Height();
    const bool mined_ok = mine_one();
    specie::tx::BlockBody b;
    int bh = 0;
    size_t locks_in_block = 0;
    if (mined_ok && node->GetBlockBody(node->BestBlockHashHex(), b, bh))
      for (const auto& t : b.txs)
        if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
          ++locks_in_block;
    Check(locks_in_block == 0,
          "a lock into an UNREGISTERED chain never reaches a mined block — refused by the mempool or "
          "withheld by assembly, never minted into a block this node's own gate would reject");
    Check(node->Height() == before + 1, "and the node still makes forward progress (it mines WITHOUT it)");
    (void)ar;
  }

  {
    const uint64_t bal_before = node->BridgeBalanceForTest(chain_id);
    const auto l1 = build_lock(static_cast<uint64_t>(first_ours + 3), chain_id, kLockAmt);
    const auto l2 = build_lock(static_cast<uint64_t>(first_ours + 4), chain_id, kLockAmt);
    Check(node->Mempool().Accept(l1) == specie::mempool::AcceptResult::ACCEPTED, "first lock pooled");
    Check(node->Mempool().Accept(l2) == specie::mempool::AcceptResult::ACCEPTED, "second lock pooled");
    Check(mine_one(), "a block assembles with two locks pooled");
    specie::tx::BlockBody b;
    int bh = 0;
    size_t n_locks = 0;
    if (node->GetBlockBody(node->BestBlockHashHex(), b, bh))
      for (const auto& t : b.txs)
        if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
          ++n_locks;
    Check(n_locks == 2, "under K=32 both pooled locks mine in the same block");
    Check(bal_before == 300'000 && node->BridgeBalanceForTest(chain_id) == 900'000,
          "and both locks credit the reserve: 300,000 + 2 * 300,000 = 900,000");
  }

  constexpr uint64_t kGross = 50'000;
  specie::tx::BlockRelease rel;
  rel.chain_id = chain_id;
  rel.gross = kGross;
  rel.dest = Wd(0xD0);
  rel.nf = Wd(0x44);
  specie::tx::ReleaseWitness wit;
  wit.proof = std::vector<uint8_t>(256, 0xAB);
  wit.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    wit.params[i] = Wd(static_cast<uint8_t>(0x51 + i));

  const uint64_t reserve_before = node->BridgeBalanceForTest(chain_id);
  const uint64_t rel_h = static_cast<uint64_t>(node->Height()) + 1;
  specie::consensus::ReleaseEffect rel_eff{};
  Check(specie::consensus::CheckRelease(rel, rel_h, rel_eff) == specie::consensus::ReleaseGateError::Ok,
        "release gate ok");
  Check(rel_eff.fee == 40 && rel_eff.net == 49'960, "a 50,000 release pays 8 bps: fee 40, net 49,960");
  const auto nf_spent = [&]() {
    const auto e = node->GetBridgeEligibility(chain_id, {rel.nf});
    return e.nullifiers_spent.size() == 1 && e.nullifiers_spent[0];
  };
  Check(!nf_spent(), "the release nullifier is unspent before the release block");

  {
    auto rb = node->AssembleTemplateBlockBytesWithReleases(owner, {rel}, {wit});
    Check(rb.has_value(), "the node assembles a release-bearing template against the on-chain reserve");
    if (rb) {
      Check(GrindTemplate(*rb), "grind it");
      Check(node->SubmitBlock(*rb) == specie::chainstate::BlockSubmitOutcome::CONNECTED,
            "and the RELEASE block CONNECTS — value returning from the foreign chain");
    }
  }

  Check(node->BridgeBalanceForTest(chain_id) == reserve_before - kGross && reserve_before == 900'000,
        "the reserve fell by GROSS: 900,000 - 50,000");

  const Word released = specie::consensus::DeriveReleasedCoin(49'960, rel.dest, rel.nf);
  Check(node->CoinIsLive(released.data()) == 1, "the released coin of net 49,960 is LIVE in the coin state");
  Check(nf_spent(), "the release nullifier is spent");
  {
    specie::tx::BlockBody b;
    int bh = 0;
    uint64_t cb = 0;
    if (node->GetBlockBody(node->BestBlockHashHex(), b, bh))
      for (const auto& c : b.coinbase)
        cb += c.amount;
    uint64_t sec = 0;
    for (const auto& t : b.txs)
      for (const auto& in : t.inputs)
        sec += in.amount * 4 / 10'000;
    Check(bh > 0 && cb == specie::tx::Emission(static_cast<uint64_t>(bh)) + sec + 40,
          "the release block's coinbase is emission + security fees + the 40-unit release fee");
  }

  {
    const auto rm = node->GetBridgeMembership(node->BestBlockHashHex());
    Check(rm.found && rm.serveable, "membership serves the RELEASE block as well");
    Check(rm.leaves.size() == 1u && rm.leaves[0].op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT,
          "and reveals the op-4 RELEASE leaf");
    Check(rm.leaves.size() == 1u && rm.leaves[0].gross == kGross && rm.leaves[0].release_fee == 40 &&
              rm.leaves[0].net == 49'960 && rm.leaves[0].nf == Hex48(rel.nf),
          "the release leaf reports gross 50,000, fee 40, net 49,960 and its nullifier");
  }

  {
    auto rb2 = node->AssembleTemplateBlockBytesWithReleases(owner, {rel}, {wit});
    bool refused = !rb2.has_value();
    if (rb2) {
      Check(GrindTemplate(*rb2), "grind the replay");
      refused = node->SubmitBlock(*rb2) != specie::chainstate::BlockSubmitOutcome::CONNECTED;
    }
    Check(refused, "a REPLAYED nullifier is refused — either unassemblable or rejected at connect");
    Check(node->BridgeBalanceForTest(chain_id) == 850'000, "and the reserve stays 850,000");
  }

  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
