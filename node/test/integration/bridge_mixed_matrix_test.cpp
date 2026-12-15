// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_mixed_matrix_test: bridge operations composed with ordinary transactions in mined blocks.
// Blocks are assembled from a real mempool, so feerate ranking, the K ceiling (the per-block limit on
// bridge operation slots), the unappliable-transaction filter and the release/tx split all interact.
// Bridge lock and register transactions occupy the trailing suffix: a suffix of them connects,
// and an ordinary tx after a bridge tx is refused. The fold order of a non-last bridge
// tx is pinned only as a primitive by the execution conformance vectors, not by block acceptance.
// A bridge tx must also never harm an ordinary one: an unappliable bridge tx can be pooled by anyone
// and competes in the same selection pass, so every mined block re-checks that no ordinary tx is lost.
// Chain state is chain-derived: registrations and locks are signed with a key generated here
// and mined. Chain A's reserve is tracked by a running ledger of literal deltas and checked after
// every case; releases are checked for the 8 bps fee, the coin of the net amount, the coinbase
// that collects the fee and the spent nullifier.
// Cost: about 55 s, so the test is marked slow.
#include <chainstate/block.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/block_transition.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <ledger/ledger_abi.h>
#include <consensus/exec_root.hpp>
#include <mempool/mempool.hpp>
#include <node/node_context.hpp>
#include <tx/transaction.hpp>
#include <rpc/node_rpc.hpp>
#include <rpc/server.h>
#include <rpc/request.h>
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

std::string W48Hex(const Word& w) {
  static const char* k = "0123456789abcdef";
  std::string o;
  for (uint8_t b : w) {
    o.push_back(k[b >> 4]);
    o.push_back(k[b & 0xf]);
  }
  return o;
}

Word W48(const std::string& hex) {
  Word w{};
  for (size_t i = 0; i < 48 && i * 2 + 1 < hex.size(); ++i)
    w[i] = static_cast<uint8_t>(std::strtoul(hex.substr(i * 2, 2).c_str(), nullptr, 16));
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

// Release fee below the first halving: 8 bps of gross, floored.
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
  std::printf("bridge_mixed_matrix: bridge ops composed with ordinary txs, and the ways that composition fails\n");

  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: an owner we can sign for");

  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-mixed-matrix";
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
  node->SetAggproofEnforce(true);  // spec: rule:aggproof
  node->SetMiningOwner(owner);

  const auto mine_auto = [&]() {
    auto bytes = node->AssembleTemplateBlockBytes(owner);
    if (!bytes || !GrindTemplate(*bytes))
      return false;
    if (node->SubmitBlock(*bytes) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };

  constexpr int kRegtestMaturity = 8;
  Check(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2), "mine through the aggproof ramp");

  const int first_ours = node->Height() + 1;
  constexpr int kOurCoinbases = 36;
  for (int i = 0; i < kOurCoinbases; ++i)
    if (!mine_auto()) {
      std::printf("FAILED: could not assemble our own coinbase block\n");
      return 1;
    }
  for (int i = 0; i < kRegtestMaturity + 1; ++i)
    if (!mine_auto()) {
      std::printf("FAILED: could not bury coinbases\n");
      return 1;
    }
  Check(node->Height() == first_ours + kOurCoinbases + kRegtestMaturity,
        "minted + matured a pool of coinbases whose key we hold");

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

  const auto ceiling_for = [](uint64_t sin) { return sin / 2; };
  const auto build_regular = [&]() {
    SpecieTransaction t;
    t.version = 1;
    t.expiry_height = kExpiry;
    t.inputs.push_back(take_coinbase());
    t.fee_max = ceiling_for(t.inputs[0].amount);
    t.outputs.push_back({0, Wd(0x40), Wd(salt_seq++)});
    sign_into(t);
    return t;
  };
  const auto build_lock = [&](const Word& cid, uint64_t amt) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = kExpiry;
    t.inputs.push_back(take_coinbase());
    t.fee_max = ceiling_for(t.inputs[0].amount);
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
    kat_params = kat.reg_params;
  }
  const auto build_register = [&](uint8_t anchor) {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.expiry_height = kExpiry;
    t.inputs.push_back(take_coinbase());
    t.fee_max = ceiling_for(t.inputs[0].amount);
    t.outputs.push_back({0, Wd(0x40), Wd(salt_seq++)});
    t.reg_params = kat_params;
    t.reg_params.anchor_genesis = Wd(anchor);
    sign_into(t);
    return t;
  };

  const auto Section = [&](const char* name) {
    const auto t = node->GetBlockTemplate(owner);
    std::printf("\n== %s   (height %d, baseFee %llu)\n",
                name,
                node->Height(),
                static_cast<unsigned long long>(t ? t->base_fee : 0));
    std::fflush(stdout);
  };

  const auto txid_of = [](const SpecieTransaction& t) {
    Word d{};
    specie::tx::Txid(t, 3u, 0u, d);
    return d;
  };
  const auto pool = [&](const SpecieTransaction& t) {
    return node->Mempool().Accept(t) == specie::mempool::AcceptResult::ACCEPTED;
  };
  const auto pooled = [&](const Word& id) { return WITH_LOCK(::cs_main, return node->Mempool().Exists(id)); };

  struct Mined {
    bool ok{false};
    specie::tx::BlockBody body;
    specie::node::NodeContext::BridgeMembership m;
  };
  const auto verify_block = [&](const std::string& label) {
    Mined r;
    int h = 0;
    const std::string hash = node->BestBlockHashHex();
    if (!node->GetBlockBody(hash, r.body, h)) {
      Check(false, label + ": body readable");
      return r;
    }
    r.m = node->GetBridgeMembership(hash);
    if (!(r.m.found && r.m.serveable)) {
      Check(false, label + ": membership serveable (" + r.m.reason + ")");
      return r;
    }
    const uint64_t ops = specie::consensus::CountBridgeOps(r.body);
    if (ops > specie::consensus::BridgeOpCeiling()) {
      Check(false, label + ": within K");
      return r;
    }
    if (r.m.leaves.size() != ops) {
      Check(false, label + ": one revealed leaf per bridge op");
      return r;
    }

    specie_exec::W12 acc = specie_exec::W12{};
    bool leaves_ok = true;
    for (const auto& L : r.m.leaves) {
      specie_exec::W12 a = specie_exec::W12{};
      a[0] = L.op_type;
      a[1] = L.tx_index;
      const uint32_t idx =
          (L.op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE || L.op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT)
              ? 0u
              : L.index;
      a[2] = idx & 0xFFFFu;
      a[3] = idx >> 16;
      if (L.op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT) {
        a[4] = static_cast<uint32_t>(L.gross & 0xFFFFu);
        a[5] = static_cast<uint32_t>((L.gross >> 16) & 0xFFFFu);
      }
      const specie_exec::W12 leaf = specie_exec::h2(a, specie::chainstate::WordToW12(W48(L.pair).data()));
      Word lw{};
      specie::chainstate::W12ToWord(leaf, lw.data());
      if (!(lw == W48(L.leaf)))
        leaves_ok = false;
      acc = specie_exec::h2(acc, leaf);
    }
    Word digest{};
    specie::chainstate::W12ToWord(acc, digest.data());
    const specie_exec::W12 bound = specie_exec::h2(specie::chainstate::WordToW12(W48(r.m.bridge_state_root).data()),
                                                   specie::chainstate::WordToW12(W48(r.m.bridge_op_digest).data()));
    Word bw{};
    specie::chainstate::W12ToWord(bound, bw.data());
    if (!leaves_ok || !(digest == W48(r.m.bridge_op_digest)) || !(bw == W48(r.m.bridge_root))) {
      Check(false, label + ": header binds the leaves a destination would fold");
      return r;
    }
    r.ok = true;
    return r;
  };

  const auto mine_named = [&](const std::vector<Word>& ids) {
    std::string hash;
    return node->GenerateBlock(owner, ids, hash) == specie::node::NodeContext::MintOutcome::Connected;
  };
  const auto count_version = [](const specie::tx::BlockBody& b, uint32_t v) {
    size_t n = 0;
    for (const auto& t : b.txs)
      if (t.version == v)
        ++n;
    return n;
  };
  const auto contains_txid = [&](const specie::tx::BlockBody& b, const Word& id) {
    for (const auto& t : b.txs)
      if (txid_of(t) == id)
        return true;
    return false;
  };

  Section("chain A: registered and funded on chain");
  const auto regA = build_register(0x70);
  const Word cidA = specie::tx::RegParamsChainId(regA.reg_params);
  Check(pool(regA), "the registration pools");
  Check(mine_named({txid_of(regA)}), "and mines");
  Check(node->BridgeBalanceForTest(cidA) == 0, "registered with an EMPTY reserve — a register is not a lock");

  constexpr uint64_t kFund = 2'000'000;
  const auto lockA = build_lock(cidA, kFund);
  Check(pool(lockA), "the funding lock pools");
  Check(mine_named({txid_of(lockA)}), "and mines");
  Check(node->BridgeBalanceForTest(cidA) == kFund, "the reserve is chain-derived — no SeedBridgeForTest here");
  // Expected reserve of chain A, kept by literal deltas and compared at the end of every case.
  uint64_t expA = kFund;
  const auto reserve_is = [&](const std::string& label) {
    const uint64_t got = node->BridgeBalanceForTest(cidA);
    if (got != expA)
      std::printf("      (reserve %llu, expected %llu)\n",
                  static_cast<unsigned long long>(got),
                  static_cast<unsigned long long>(expA));
    Check(got == expA, label + ": chain A reserve matches the running ledger");
  };
  const auto nf_spent = [&](const Word& nf) {
    const auto e = node->GetBridgeEligibility(cidA, {nf});
    return e.nullifiers_spent.size() == 1 && e.nullifiers_spent[0];
  };
  const auto coinbase_ok = [&](const specie::tx::BlockBody& b, uint64_t release_fees) {
    int h = 0;
    specie::tx::BlockBody tmp;
    if (!node->GetBlockBody(node->BestBlockHashHex(), tmp, h))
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

  Section("A — a bridge tx must be the block's LAST tx");
  {
    const auto r1 = build_regular();
    const auto r2 = build_regular();
    const auto lk = build_lock(cidA, 250'000);
    Check(pool(r1) && pool(r2) && pool(lk), "A/pos: three txs pool (two ordinary, one lock)");
    const Word i1 = txid_of(r1), i2 = txid_of(r2), il = txid_of(lk);
    const uint64_t before = node->BridgeBalanceForTest(cidA);

    Check(!mine_named({il, i1, i2}), "A/FIRST: a bridge tx FIRST is refused — an ordinary tx would follow it");
    Check(!mine_named({i1, il, i2}), "A/MIDDLE: a bridge tx in the MIDDLE is refused");
    Check(node->BridgeBalanceForTest(cidA) == before,
          "A/pos: the refusals applied NO state — the reserve is unchanged");
    Check(pooled(il) && pooled(i1) && pooled(i2), "A/pos: and consumed nothing — all three still pooled");

    Check(mine_named({i1, i2, il}), "A/LAST: the bridge tx LAST mines and connects");
    const auto v = verify_block("A/LAST");
    if (v.ok) {
      Check(v.body.txs.size() == 3,
            "A/LAST: all three txs are in the block — a bridge tx costs an ordinary one nothing");
      Check(v.body.txs.back().version == specie::consensus::TX_VERSION_BRIDGE_LOCK,
            "A/LAST: the bridge tx is the block's LAST tx");
      Check(
          v.m.leaves.size() == 1 && v.m.leaves[0].op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE &&
              v.m.leaves[0].tx_index == 3,
          "A/LAST: the op-3 leaf's tx_index is the FINAL (3rd) position — interleaved at tx order, not a hardcoded trailing one");
      Check(node->BridgeBalanceForTest(cidA) == before + 250'000, "A/LAST: the reserve moved by exactly a_lock");
    }
    expA += 250'000;
    reserve_is("A/LAST");
  }
  {
    const auto r1 = build_regular();
    const auto rg = build_register(0x72);
    const auto r2 = build_regular();
    const Word cidB = specie::tx::RegParamsChainId(rg.reg_params);
    Check(pool(r1) && pool(rg) && pool(r2), "A/register: three txs pool");
    const Word i1 = txid_of(r1), ir = txid_of(rg), i2 = txid_of(r2);
    Check(!mine_named({i1, ir, i2}), "A/register: a NON-last register is refused — the op-5 twin of the lock rule");
    Check(pooled(ir), "A/register: the refused register stays pooled");
    Check(mine_named({i1, i2, ir}), "A/register: the same register LAST connects");
    const auto v = verify_block("A/register/last");
    if (v.ok) {
      Check(v.body.txs.size() == 3, "A/register: both ordinary txs survived alongside it");
      Check(v.body.txs.back().version == specie::consensus::TX_VERSION_BRIDGE_REGISTER,
            "A/register: the register is the block's LAST tx");
      Check(v.m.leaves.size() == 1 && v.m.leaves[0].op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT &&
                v.m.leaves[0].tx_index == 3,
            "A/register: the op-5 leaf carries the FINAL position — register folds where lock folds");
      Check(!(cidB == cidA) && node->BridgeBalanceForTest(cidB) == 0,
            "A/register: a second chain is registered under a DERIVED id, with its own empty reserve");
      const auto d = node->GetBridgeRegistrationDetails(cidB);
      Check(d.registered && d.anchor == W48Hex(Wd(0x72)), "A/register: the registry holds chain B's anchor");
    }
    reserve_is("A/register");
  }

  Section("B — multiple bridge ops with ordinary txs under K=32");
  {
    const auto l1 = build_lock(cidA, 220'000);
    const auto l2 = build_lock(cidA, 230'000);
    const auto r1 = build_regular();
    const auto r2 = build_regular();
    Check(pool(l1) && pool(l2) && pool(r1) && pool(r2), "B/two-locks: two locks and two ordinary txs pool");
    const uint64_t bal_before = node->BridgeBalanceForTest(cidA);
    Check(mine_auto(), "B/two-locks: a block assembles from the mixed pool");
    const auto v = verify_block("B/two-locks");
    if (v.ok) {
      Check(count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_LOCK) == 2,
            "B/two-locks: BOTH locks are templated in one block under K=32");
      Check(contains_txid(v.body, txid_of(r1)) && contains_txid(v.body, txid_of(r2)),
            "B/two-locks: BOTH ordinary txs are mined alongside them");
      Check(!pooled(txid_of(l1)) && !pooled(txid_of(l2)), "B/two-locks: both locks cleared from pool");
      Check(node->BridgeBalanceForTest(cidA) == bal_before + 450'000,
            "B/two-locks: reserve credited sequentially by both locks");
    }
    expA += 450'000;
    reserve_is("B/two-locks");
  }
  {
    const auto lk = build_lock(cidA, 240'000);
    const auto rg = build_register(0x74);
    const auto r1 = build_regular();
    Check(pool(lk) && pool(rg) && pool(r1), "B/lock+register: a lock, a register and an ordinary tx pool");
    Check(mine_auto(), "B/lock+register: a block assembles");
    const auto v = verify_block("B/lock+register");
    if (v.ok) {
      Check(specie::consensus::CountBridgeOps(v.body) == 2,
            "B/lock+register: both register and lock fit in one K=32 block");
      Check(contains_txid(v.body, txid_of(r1)), "B/lock+register: the ordinary tx is mined alongside them");
      Check(!pooled(txid_of(lk)) && !pooled(txid_of(rg)), "B/lock+register: both bridge txs cleared from pool");
      const size_t n = v.body.txs.size();
      Check(n == 3 && v.body.txs[0].version == 1 &&
                v.body.txs[1].version == specie::consensus::TX_VERSION_BRIDGE_REGISTER &&
                v.body.txs[2].version == specie::consensus::TX_VERSION_BRIDGE_LOCK,
            "B/lock+register: block order is ordinary, register, lock");
      Check(v.m.leaves.size() == 2 && v.m.leaves[0].op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT &&
                v.m.leaves[0].tx_index == 2 && v.m.leaves[1].op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE &&
                v.m.leaves[1].tx_index == 3,
            "B/lock+register: the op-5 leaf sits at tx 2 and the op-3 leaf at tx 3");
      Check(node->GetBridgeRegistrationDetails(specie::tx::RegParamsChainId(rg.reg_params)).registered,
            "B/lock+register: the register took effect");
    }
    expA += 240'000;
    reserve_is("B/lock+register");
  }
  {
    const auto l1 = build_lock(cidA, 210'000);
    const auto l2 = build_lock(cidA, 210'000);
    Check(pool(l1) && pool(l2), "B/named: two locks pool");
    const uint64_t bal_before = node->BridgeBalanceForTest(cidA);
    Check(mine_named({txid_of(l1), txid_of(l2)}), "B/named: a 2-lock NAMED set connects in one block under K=32");
    Check(!pooled(txid_of(l1)) && !pooled(txid_of(l2)), "B/named: both consumed by the mined block");
    Check(node->BridgeBalanceForTest(cidA) == bal_before + 420'000, "B/named: reserve credited by both named locks");
    expA += 420'000;
    reserve_is("B/named");
  }

  Section("C — a permanently unappliable bridge tx in the pool");
  Word bad_id{};
  {
    Word unknown = cidA;
    unknown[0] ^= 0xFF;
    const auto bad = build_lock(unknown, 250'000);
    bad_id = txid_of(bad);
    const auto r1 = build_regular();
    const auto r2 = build_regular();
    Check(pool(bad),
          "C/wedge: the unregistered-chain lock is ADMITTED to the mempool (the mirror is not stricter than the gate)");
    Check(pool(r1) && pool(r2), "C/wedge: two ordinary txs pool alongside it");
    Check(mine_auto(), "C/wedge: the node still produces a block — a stranger's unmineable tx must not stop mining");
    const auto v = verify_block("C/wedge");
    if (v.ok) {
      Check(count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_LOCK) == 0,
            "C/wedge: the unappliable lock is NOT mined — the node never mints a block its own gate would refuse");
      Check(contains_txid(v.body, txid_of(r1)) && contains_txid(v.body, txid_of(r2)),
            "C/wedge: and the ordinary txs are mined anyway — they are not collateral");
      Check(v.body.txs.size() == 2, "C/wedge: the block holds exactly the two ordinary txs");
    }
    Check(!node->GetBridgeRegistrationDetails(unknown).registered, "C/wedge: the unknown chain stays unregistered");
    reserve_is("C/wedge");
  }
  {
    const auto good = build_lock(cidA, 260'000);
    const auto r1 = build_regular();
    Check(pooled(bad_id), "C/starve: the unappliable lock is still pooled (nothing evicts it)");
    Check(pool(good) && pool(r1), "C/starve: a VALID lock and an ordinary tx pool behind it");
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    Check(mine_auto(), "C/starve: a block assembles");
    const auto v = verify_block("C/starve");
    if (v.ok) {
      Check(
          contains_txid(v.body, txid_of(good)),
          "C/starve: the VALID lock is mined despite the unappliable one holding the queue — the filter is per-tx, not all-or-nothing");
      Check(!contains_txid(v.body, bad_id), "C/starve: and the unappliable one still is not");
      Check(contains_txid(v.body, txid_of(r1)), "C/starve: the ordinary tx rides along");
      Check(node->BridgeBalanceForTest(cidA) == before + 260'000, "C/starve: the reserve took the valid lock's credit");
    }
    expA += 260'000;
    reserve_is("C/starve");
  }

  {
    const auto dup = build_register(0x70);
    Check(specie::tx::RegParamsChainId(dup.reg_params) == cidA,
          "C/v3-dup: the duplicate derives the SAME chain_id — that is what makes it unappliable");
    const auto r1 = build_regular();
    Check(pool(dup), "C/v3-dup: the duplicate registration is ADMITTED to the mempool");
    Check(pool(r1), "C/v3-dup: an ordinary tx pools alongside it");
    Check(mine_auto(), "C/v3-dup: the node still produces a block");
    const auto v = verify_block("C/v3-dup");
    if (v.ok) {
      Check(count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_REGISTER) == 0,
            "C/v3-dup: the duplicate is NOT mined — a second registration of one chain would be refused "
            "by the node's own connect gate");
      Check(contains_txid(v.body, txid_of(r1)),
            "C/v3-dup: and the ordinary tx is mined anyway — the v3 arm is per-tx too");
    }
    {
      const auto d = node->GetBridgeRegistrationDetails(cidA);
      Check(d.registered && d.anchor == W48Hex(Wd(0x70)), "C/v3-dup: chain A's registry entry is unchanged");
    }
    reserve_is("C/v3-dup");
  }

  Section("D — releases composed with ordinary txs");
  const uint64_t f_fee = static_cast<uint64_t>(specie::consensus::F_FEE_UNITS);
  const auto mine_with_releases = [&](const std::vector<specie::tx::BlockRelease>& rels,
                                      const std::vector<specie::tx::ReleaseWitness>& wits) {
    auto b = node->AssembleTemplateBlockBytesWithReleases(owner, rels, wits);
    if (!b)
      return false;
    if (!GrindTemplate(*b))
      return false;
    if (node->SubmitBlock(*b) != O::CONNECTED)
      return false;
    node->WaitForProducerIdle();
    return true;
  };
  const auto make_release = [&](const Word& cid, uint64_t gross, uint8_t nf) {
    specie::tx::BlockRelease r;
    r.chain_id = cid;
    r.gross = gross;
    r.dest = Wd(0xD0);
    r.nf = Wd(nf);
    return r;
  };
  {
    const auto r1 = build_regular();
    const auto r2 = build_regular();
    Check(pool(r1) && pool(r2), "D/mixed: two ordinary txs pool");
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    const uint64_t rel_h = static_cast<uint64_t>(node->Height()) + 1;
    const auto rel = make_release(cidA, 50'000, 0x44);
    specie::consensus::ReleaseEffect rel_eff{};
    Check(specie::consensus::CheckRelease(rel, rel_h, rel_eff) == specie::consensus::ReleaseGateError::Ok,
          "D/mixed: release gate ok");
    Check(rel_eff.fee == 40 && rel_eff.net == 49'960 && ExpectedReleaseFee(50'000) == 40,
          "D/mixed: a 50,000 release pays 8 bps: fee 40, net 49,960");
    const Word coin = specie::consensus::DeriveReleasedCoin(49'960, Wd(0xD0), Wd(0x44));
    Check(!nf_spent(rel.nf), "D/mixed: the nullifier is unspent before the block");
    Check(mine_with_releases({rel}, {Witness()}),
          "D/mixed: a release-bearing block that also carries ordinary txs connects");
    const auto v = verify_block("D/mixed");
    if (v.ok) {
      Check(contains_txid(v.body, txid_of(r1)) && contains_txid(v.body, txid_of(r2)),
            "D/mixed: the ordinary txs are in the release block — a release does not displace them");
      Check(v.m.leaves.size() == 1 && v.m.leaves[0].op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT,
            "D/mixed: one op-4 leaf revealed");
      if (!v.m.leaves.empty())
        Check(
            v.m.leaves[0].tx_index == static_cast<uint32_t>(v.body.txs.size()),
            "D/mixed: the release's tx_index is the block's FINAL TX COUNT — it trails every tx-sourced op, and with ordinary txs present that count is not 0 or 1");
      Check(node->BridgeBalanceForTest(cidA) == before - 50'000, "D/mixed: the reserve fell by GROSS (50,000)");
      Check(node->CoinIsLive(coin.data()) == 1, "D/mixed: the released coin of net 49,960 is LIVE in the coin state");
      Check(nf_spent(rel.nf), "D/mixed: the nullifier is spent");
      Check(coinbase_ok(v.body, 40), "D/mixed: the coinbase is emission + security fees + the 40-unit release fee");
      Check(!v.m.leaves.empty() && v.m.leaves[0].gross == 50'000 && v.m.leaves[0].release_fee == 40 &&
                v.m.leaves[0].net == 49'960,
            "D/mixed: the revealed release leaf reports gross 50,000, fee 40, net 49,960");
    }
    expA -= 50'000;
    reserve_is("D/mixed");
  }
  {
    const auto lk = build_lock(cidA, 210'000);
    const auto r1 = build_regular();
    const auto rg = build_register(0x78);
    Check(pool(lk) && pool(r1) && pool(rg), "D/contend: a lock, a register and an ordinary tx pool");
    Check(mine_with_releases({make_release(cidA, 50'000, 0x45)}, {Witness()}),
          "D/contend: the release-bearing block assembles alongside a pooled lock and register under K=32");
    const auto v = verify_block("D/contend");
    if (v.ok) {
      Check(specie::consensus::CountBridgeOps(v.body) == 3 && v.body.releases.size() == 1 &&
                count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_LOCK) == 1 &&
                count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_REGISTER) == 1,
            "D/contend: the pooled lock, the register and the release fit in one K=32 block");
      Check(contains_txid(v.body, txid_of(r1)), "D/contend: the ordinary tx is unaffected");
      Check(v.body.txs.size() == 3 && v.body.txs[0].version == 1 &&
                v.body.txs[1].version == specie::consensus::TX_VERSION_BRIDGE_REGISTER &&
                v.body.txs[2].version == specie::consensus::TX_VERSION_BRIDGE_LOCK,
            "D/contend: v1, v3, v2 in that order, with the release in the payload");
      Check(v.m.leaves.size() == 3 && v.m.leaves[0].op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT &&
                v.m.leaves[0].tx_index == 2 && v.m.leaves[1].op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE &&
                v.m.leaves[1].tx_index == 3 && v.m.leaves[2].op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT &&
                v.m.leaves[2].tx_index == 3,
            "D/contend: leaves fold register (tx 2), lock (tx 3), then the release at the final tx count");
      Check(coinbase_ok(v.body, 40), "D/contend: the coinbase carries the 40-unit release fee");
    }
    expA += 210'000;
    expA -= 50'000;
    reserve_is("D/contend");
  }
  {
    // 31 releases fill all but one of the K = 32 slots, so only one of two pooled locks may join.
    std::vector<specie::tx::BlockRelease> rels;
    for (int i = 0; i < 31; ++i)
      rels.push_back(make_release(cidA, 25'000, static_cast<uint8_t>(0x10 + i)));
    std::vector<specie::tx::ReleaseWitness> wits;
    for (int b = 0; b < 4; ++b) {
      auto w = Witness();
      w.b_cnt = (b == 3) ? 7 : 8;
      wits.push_back(w);
    }
    const auto l1 = build_lock(cidA, 100'000);
    const auto l2 = build_lock(cidA, 100'000);
    Check(pool(l1) && pool(l2), "D/K-full: two locks pool");
    Check(ExpectedReleaseFee(25'000) == 20, "D/K-full: a 25,000 release pays 20");
    Check(mine_with_releases(rels, wits), "D/K-full: a block of 31 releases in four batches connects");
    const auto v = verify_block("D/K-full");
    if (v.ok) {
      Check(specie::consensus::CountBridgeOps(v.body) == 32 && v.body.releases.size() == 31 &&
                count_version(v.body, specie::consensus::TX_VERSION_BRIDGE_LOCK) == 1,
            "D/K-full: exactly one lock joined: 31 releases + 1 lock = K");
      Check(pooled(txid_of(l1)) != pooled(txid_of(l2)), "D/K-full: the other lock is still pooled");
      Check(coinbase_ok(v.body, 31 * 20), "D/K-full: the coinbase took 31 release fees, 620");
      size_t spent = 0;
      for (const auto& r : rels)
        spent += nf_spent(r.nf) ? 1 : 0;
      Check(spent == 31, "D/K-full: all 31 nullifiers are spent");
    }
    expA += 100'000;
    expA -= 31 * 25'000;
    reserve_is("D/K-full");
    Check(mine_auto() && !pooled(txid_of(l1)) && !pooled(txid_of(l2)), "D/K-full: the second lock mines next");
    expA += 100'000;
    reserve_is("D/K-full/next");
  }

  Section("E — release failure scenarios");
  const auto release_refused = [&](const std::vector<specie::tx::BlockRelease>& rels,
                                   const std::vector<specie::tx::ReleaseWitness>& wits,
                                   const std::string& label) {
    const uint64_t before = node->BridgeBalanceForTest(cidA);
    const int h_before = node->Height();
    auto b = node->AssembleTemplateBlockBytesWithReleases(owner, rels, wits);
    bool refused = !b.has_value();
    if (b) {
      if (!GrindTemplate(*b)) {
        Check(false, label + ": grind");
        return;
      }
      refused = node->SubmitBlock(*b) != O::CONNECTED;
    }
    Check(refused, label);
    Check(node->BridgeBalanceForTest(cidA) == before, label + " — and the reserve is untouched");
    Check(node->Height() == h_before, label + " — and no block was produced");
  };
  {
    const auto r1 = build_regular();
    Check(pool(r1), "E: an ordinary tx pools, to be checked for collateral damage after every refusal");

    Word unknown = cidA;
    unknown[0] ^= 0xFF;
    release_refused({make_release(unknown, 50'000, 0x50)},
                    {Witness()},
                    "E/unregistered: a release from a chain that was never registered is refused");

    release_refused(
        {make_release(cidA, static_cast<uint64_t>(specie::consensus::FLOOR_UNITS) - 1, 0x51)},
        {Witness()},
        "E/below-floor: a release below FLOOR is refused — it would mint dust that costs more to spend than it holds");

    release_refused({make_release(cidA, 21'015, 0x5A)},
                    {Witness()},
                    "E/fee-floor: gross 21,015 is refused — its 16-unit fee leaves net 20,999, one below FLOOR");

    release_refused({make_release(cidA, 2 * node->BridgeBalanceForTest(cidA), 0x52)},
                    {Witness()},
                    "E/underflow: a release of twice the reserve is refused — the pool cannot go negative");

    release_refused({make_release(cidA, node->BridgeBalanceForTest(cidA) + 1, 0x53)},
                    {Witness()},
                    "E/underflow-by-one: gross exceeding the reserve by ONE unit is refused");
    (void)f_fee;

    {
      std::vector<specie::tx::BlockRelease> over_k;
      for (int i = 0; i <= specie::consensus::MAX_BRIDGE_PROOFS; ++i)
        over_k.push_back(make_release(cidA, 25'000, static_cast<uint8_t>(0x60 + i)));
      auto w = Witness();
      w.b_cnt = static_cast<uint32_t>(over_k.size());
      release_refused(over_k, {w}, "E/over-K: one batch of K+1 releases is refused (a batch holds at most K)");
    }
    {
      std::vector<specie::tx::BlockRelease> over_k;
      for (int i = 0; i <= specie::consensus::MAX_BRIDGE_PROOFS; ++i)
        over_k.push_back(make_release(cidA, 25'000, static_cast<uint8_t>(0xB0 + i)));
      std::vector<specie::tx::ReleaseWitness> ws;
      for (int b = 0; b < 4; ++b) {
        auto w = Witness();
        w.b_cnt = (b == 3) ? 9 : 8;
        ws.push_back(w);
      }
      Check(node->BridgeBalanceForTest(cidA) >= over_k.size() * 25'000,
            "E/over-K: the reserve could back K+1 releases");
      Check(!node->AssembleTemplateBlockBytesWithReleases(owner, over_k, ws).has_value(),
            "E/over-K: K+1 releases split 8/8/8/9 over four batches build no template (slot ceiling K)");
    }

    release_refused({make_release(cidA, 50'000, 0x56), make_release(cidA, 50'000, 0x56)},
                    {Witness(), Witness()},
                    "E/same-nullifier: two releases sharing one nullifier are refused");

    release_refused({make_release(cidA, 50'000, 0x57)},
                    {},
                    "E/no-witness: a release with no batch witness covering it is refused");

    release_refused({make_release(cidA, 50'000, 0x58)},
                    {Witness(), Witness()},
                    "E/extra-witness: a witness with no release is refused for the same reason");

    Check(
        pooled(txid_of(r1)),
        "E: the ordinary tx survived EVERY refusal above — a bad release must not cost an unrelated payment its place");
    Check(mine_auto() && contains_txid(verify_block("E/after").body, txid_of(r1)),
          "E: and it mines normally once a valid block is built");
    reserve_is("E");
    const auto edge = make_release(cidA, 21'016, 0x5B);
    Check(mine_with_releases({edge}, {Witness()}), "E/fee-floor: gross 21,016 connects — fee 16, net exactly FLOOR");
    Check(node->CoinIsLive(specie::consensus::DeriveReleasedCoin(21'000, Wd(0xD0), Wd(0x5B)).data()) == 1,
          "E/fee-floor: the released coin holds exactly 21,000");
    expA -= 21'016;
    reserve_is("E/fee-floor");
  }

  Section("F — replay, and draining the reserve to exactly zero");
  {
    const auto rel = make_release(cidA, 50'000, 0x60);
    Check(mine_with_releases({rel}, {Witness()}), "F/replay: a fresh release connects");
    const uint64_t after = node->BridgeBalanceForTest(cidA);
    release_refused(
        {rel},
        {Witness()},
        "F/replay: the SAME release again is refused — the nullifier is spent, and repetition is how a reserve gets drained");
    Check(node->BridgeBalanceForTest(cidA) == after, "F/replay: the reserve did not move on the replay");
    expA -= 50'000;
    reserve_is("F/replay");
  }
  {
    const uint64_t reserve = node->BridgeBalanceForTest(cidA);
    const uint64_t drain_h = static_cast<uint64_t>(node->Height()) + 1;
    Check(reserve > f_fee + static_cast<uint64_t>(specie::consensus::FLOOR_UNITS),
          "F/drain: the reserve is above the floor to start with");
    const auto rel = make_release(cidA, reserve, 0x61);
    specie::consensus::ReleaseEffect drain_eff{};
    Check(reserve == expA, "F/drain: the reserve to drain is the running ledger's value");
    Check(specie::consensus::CheckRelease(rel, drain_h, drain_eff) == specie::consensus::ReleaseGateError::Ok,
          "F/drain: release gate ok");
    Check(drain_eff.fee == ExpectedReleaseFee(reserve) && drain_eff.net == reserve - ExpectedReleaseFee(reserve),
          "F/drain: the fee is 8 bps of the whole reserve");
    Check(mine_with_releases({rel}, {Witness()}), "F/drain: a release for gross == reserve connects");
    Check(node->BridgeBalanceForTest(cidA) == 0,
          "F/drain: the reserve is EXACTLY zero — gross accounting lands on the boundary");
    Check(
        node->CoinIsLive(
            specie::consensus::DeriveReleasedCoin(reserve - ExpectedReleaseFee(reserve), Wd(0xD0), Wd(0x61)).data()) ==
            1,
        "F/drain: and the recipient's coin of gross minus 8 bps is live");
    expA = 0;

    release_refused({make_release(cidA, static_cast<uint64_t>(specie::consensus::FLOOR_UNITS), 0x62)},
                    {Witness()},
                    "F/drain: a further release from the now-empty pool is refused");
  }
  {
    const auto lk = build_lock(cidA, 300'000);
    Check(pool(lk), "F/refund: a lock into the drained chain pools");
    Check(mine_auto(), "F/refund: and mines");
    Check(node->BridgeBalanceForTest(cidA) == 300'000,
          "F/refund: the drained pool refills — a drain empties the reserve, it does not retire the chain");
    Check(mine_with_releases({make_release(cidA, 50'000, 0x63)}, {Witness()}),
          "F/refund: and releases resume against the refilled reserve");
    expA = 300'000 - 50'000;
    reserve_is("F/refund");
  }

  {
    const std::string rel_hash = node->BestBlockHashHex();
    CRPCTable rpc;
    specie::rpc::RegisterNodeRpc(rpc);
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
    JSONRPCRequest req;
    req.context = node.get();
    req.strMethod = "getbridgemembership";
    req.params = UniValue(UniValue::VARR);
    req.params.push_back(rel_hash);
    UniValue jo(UniValue::VOBJ);
    try {
      jo = rpc.execute(req);
    } catch (const UniValue& e) {
      Check(false, std::string("G: getbridgemembership RPC threw: ") + e.write());
    }

    const UniValue& jl = jo["leaves"];
    bool saw_nonzero_release = false;
    specie_exec::W12 acc{};
    for (size_t i = 0; i < jl.size(); ++i) {
      const UniValue& e = jl[i];
      Check(e.exists("index"), "G: each RPC leaf publishes `index` (removing it breaks release reconstruction)");
      Check(e.exists("gross"), "G: each RPC leaf publishes `gross` (op-4 limbs 4/5)");
      const uint32_t op_type = static_cast<uint32_t>(e["op_type"].getInt<int>());
      const uint32_t txi = static_cast<uint32_t>(e["tx_index"].getInt<int>());
      const uint32_t idx = static_cast<uint32_t>(e["index"].getInt<int64_t>());
      const uint64_t gross = static_cast<uint64_t>(e["gross"].getInt<int64_t>());
      const Word pairw = W48(e["pair"].get_str());
      specie_exec::W12 a{};
      a[0] = op_type;
      a[1] = txi;
      a[2] = idx & 0xFFFFu;
      a[3] = idx >> 16;
      if (op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT) {
        a[4] = static_cast<uint32_t>(gross & 0xFFFFu);
        a[5] = static_cast<uint32_t>((gross >> 16) & 0xFFFFu);
      }
      Word lw{};
      specie::chainstate::W12ToWord(specie_exec::h2(a, specie::chainstate::WordToW12(pairw.data())), lw.data());
      Check(lw == W48(e["leaf"].get_str()), "G: JSON leaf reconstructs from [op_type, tx_index, index, gross, pair]");
      if (op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT && idx != 0) {
        saw_nonzero_release = true;
        specie_exec::W12 a0{};
        a0[0] = op_type;
        a0[1] = txi;
        Word l0{};
        specie::chainstate::W12ToWord(specie_exec::h2(a0, specie::chainstate::WordToW12(pairw.data())), l0.data());
        Check(!(l0 == W48(e["leaf"].get_str())),
              "G: the release index is load-bearing — leaf != reconstruct-without-index");
      }
      acc = specie_exec::h2(acc, specie::chainstate::WordToW12(W48(e["leaf"].get_str()).data()));
    }
    Word jd{};
    specie::chainstate::W12ToWord(acc, jd.data());
    Check(jd == W48(jo["bridge_op_digest"].get_str()), "G: the JSON leaves fold to the JSON bridge_op_digest");
    specie_exec::W12 bbnd =
        specie_exec::h2(specie::chainstate::WordToW12(W48(jo["bridge_state_root"].get_str()).data()),
                        specie::chainstate::WordToW12(W48(jo["bridge_op_digest"].get_str()).data()));
    Word jbr{};
    specie::chainstate::W12ToWord(bbnd, jbr.data());
    Check(jbr == W48(jo["bridge_root"].get_str()),
          "G: reconstructed root == getbridgemembership bridge_root (self-consistent)");

    static constexpr size_t OFF_BRIDGE_HEX = 236 * 2;
    JSONRPCRequest hreq;
    hreq.context = node.get();
    hreq.strMethod = "getblockheader";
    hreq.params = UniValue(UniValue::VARR);
    hreq.params.push_back(rel_hash);
    hreq.params.push_back(false);
    std::string header_hex;
    try {
      header_hex = rpc.execute(hreq).get_str();
    } catch (const UniValue& e) {
      Check(false, std::string("G: getblockheader threw: ") + e.write());
    }
    const std::string header_bridgeroot =
        header_hex.size() >= OFF_BRIDGE_HEX + 96 ? header_hex.substr(OFF_BRIDGE_HEX, 96) : std::string();
    Check(!header_bridgeroot.empty() && jbr == W48(header_bridgeroot),
          "G: reconstructed bridge_root == the raw HEADER bridgeRoot (getblockheader @ offset 236, independent fetch)");
    Check(jo["bridge_root"].get_str() == header_bridgeroot,
          "G: getbridgemembership bridge_root == the raw header's committed bridgeRoot");

    Check(saw_nonzero_release, "G: the checked block carried a NONZERO-slot release — the load-bearing path ran");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
