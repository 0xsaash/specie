// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_real_fold_test: a real specie-proverd daemon folds a real bridge block.
// A real daemon folds the registration and a subsequent block containing two signed locks.
// Read the connected block back to check both transaction IDs, then mine past its height plus
// AGG_LAG and require aggregate coverage of that block. A release needs a foreign burn proof.
// SPECIE_PROVERD selects the daemon and SPECIE_FOLD_CACHE_DIR persists its verifying-key bake.
// The test exits 0 with a skip message if the daemon is unavailable.

#include <chain.h>
#include <sync.h>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/prover_client.hpp>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <node/node_context.hpp>
#include <node/node_fold_client.hpp>
#include <tx/transaction.hpp>

#include <array>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <memory>
#include <set>
#include <sstream>
#include <univalue.h>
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

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("bridge_real_fold: register + two locks through a REAL specie-proverd\n");

  constexpr uint32_t kFri = 0;  // The node checks the daemon against the production regtest key.

  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: an owner we can sign for");

  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-real-fold";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  if (!node->Startup()) {
    std::printf("FAILED: node startup\n");
    return 1;
  }

  auto client = specie::consensus::fold::MakeProverDaemonClient(node->SigningNetworkId(), kFri, node->RingDepth());
  if (!client || !client->ok()) {
    std::printf("SKIP: no specie-proverd reachable (set SPECIE_PROVERD=/path/to/specie-proverd and, to "
                "persist the VK bake, SPECIE_FOLD_CACHE_DIR). This wiring check needs a real daemon.\n");
    return 0;
  }
  node->SetOwnedAggregateVerifier(specie::consensus::fold::MakeVerifierClient(client));
  node->BuildProducerEnv();
  node->SetFoldClient(std::make_unique<specie::node::NodeFoldClient>(client));
  node->SetProve(true);
  node->SetAggproofEnforce(true);
  node->SetMiningOwnerFixed(owner);
  std::printf("  real specie-proverd up (fri=%u, ring_depth=%u) — folding for real\n", kFri, node->RingDepth());

  const int first_ours = node->Height() + 1;
  const int maturity = 1 << node->RingDepth();
  Check(node->MineTo(first_ours + 2 + maturity), "mine three coinbases to our key and mature them past the ramp");
  if (g_fail)
    return 1;

  const auto coinbase_at = [&](uint64_t h) {
    specie::tx::TxInput in{};
    in.amount = specie::tx::Emission(h);
    in.owner = owner;
    in.salt = specie::tx::CoinbaseSalt(h, 0);
    return in;
  };
  for (int i = 0; i < 3; ++i) {
    const auto in = coinbase_at(static_cast<uint64_t>(first_ours + i));
    Word commitment{};
    Check(specie::tx::Commitment(in.amount, in.owner, in.salt, commitment) && node->CoinIsLive(commitment.data()) == 1,
          "the funding coinbase is live");
  }
  if (g_fail)
    return 1;

  const auto mined_ids = [&](uint8_t version) {
    specie::tx::BlockBody body;
    int height = -1;
    Check(node->GetBlockBody(node->BestBlockHashHex(), body, height) && height == node->Height(),
          "read the connected block");
    std::set<Word> ids;
    for (const auto& tx : body.txs) {
      Word id{};
      if (tx.version == version && specie::tx::Txid(tx, node->SigningNetworkId(), height, id))
        ids.insert(id);
    }
    return ids;
  };

  const auto sign_into = [&](SpecieTransaction& tx, uint64_t height, Word& dig) {
    if (!specie::tx::Txid(tx, node->SigningNetworkId(), height, dig))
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
  const auto reg_template = node->GetBlockTemplate(owner);
  Check(reg_template.has_value(), "read the candidate height and base fee for registration");
  if (!reg_template)
    return 1;
  const int reg_height = reg_template->height;
  SpecieTransaction reg;
  reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  reg.expiry_height = kExpiry;
  reg.inputs.push_back(coinbase_at(static_cast<uint64_t>(first_ours)));
  {
    const uint64_t sin = reg.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(reg_template->base_fee, reg.version, 1, 1);
    const uint64_t sec = specie_sec_fee(reg_height, sin);
    reg.fee_max = realized + sec;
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
  Word reg_id{};
  Check(sign_into(reg, reg_height, reg_id), "sign the v3 registration");
  const auto admit = [&](const SpecieTransaction& tx) {
    LOCK(::cs_main);
    return node->Mempool().Accept(tx) == specie::mempool::AcceptResult::ACCEPTED;
  };
  Check(admit(reg), "registration admitted to mempool");
  if (g_fail)
    return 1;
  Check(node->MineTo(reg_height), "mine the REGISTER (op-5) block");
  Check(mined_ids(reg.version) == std::set<Word>{reg_id}, "the signed registration occurs in the connected block");
  if (g_fail)
    return 1;
  const int reg_block = node->Height();

  constexpr uint64_t kLockAmt = 300'000;
  std::set<Word> expected_locks;
  const auto lock_template = node->GetBlockTemplate(owner);
  Check(lock_template.has_value(), "read the candidate height and base fee for both locks");
  if (!lock_template)
    return 1;
  const int lock_height = lock_template->height;
  for (uint8_t i = 0; i < 2; ++i) {
    SpecieTransaction lock;
    lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    lock.expiry_height = kExpiry;
    lock.inputs.push_back(coinbase_at(static_cast<uint64_t>(first_ours + 1 + i)));
    const uint64_t sin = lock.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(lock_template->base_fee, lock.version, 1, 1);
    const uint64_t sec = specie_sec_fee(lock_height, sin);
    lock.fee_max = realized + sec;
    lock.outputs.push_back({sin - kLockAmt - realized - sec, Wd(0x50), Wd(0x51 + i)});
    lock.a_lock = kLockAmt;
    lock.chain_id = chain_id;
    lock.mint_selector = 6;
    lock.dest = Wd(0x60);
    lock.nonce = Wd(0x61 + i);
    Word id{};
    Check(sign_into(lock, lock_height, id), "sign the v2 lock");
    expected_locks.insert(id);
    Check(admit(lock), "lock admitted to mempool");
  }
  if (g_fail)
    return 1;
  Check(node->MineTo(lock_height), "mine the two locks in one block");
  const int lock_block = node->Height();
  Check(expected_locks.size() == 2 && mined_ids(specie::consensus::TX_VERSION_BRIDGE_LOCK) == expected_locks,
        "both signed locks occur in the same block");
  Check(node->BridgeBalanceForTest(chain_id) == 2 * kLockAmt, "both locks credited the reserve");
  if (g_fail)
    return 1;

  const int target = lock_block + static_cast<int>(specie::consensus::AGG_LAG) + 1;
  Check(node->MineTo(target),
        "mine PAST the bridge blocks + AGG_LAG — only possible if the daemon FOLDED the register + lock blocks");
  node->WaitForProducerIdle();

  Check(node->CoverageHeight() >= lock_block,
        "the real daemon's coverage reached the LOCK block — it decoded + folded the stream-2 bridge witnesses");
  Check(node->ProducerFailedHeightForTest() == -1, "no producer fault — the daemon never rejected a bridge bundle");
  std::printf("  register@%d two locks@%d; tip=%d coverage=%lld\n",
              reg_block,
              lock_block,
              node->Height(),
              static_cast<long long>(node->CoverageHeight()));

  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
