// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_real_fold_test: a real specie-proverd daemon folds register, lock and release blocks.
// On regtest a real daemon folds a registration (rule:bridgeregister), a block of two signed
// locks, and a block carrying one release with a real wrapped burn proof (rule:bridgein).
// The registration words and the release batch come from block 130 and block 132 of
// formal/kat/chain132_release_vectors.json, so the release is the canonical one. Its proof
// binds the chain id, gross, destination and nullifier, not the network or height, so it is
// valid here once the same chain is registered and funded.
// The production release verifier must admit the batch, and connect must re-verify it. After
// each bridge block the test mines past it plus AGG_LAG and requires aggregate coverage with no
// producer fault. A fresh peer then connects the same blocks and its aggregate gate
// (rule:aggproof) must accept the release aggregate and refuse a copy with one flipped byte.
// SPECIE_PROVERD selects the daemon and SPECIE_FOLD_CACHE_DIR persists its verifying-key bake.
// Exits 77 (CTest SKIP_RETURN_CODE) if the daemon is unavailable, or 1 when SPECIE_REQUIRE_PROVERD=1.

#include <chain.h>
#include <sync.h>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/prover_client.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <ledger/ledger_abi.h>
#include <mempool/mempool.hpp>
#include <node/node_context.hpp>
#include <node/node_fold_client.hpp>
#include <node/producer_body.hpp>
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>

#include <array>
#include <cstdio>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <memory>
#include <span>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <univalue.h>
#include <vector>

namespace sfs = std::filesystem;
using specie::tx::SpecieTransaction;
using specie::tx::Word;

namespace {

int g_fail = 0;
void Check(bool c, const std::string& what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what.c_str());
  std::fflush(stdout);
  if (!c)
    ++g_fail;
}

// A 48-byte Word from twelve u32 limbs, little-endian.
Word WordOf(const UniValue& limbs) {
  Word w{};
  for (size_t i = 0; i < 12 && i < limbs.size(); ++i) {
    const uint32_t x = limbs[i].getInt<uint32_t>();
    for (int k = 0; k < 4; ++k)
      w[i * 4 + k] = static_cast<uint8_t>(x >> (8 * k));
  }
  return w;
}

std::vector<uint8_t> Unhex(const std::string& s) {
  std::vector<uint8_t> out(s.size() / 2);
  for (size_t i = 0; i < out.size(); ++i)
    out[i] = static_cast<uint8_t>(std::strtoul(s.substr(i * 2, 2).c_str(), nullptr, 16));
  return out;
}

bool ReadJson(const char* path, UniValue& out) {
  std::ifstream f(path);
  if (!f.good())
    return false;
  std::stringstream ss;
  ss << f.rdbuf();
  return out.read(ss.str());
}

// Wraps the production release verifier and logs each call's height, verdict and time.
struct LoggingReleaseVerifier final : specie::consensus::fold::ReleaseVerifier {
  struct Call {
    uint64_t height;
    int32_t rc;
    long long ms;
  };
  std::unique_ptr<specie::consensus::fold::ReleaseVerifier> inner;
  mutable std::mutex mu;
  std::vector<Call> calls;
  int32_t VerifyBatch(uint32_t network_id,
                      uint64_t height,
                      std::span<const uint8_t> releases,
                      std::span<const uint8_t> proof,
                      std::span<const uint8_t> vk,
                      std::span<const uint8_t> params,
                      std::span<const uint8_t> vk_commit,
                      std::span<const uint8_t> burn_contract,
                      std::span<const uint8_t> anchor) override {
    const auto t0 = std::chrono::steady_clock::now();
    const int32_t rc =
        inner->VerifyBatch(network_id, height, releases, proof, vk, params, vk_commit, burn_contract, anchor);
    const auto ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
    std::lock_guard<std::mutex> lk(mu);
    calls.push_back({height, rc, static_cast<long long>(ms)});
    std::printf("  release verifier: height %llu rc %d in %lld ms\n",
                static_cast<unsigned long long>(height),
                rc,
                static_cast<long long>(ms));
    std::fflush(stdout);
    return rc;
  }
  std::vector<Call> Calls() const {
    std::lock_guard<std::mutex> lk(mu);
    return calls;
  }
};

constexpr size_t kHeaderBytes = static_cast<size_t>(specie::consensus::HEADER_BYTES);

void PutCompactSize(std::vector<uint8_t>& b, uint64_t n) {
  if (n < 0xFD) {
    b.push_back(static_cast<uint8_t>(n));
  } else if (n <= 0xFFFF) {
    b.push_back(0xFD);
    for (int k = 0; k < 2; ++k)
      b.push_back(static_cast<uint8_t>(n >> (8 * k)));
  } else {
    b.push_back(0xFE);
    for (int k = 0; k < 4; ++k)
      b.push_back(static_cast<uint8_t>(n >> (8 * k)));
  }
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
  const sfs::path peer_dir = sfs::temp_directory_path() / "specie-bridge-real-fold-peer";
  sfs::remove_all(dir);
  sfs::remove_all(peer_dir);
  UniValue canon;
  if (!ReadJson("formal/kat/chain132_release_vectors.json", canon)) {
    std::printf("FAILED: cannot read formal/kat/chain132_release_vectors.json\n");
    return 1;
  }
  const UniValue& canon_reg = canon["register"];
  const UniValue& canon_rel = canon["release"];
  specie::tx::BlockBody canon_release_body;
  Check(specie::node::DeserializeProducerBody(Unhex(canon["bodies"][132].get_str()), canon_release_body) &&
            canon_release_body.releases.size() == 1 && canon_release_body.witnesses.size() == 1,
        "the canonical release block parses to one release and one batch witness");
  if (g_fail)
    return 1;

  auto node = specie::node::NodeContext::Create("regtest", dir);
  std::string fri_err;
  Check(specie::consensus::fold::SelectAndAssertReleaseFriMode(kFri, fri_err), "release verifier on production FRI");
  auto logging = std::make_unique<LoggingReleaseVerifier>();
  logging->inner = specie::consensus::fold::MakeFoldReleaseVerifier();
  LoggingReleaseVerifier* verifier = logging.get();
  node->SetOwnedReleaseVerifier(std::move(logging));
  if (!node->Startup()) {
    std::printf("FAILED: node startup\n");
    return 1;
  }

  auto client = specie::consensus::fold::MakeProverDaemonClient(node->SigningNetworkId(), kFri, node->RingDepth());
  if (!client || !client->ok()) {
    const char* req = std::getenv("SPECIE_REQUIRE_PROVERD");
    if (req && req[0] == '1') {
      std::printf("FAILED: SPECIE_REQUIRE_PROVERD=1 set, but no specie-proverd is reachable\n");
      return 1;
    }
    std::printf("SKIP: no specie-proverd reachable (set SPECIE_PROVERD=/path/to/specie-proverd and, to "
                "persist the VK bake, SPECIE_FOLD_CACHE_DIR). This wiring check needs a real daemon.\n");
    return 77;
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
  reg.reg_params.burn_contract = WordOf(canon_reg["burn_contract"]);
  reg.reg_params.anchor_genesis = WordOf(canon_reg["anchor_genesis"]);
  reg.reg_params.recovery_rule = WordOf(canon_reg["recovery_rule"]);
  reg.reg_params.release_vk_commit = WordOf(canon_reg["release_vk_commit"]);
  reg.reg_params.envelope_version = canon_reg["envelope_version"].getInt<uint32_t>();
  reg.reg_params.staleness_window = canon_reg["staleness_window"].getInt<uint32_t>();
  const Word chain_id = specie::tx::RegParamsChainId(reg.reg_params);
  Check(chain_id == WordOf(canon_reg["chain_id"]) && chain_id == canon_release_body.releases[0].chain_id,
        "the registration derives the canonical release's chain id");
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

  // Two locks fund the reserve past the canonical release's gross.
  constexpr uint64_t kLockAmt = 2'500'000;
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
  const specie::tx::BlockRelease& canon_release = canon_release_body.releases[0];
  const specie::tx::ReleaseWitness& canon_witness = canon_release_body.witnesses[0];
  Check(canon_release.gross == canon_rel["gross"].getInt<uint64_t>() && canon_release.gross <= 2 * kLockAmt,
        "the reserve covers the canonical release's gross");
  specie::tx::ReleaseBatch batch;
  batch.records.push_back({canon_release.chain_id, canon_release.gross, canon_release.dest, canon_release.nf});
  batch.witness = canon_witness;
  const std::vector<uint8_t> batch_bytes = specie::tx::SerializeUnplaced(batch);
  // Under prover load the first verify can outlast the RPC wait; the queued job keeps running,
  // so resubmit until admission settles.
  node->SetRequireReleaseVerifyForTest(true);
  specie::mempool::ReleaseAdmissionResult adm;
  for (int tries = 0; tries < 120; ++tries) {
    adm = node->SubmitReleaseBatchRpc(batch_bytes);
    if (adm.stage != "busy")
      break;
  }
  std::printf("  release admission: verdict %s, stage %s, abi rc %d, b_cnt %u, gross %llu, fee %llu\n",
              adm.verdict.c_str(),
              adm.stage.c_str(),
              adm.abi_rc,
              adm.b_cnt,
              static_cast<unsigned long long>(adm.total_gross),
              static_cast<unsigned long long>(adm.total_fee));
  const auto admit_calls = verifier->Calls();
  Check(adm.accepted && adm.abi_rc == 0 && admit_calls.size() == 1 && admit_calls[0].rc == 0 &&
            node->GetReleaseMempoolSnapshot().size == 1,
        "the production release verifier admits the canonical release batch");
  if (g_fail)
    return 1;

  const int release_height = node->Height() + 1;
  Check(node->MineTo(release_height), "mine the RELEASE (op-4) block");
  const int release_block = node->Height();
  const std::string release_hash = node->BestBlockHashHex();
  {
    specie::tx::BlockBody body;
    int height = -1;
    Check(node->GetBlockBody(release_hash, body, height) && body.releases.size() == 1 &&
              body.releases[0].nf == canon_release.nf && body.witnesses.size() == 1 &&
              body.witnesses[0].proof == canon_witness.proof && body.witnesses[0].vk == canon_witness.vk,
          "the connected block carries the canonical release and its proof byte for byte");
  }
  const auto all_calls = verifier->Calls();
  bool connect_ok = all_calls.size() > admit_calls.size();
  for (size_t i = admit_calls.size(); i < all_calls.size(); ++i)
    connect_ok = connect_ok && all_calls[i].height == static_cast<uint64_t>(release_block) && all_calls[i].rc == 0;
  Check(connect_ok, "connect re-verified the release proof at the release height and accepted it");
  Check(node->BridgeBalanceForTest(chain_id) == 2 * kLockAmt - canon_release.gross,
        "the release debited the reserve by its gross");
  std::printf("  release proof %zu B, key %zu B, gross %llu at height %d\n",
              canon_witness.proof.size(),
              canon_witness.vk.size(),
              static_cast<unsigned long long>(canon_release.gross),
              release_block);
  if (g_fail)
    return 1;

  Check(node->MineTo(release_block + static_cast<int>(specie::consensus::AGG_LAG) + 1),
        "mine PAST the release block + AGG_LAG — only possible if the daemon FOLDED the release block");
  node->WaitForProducerIdle();
  Check(node->CoverageHeight() >= release_block, "the real daemon's coverage reached the RELEASE block");
  Check(node->ProducerFailedHeightForTest() == -1, "no producer fault — the daemon folded the release witness");

  const auto held = node->HeldAggregateForBlockHex(release_hash);
  Check(held.has_value() && held->height == release_block && !held->bytes.empty(),
        "the node holds an aggregate for the release block");
  if (held) {
    // The producing node already holds this aggregate and would short-circuit, so a fresh peer
    // that has synced the same blocks but holds no aggregate gives the verdict.
    auto peer = specie::node::NodeContext::Create("regtest", peer_dir);
    peer->SetOwnedReleaseVerifier(specie::consensus::fold::MakeFoldReleaseVerifier());
    Check(peer->Startup(), "a fresh regtest peer starts");
    peer->SetRequireReleaseVerifyForTest(true);
    peer->SetOwnedAggregateVerifier(specie::consensus::fold::MakeVerifierClient(client));
    peer->SetAggproofEnforce(false);
    for (int h = 1; h <= release_block && !g_fail; ++h) {
      const auto hh = node->BlockHashAtHeightHex(h);
      std::vector<uint8_t> wire;
      specie::tx::BlockBody body;
      const bool read =
          hh && node->BlockWireByHash(uint256::FromHex(*hh).value_or(uint256{}), wire) && wire.size() > kHeaderBytes &&
          specie::node::DeserializeProducerBody(std::span<const uint8_t>(wire).subspan(kHeaderBytes), body);
      std::vector<uint8_t> raw;
      if (read) {
        const auto node_body = specie::tx::SerializeBlockBody(body);
        raw.assign(wire.begin(), wire.begin() + kHeaderBytes);
        PutCompactSize(raw, node_body.size());
        raw.insert(raw.end(), node_body.begin(), node_body.end());
      }
      const bool ok = read && peer->SubmitBlock(raw) == specie::chainstate::BlockSubmitOutcome::CONNECTED &&
                      peer->BestBlockHashHex() == *hh;
      if (!ok || h == release_block)
        Check(ok, "the peer connects block " + std::to_string(h) + " from the producer's bytes");
    }
    const uint256 rh = uint256::FromHex(release_hash).value_or(uint256{});
    std::vector<uint8_t> flipped = held->bytes;
    flipped[flipped.size() / 2] ^= 0x01;
    const int32_t rc_flip = peer->VerifyAndStoreAggregate(rh, flipped);
    Check(rc_flip > 0,
          "control: the peer refuses the aggregate with one flipped byte (rc " + std::to_string(rc_flip) + ")");
    Check(!peer->HeldAggregateForBlockHex(release_hash), "control: the peer stored nothing for the refused copy");
    const int32_t rc_agg = peer->VerifyAndStoreAggregate(rh, held->bytes);
    Check(rc_agg == 0,
          "the peer's aggregate gate accepts the release aggregate against the release header (rc " +
              std::to_string(rc_agg) + ")");
    const auto stored = peer->HeldAggregateForBlockHex(release_hash);
    Check(stored && stored->bytes == held->bytes, "the peer now holds the release aggregate");
    std::printf("  release aggregate %zu B for height %d; peer verdict rc %d, flipped copy rc %d\n",
                held->bytes.size(),
                held->height,
                rc_agg,
                rc_flip);
  }
  std::printf("  register@%d two locks@%d release@%d; tip=%d coverage=%lld\n",
              reg_block,
              lock_block,
              release_block,
              node->Height(),
              static_cast<long long>(node->CoverageHeight()));

  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
