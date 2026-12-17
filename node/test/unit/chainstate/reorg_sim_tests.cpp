// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reorg and fork-choice simulator over real node contexts (real coin state, bridge state and chain
// state manager, proof-of-work skipped).
// A block assembled on one node replays byte for byte onto another through block submission, giving
// the same tip and engine roots. Forks, bad blocks, torn bodies, finality floors, expiry, bridge
// reserve rewinds, header-first arrival orders and prover verdict churn are built on that primitive,
// checked against a reference model and under randomized event sequences.
// The aggregate proof producer is also driven here: coverage across reorgs and restarts,
// self-measurement, and consistency when a reorg interleaves with assembly or folding.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/block_commit.hpp>
#include <chainstate/validation.hpp>
#include <ledger/coin_state.hpp>
#include <node/node_producer_env.hpp>
#include <storage/block_db.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include "util/mempool_fixture.hpp"
#include <mempool/mempool.hpp>
#include <chainstate/wallet_abi.h>
#include <ledger/ledger_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/fold/witness_bundle.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>
#include <chainstate/aggregate_store.hpp>
#include <univalue.h>
#include <sstream>

#include <algorithm>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <optional>
#include <random>
#include <set>
#include <vector>

namespace {
namespace sfs = std::filesystem;
using specie::chainstate::BlockSubmitOutcome;
using specie::tx::SpecieTransaction;

specie::tx::Word Owner(uint8_t b) {
  specie::tx::Word w{};
  w[0] = b;
  return w;
}

struct FlappingVerifier final : specie::consensus::fold::AggregateVerifier {
  std::atomic<int32_t> rc{0};
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return rc.load(std::memory_order_relaxed);
  }
};

uint256 BlockHashOf(const std::vector<uint8_t>& block) {
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(block.data(), CBlockHeader::HEADER_SIZE));
  return h.GetHash();
}

bool LoadFixture(specie::tx::Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f("node/test/fixtures/mempool_keys.bin", std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < specie::testfix::FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    const uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}

specie::tx::Word Wd(uint8_t b) {
  specie::tx::Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = b + i;
  return w;
}

specie::tx::ReleaseWitness RelWitness() {
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = Wd(static_cast<uint8_t>(0x51 + i));
  return w;
}
inline constexpr uint64_t kExpSmallExpiry = 18;
struct BridgeTxs {
  SpecieTransaction reg, lock, spend3, spend_exp;
  specie::tx::Word chain_id{}, owner{}, coin3{}, coin4{};
  uint64_t lock_amt{300'000};
};
bool BuildBridgeTxs(BridgeTxs& out) {
  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  if (specie_sig_keygen(seed.data(), out.owner.data()) != 1)
    return false;
  auto sign_into = [&](SpecieTransaction& tx) {
    specie::tx::Word dig{};
    if (!specie::tx::Txid(tx, 3u, 0, dig))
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
  std::ifstream f("conformance/tx_kats.json");
  if (!f.good())
    return false;
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  if (!j.read(ss.str()))
    return false;
  const UniValue& vs = j["vectors"];
  std::string hex;
  for (size_t i = 0; i < vs.size(); ++i)
    if (vs[i]["name"].get_str() == "bridge_register_1in1out")
      hex = vs[i]["serialized_hex"].get_str();
  if (hex.empty())
    return false;
  std::vector<uint8_t> raw(hex.size() / 2);
  for (size_t i = 0; i < raw.size(); ++i)
    raw[i] = static_cast<uint8_t>(std::strtoul(hex.substr(i * 2, 2).c_str(), nullptr, 16));
  SpecieTransaction kat;
  if (!specie::tx::Deserialize(raw, kat))
    return false;

  const uint64_t kExpiry = 1'000'000;
  out.reg.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  out.reg.expiry_height = kExpiry;
  out.reg.inputs.push_back({specie::tx::Emission(1), out.owner, specie::tx::CoinbaseSalt(1, 0), {}});
  {
    const uint64_t sin = out.reg.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, out.reg.version, 1, 1);
    const uint64_t sec = specie_sec_fee(11, sin);
    const uint64_t burn = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
    out.reg.fee_max = realized + sec + 1000;
    out.reg.outputs.push_back({sin - burn - realized - sec, Wd(0x40), Wd(0x41)});
  }
  out.reg.reg_params = kat.reg_params;
  out.chain_id = specie::tx::RegParamsChainId(out.reg.reg_params);
  if (!sign_into(out.reg))
    return false;

  out.lock.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  out.lock.expiry_height = kExpiry;
  out.lock.inputs.push_back({specie::tx::Emission(2), out.owner, specie::tx::CoinbaseSalt(2, 0), {}});
  {
    const uint64_t sin = out.lock.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, out.lock.version, 1, 1);
    const uint64_t sec = specie_sec_fee(12, sin);
    out.lock.fee_max = realized + sec + 1000;
    out.lock.outputs.push_back({sin - out.lock_amt - realized - sec, Wd(0x50), Wd(0x51)});
  }
  out.lock.a_lock = out.lock_amt;
  out.lock.chain_id = out.chain_id;
  out.lock.mint_selector = 6;
  out.lock.dest = Wd(0x60);
  out.lock.nonce = Wd(0x61);
  if (!sign_into(out.lock))
    return false;

  out.spend3.expiry_height = kExpiry;
  out.spend3.inputs.push_back({specie::tx::Emission(3), out.owner, specie::tx::CoinbaseSalt(3, 0), {}});
  {
    const uint64_t sin = out.spend3.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, out.spend3.version, 1, 1);
    const uint64_t sec = specie_sec_fee(13, sin);
    out.spend3.fee_max = realized + sec + 1000;
    out.spend3.outputs.push_back({sin - realized - sec, Wd(0x70), Wd(0x71)});
  }
  if (!sign_into(out.spend3))
    return false;
  if (!specie::tx::Commitment(specie::tx::Emission(3), out.owner, specie::tx::CoinbaseSalt(3, 0), out.coin3))
    return false;

  out.spend_exp.expiry_height = kExpSmallExpiry;
  out.spend_exp.inputs.push_back({specie::tx::Emission(4), out.owner, specie::tx::CoinbaseSalt(4, 0), {}});
  {
    const uint64_t sin = out.spend_exp.inputs[0].amount;
    const uint64_t realized = specie_realized_fee(specie::consensus::BASE_FEE_GENESIS, out.spend_exp.version, 1, 1);
    const uint64_t sec = specie_sec_fee(13, sin);
    out.spend_exp.fee_max = realized + sec + 1000;
    out.spend_exp.outputs.push_back({sin - realized - sec, Wd(0x80), Wd(0x81)});
  }
  if (!sign_into(out.spend_exp))
    return false;
  return specie::tx::Commitment(specie::tx::Emission(4), out.owner, specie::tx::CoinbaseSalt(4, 0), out.coin4);
}

bool LoadOrBuildBridgeTxs(BridgeTxs& out) {
  const char* kPath = "node/test/fixtures/bridge_reorg_txs.bin";
  auto get32 = [](const std::vector<uint8_t>& v, size_t o) {
    return (uint32_t)v[o] | ((uint32_t)v[o + 1] << 8) | ((uint32_t)v[o + 2] << 16) | ((uint32_t)v[o + 3] << 24);
  };
  auto derive = [&]() -> bool {
    out.owner = out.reg.inputs.at(0).owner;
    out.chain_id = specie::tx::RegParamsChainId(out.reg.reg_params);
    out.lock_amt = out.lock.a_lock;
    return specie::tx::Commitment(out.spend3.inputs.at(0).amount, out.owner, out.spend3.inputs.at(0).salt, out.coin3) &&
           specie::tx::Commitment(out.spend_exp.inputs.at(0).amount,
                                  out.owner,
                                  out.spend_exp.inputs.at(0).salt,
                                  out.coin4);
  };
  {
    std::ifstream f(kPath, std::ios::binary);
    if (f.good()) {
      std::vector<uint8_t> buf((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
      if (buf.size() >= 4 && get32(buf, 0) == 4) {
        size_t o = 4;
        std::vector<std::vector<uint8_t>> parts;
        bool ok = true;
        for (int k = 0; k < 4; ++k) {
          if (o + 4 > buf.size()) {
            ok = false;
            break;
          }
          const uint32_t len = get32(buf, o);
          o += 4;
          if (o + len > buf.size()) {
            ok = false;
            break;
          }
          parts.emplace_back(buf.begin() + o, buf.begin() + o + len);
          o += len;
        }
        if (ok && specie::tx::Deserialize(parts[0], out.reg) && specie::tx::Deserialize(parts[1], out.lock) &&
            specie::tx::Deserialize(parts[2], out.spend3) && specie::tx::Deserialize(parts[3], out.spend_exp) &&
            out.spend_exp.expiry_height == kExpSmallExpiry)
          return derive();
      }
    }
  }
  out = BridgeTxs{};
  if (!BuildBridgeTxs(out))
    return false;
  auto put32 = [](std::vector<uint8_t>& v, uint32_t x) {
    v.push_back(x & 0xff);
    v.push_back((x >> 8) & 0xff);
    v.push_back((x >> 16) & 0xff);
    v.push_back((x >> 24) & 0xff);
  };
  std::vector<uint8_t> buf;
  put32(buf, 4);
  for (const auto* tx : {&out.reg, &out.lock, &out.spend3, &out.spend_exp}) {
    const auto b = specie::tx::Serialize(*tx);
    put32(buf, (uint32_t)b.size());
    buf.insert(buf.end(), b.begin(), b.end());
  }
  std::ofstream o(kPath, std::ios::binary);
  o.write((const char*)buf.data(), (std::streamsize)buf.size());
  return true;
}

struct SimNode {
  sfs::path dir;
  std::shared_ptr<specie::chainstate::ChainParams> params;
  std::unique_ptr<specie::node::NodeContext> node;
  explicit SimNode(const sfs::path& d) : dir(d) {
    sfs::remove_all(dir);
    params = specie::chainstate::ChainParams::CreateRegTest();
    node = std::make_unique<specie::node::NodeContext>(*params, dir);
    BOOST_REQUIRE(node->Startup());
    set_seams();
  }
  void restart() {
    node.reset();
    node = std::make_unique<specie::node::NodeContext>(*params, dir);
    BOOST_REQUIRE_MESSAGE(node->Startup(), "restart recovers from the existing datadir");
    set_seams();
  }
  void set_seams() {
    LOCK(::cs_main);
    node->Chainstate().TestSetSkipPoWChecks(true);
    node->Chainstate().TestSetSkipContextualChecks(true);
    if (m_coverage_controlled)
      node->Chainstate().SetCoverageGate(coverage_fn());
  }

  bool m_coverage_controlled = false;
  std::set<uint256> m_uncovered;
  std::function<bool(const ::CBlockIndex&)> coverage_fn() {
    return [this](const ::CBlockIndex& idx) { return m_uncovered.find(idx.GetBlockHash()) == m_uncovered.end(); };
  }
  void enable_coverage_control() {
    LOCK(::cs_main);
    m_coverage_controlled = true;
    node->Chainstate().SetCoverageGate(coverage_fn());
  }
  void set_covered(const uint256& h, bool covered) {
    if (covered)
      m_uncovered.erase(h);
    else
      m_uncovered.insert(h);
  }
  int height() const { return node->Height(); }
  uint256 tip() const { return WITH_LOCK(::cs_main, return node->Chainstate().GetTip()->GetBlockHash()); }
  bool engine_tracks_tip() const {
    auto sr = WITH_LOCK(::cs_main, return node->Chainstate().GetTip()->stateRoot);
    return std::memcmp(node->EnginePersistedRoot().data(), sr.data(), 48) == 0;
  }
  arith_uint256 best_valid_work() const {
    LOCK(::cs_main);
    const auto& idx = node->Chainstate().BlockManagerForRecovery().GetBlockIndex();
    arith_uint256 best{};
    for (const auto& [hash, bi] : idx) {
      bool ok = true;
      for (const ::CBlockIndex* p = &bi; p && p->pprev; p = p->pprev)
        if ((p->nStatus & BLOCK_FAILED_VALID) || !(p->nStatus & BLOCK_HAVE_DATA) ||
            m_uncovered.find(p->GetBlockHash()) != m_uncovered.end()) {
          ok = false;
          break;
        }
      if (ok && bi.nChainWork > best)
        best = bi.nChainWork;
    }
    return best;
  }
  arith_uint256 tip_work() const { return WITH_LOCK(::cs_main, return node->Chainstate().GetTip()->nChainWork); }
  bool tip_is_heaviest_valid() const { return tip_work() == best_valid_work(); }
  int coin_live(const specie::tx::Word& c) const { return node->CoinIsLive(c.data()); }
  ::CBlockIndex* submit_header_only(const std::vector<uint8_t>& block) {
    CBlockHeader h;
    if (!h.Deserialize(block.data(), CBlockHeader::HEADER_SIZE))
      return nullptr;
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    return node->Chainstate().AcceptBlockHeader(h, st);
  }
  bool is_failed(const uint256& hash) const {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(hash);
    return pi && (pi->nStatus & BLOCK_FAILED_VALID);
  }
  uint32_t status_of(const uint256& hash) const {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(hash);
    return pi ? pi->nStatus : 0u;
  }
  void set_floor(int64_t h) {
    LOCK(::cs_main);
    node->Chainstate().SetFinalityFloor(h);
  }
  void fail_body_reads(bool f) { node->Bodies().TestSetFailReads(f); }
  bool halted() const { return node->HadFatalError(); }
  void accept(const SpecieTransaction& t) {
    LOCK(::cs_main);
    BOOST_REQUIRE_MESSAGE(node->Mempool().Accept(t) == specie::mempool::AcceptResult::ACCEPTED, "scratch accepts tx");
  }

  // State beyond the tip hash: coin-state root, bridge root (registry and nullifiers), the base fee
  // the next block must carry, and aggregate coverage.
  struct State {
    int height = -1;
    uint256 tip;
    specie::ledger::Word engine{};
    specie::tx::Word bridge_root{};
    uint64_t next_base_fee = 0;
    int64_t coverage = -1;
    int64_t agg_active = -1;
  };
  State state() const {
    State s;
    s.height = height();
    s.tip = tip();
    s.engine = node->EnginePersistedRoot();
    s.bridge_root = node->BridgeRoot();
    const ::CBlockIndex* t = WITH_LOCK(::cs_main, return node->Chainstate().GetTip());
    bool io = true;
    s.next_base_fee =
        node->RequiredBaseFeeForTest(t, static_cast<uint64_t>(params->GetConsensus().nBaseFeeTargetPayload), &io);
    BOOST_REQUIRE_MESSAGE(!io, "the tip body is readable");
    s.coverage = node->CoverageHeight();
    s.agg_active = node->AggActiveHeightForTest();
    return s;
  }

  // The active chain as wire blocks, rebuilt from the stored headers and bodies.
  std::vector<std::vector<uint8_t>> active_chain() const {
    std::vector<std::vector<uint8_t>> out;
    const int h = height();
    for (int k = 1; k <= h; ++k) {
      CBlockHeader hdr;
      std::string hex;
      {
        LOCK(::cs_main);
        const ::CBlockIndex* pi = node->Chainstate().GetBlockAtHeight(k);
        BOOST_REQUIRE(pi);
        hdr = pi->GetBlockHeader();
        hex = pi->GetBlockHash().ToString();
      }
      specie::tx::BlockBody bb;
      int bh = 0;
      BOOST_REQUIRE_MESSAGE(node->GetBlockBody(hex, bb, bh) && bh == k, "active block " << k << " has its body");
      const auto hb = hdr.Serialize();
      std::vector<uint8_t> blk(hb.begin(), hb.end());
      const auto body = specie::tx::SerializeBlockBody(bb);
      blk.insert(blk.end(), body.begin(), body.end());
      out.push_back(std::move(blk));
    }
    return out;
  }
};

void ExpectSameState(const SimNode& a,
                     const SimNode& b,
                     const std::string& ctx,
                     const std::vector<specie::tx::Word>& chains = {}) {
  const SimNode::State x = a.state(), y = b.state();
  BOOST_CHECK_MESSAGE(x.height == y.height, ctx << ": height " << x.height << " vs " << y.height);
  BOOST_CHECK_MESSAGE(x.tip == y.tip, ctx << ": tip hash");
  BOOST_CHECK_MESSAGE(x.engine == y.engine, ctx << ": coin-state root");
  BOOST_CHECK_MESSAGE(x.bridge_root == y.bridge_root, ctx << ": bridge root");
  BOOST_CHECK_MESSAGE(x.next_base_fee == y.next_base_fee,
                      ctx << ": next base fee " << x.next_base_fee << " vs " << y.next_base_fee);
  BOOST_CHECK_MESSAGE(x.coverage == y.coverage, ctx << ": coverage " << x.coverage << " vs " << y.coverage);
  BOOST_CHECK_MESSAGE(x.agg_active == y.agg_active, ctx << ": active aggregate height");
  for (const auto& c : chains)
    BOOST_CHECK_MESSAGE(a.node->BridgeBalanceForTest(c) == b.node->BridgeBalanceForTest(c),
                        ctx << ": reserve " << a.node->BridgeBalanceForTest(c) << " vs "
                            << b.node->BridgeBalanceForTest(c));
}

using Bytes = std::vector<uint8_t>;
using Chain = std::vector<Bytes>;

struct ReorgSim {
  sfs::path root;
  SimNode test;
  int scratch = 0;
  explicit ReorgSim(const sfs::path& r) : root(r), test(r / "test") {}

  Chain build_trunk(int n, uint8_t owner_b) { return build_trunk_to(n, Owner(owner_b)); }
  Chain build_trunk_to(int n, const specie::tx::Word& owner) {
    Chain out;
    for (int i = 0; i < n; ++i) {
      auto b = test.node->AssembleTemplateBlockBytes(owner);
      BOOST_REQUIRE_MESSAGE(b.has_value(), "assemble trunk block " << i);
      BOOST_REQUIRE_MESSAGE(test.node->SubmitBlock(*b) == BlockSubmitOutcome::CONNECTED, "trunk connects " << i);
      out.push_back(std::move(*b));
    }
    return out;
  }

  Chain build_branch(const Chain& prefix, int n, uint8_t owner_b) {
    SimNode s(root / ("scratch" + std::to_string(++scratch)));
    for (const auto& b : prefix)
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(b) == BlockSubmitOutcome::CONNECTED, "scratch replays prefix");
    Chain out;
    for (int i = 0; i < n; ++i) {
      auto b = s.node->AssembleTemplateBlockBytes(Owner(owner_b));
      BOOST_REQUIRE_MESSAGE(b.has_value(), "assemble branch block " << i);
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(*b) == BlockSubmitOutcome::CONNECTED, "scratch connects branch " << i);
      out.push_back(std::move(*b));
    }
    return out;
  }

  Chain build_branch_txs(const Chain& prefix, const std::vector<SpecieTransaction>& txs, int n, uint8_t owner_b) {
    SimNode s(root / ("scratch" + std::to_string(++scratch)));
    for (const auto& b : prefix)
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(b) == BlockSubmitOutcome::CONNECTED, "scratch replays prefix");
    for (const auto& t : txs)
      s.accept(t);
    Chain out;
    for (int i = 0; i < n; ++i) {
      auto b = s.node->AssembleTemplateBlockBytes(Owner(owner_b));
      BOOST_REQUIRE_MESSAGE(b.has_value(), "assemble tx branch block " << i);
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(*b) == BlockSubmitOutcome::CONNECTED,
                            "scratch connects tx branch " << i);
      out.push_back(std::move(*b));
    }
    return out;
  }

  Chain build_branch_seq(const Chain& prefix,
                         const std::vector<std::vector<SpecieTransaction>>& per_block,
                         uint8_t owner_b) {
    SimNode s(root / ("scratch" + std::to_string(++scratch)));
    for (const auto& b : prefix)
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(b) == BlockSubmitOutcome::CONNECTED, "scratch replays prefix");
    Chain out;
    for (const auto& txs : per_block) {
      for (const auto& t : txs)
        s.accept(t);
      auto b = s.node->AssembleTemplateBlockBytes(Owner(owner_b));
      BOOST_REQUIRE_MESSAGE(b.has_value(), "assemble seq block");
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(*b) == BlockSubmitOutcome::CONNECTED, "scratch connects seq block");
      out.push_back(std::move(*b));
    }
    return out;
  }

  Chain build_release_branch(const Chain& prefix,
                             const specie::tx::BlockRelease& rel,
                             const specie::tx::ReleaseWitness& wit,
                             uint8_t owner_b) {
    SimNode s(root / ("scratch" + std::to_string(++scratch)));
    for (const auto& b : prefix)
      BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(b) == BlockSubmitOutcome::CONNECTED, "scratch replays prefix");
    auto b = s.node->AssembleTemplateBlockBytesWithReleases(Owner(owner_b), {rel}, {wit});
    BOOST_REQUIRE_MESSAGE(b.has_value(),
                          "scratch assembles the release block (is the chain registered+funded on this prefix?)");
    BOOST_REQUIRE_MESSAGE(s.node->SubmitBlock(*b) == BlockSubmitOutcome::CONNECTED,
                          "scratch connects the release block");
    return Chain{std::move(*b)};
  }

  // A fresh node fed only the test node's active chain must reach the same full state.
  void expect_matches_replay(const std::string& ctx, const std::vector<specie::tx::Word>& chains = {}) {
    const Chain active = test.active_chain();
    SimNode fresh(root / ("replay" + std::to_string(++scratch)));
    for (size_t i = 0; i < active.size(); ++i)
      BOOST_REQUIRE_MESSAGE(fresh.node->SubmitBlock(active[i]) == BlockSubmitOutcome::CONNECTED,
                            ctx << ": the fresh node connects active block " << (i + 1));
    ExpectSameState(test, fresh, ctx, chains);
  }

  BlockSubmitOutcome submit(const Bytes& b) { return test.node->SubmitBlock(b); }
  void submit_chain(const Chain& c) {
    for (const auto& b : c)
      test.node->SubmitBlock(b);
  }
  uint64_t bridge_balance(const specie::tx::Word& chain_id) const { return test.node->BridgeBalanceForTest(chain_id); }

  static void corrupt_state_root(Bytes& block) {
    BOOST_REQUIRE_MESSAGE(block.size() > 80 + 48, "block big enough to hold a header stateRoot");
    block[80] ^= 0xFF;
  }

  static void corrupt_exec_root(Bytes& block) {
    BOOST_REQUIRE_MESSAGE(block.size() > 220 + 48, "block big enough to hold the header executionRoot");
    block[220] ^= 0xFF;
  }

  static void set_hard_nbits(Bytes& block, uint32_t compact = 0x1d00ffffu) {
    BOOST_REQUIRE_MESSAGE(block.size() > 72 + 4, "block big enough to hold nBits");
    block[72] = compact & 0xff;
    block[73] = (compact >> 8) & 0xff;
    block[74] = (compact >> 16) & 0xff;
    block[75] = (compact >> 24) & 0xff;
  }
};
}

BOOST_AUTO_TEST_SUITE(reorg_sim)

BOOST_AUTO_TEST_CASE(capture_and_replay_reconstructs_the_same_tip) {
  const sfs::path da = sfs::temp_directory_path() / "specie-reorgsim-a";
  const sfs::path db = sfs::temp_directory_path() / "specie-reorgsim-b";
  const specie::tx::Word owner = Owner(0x01);

  SimNode A(da);
  std::vector<std::vector<uint8_t>> captured;
  for (int i = 1; i <= 3; ++i) {
    auto bytes = A.node->AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE_MESSAGE(bytes.has_value(), "assemble block " << i);
    BOOST_REQUIRE_MESSAGE(A.node->SubmitBlock(*bytes) == BlockSubmitOutcome::CONNECTED, "A connects block " << i);
    captured.push_back(std::move(*bytes));
  }
  BOOST_REQUIRE_EQUAL(A.height(), 3);
  BOOST_REQUIRE(A.engine_tracks_tip());
  const uint256 a_tip = A.tip();

  SimNode B(db);
  for (size_t i = 0; i < captured.size(); ++i)
    BOOST_REQUIRE_MESSAGE(B.node->SubmitBlock(captured[i]) == BlockSubmitOutcome::CONNECTED, "B replays block " << i);
  BOOST_CHECK_EQUAL(B.height(), 3);
  BOOST_CHECK_MESSAGE(B.tip() == a_tip, "replayed tip matches the captured tip");
  BOOST_CHECK_MESSAGE(B.engine_tracks_tip(), "replayed engine root tracks the tip");
  ExpectSameState(B, A, "replay of the captured blocks");

  sfs::remove_all(da);
  sfs::remove_all(db);
}

BOOST_AUTO_TEST_CASE(a_heavier_branch_reorgs_the_test_node) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-reorg");
  const Chain trunk = sim.build_trunk(3, 0x01);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 3);
  const uint256 t3 = sim.test.tip();

  const Chain branchB = sim.build_branch({trunk[0]}, 3, 0x02);
  sim.submit_chain(branchB);
  BOOST_CHECK_MESSAGE(sim.test.height() == 4, "the heavier branch (height 4) is adopted; got " << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.tip() != t3, "the tip moved off the trunk onto the branch");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "the engine root tracks the reorged tip");
  sim.expect_matches_replay("after the reorg");
}

BOOST_AUTO_TEST_CASE(o15_matured_derivation_is_branch_selected_across_a_reorg) {
  auto matured0 = [](const std::vector<uint8_t>& e) {
    BOOST_REQUIRE(e.size() >= 4);
    const size_t count = (size_t)e[0] | ((size_t)e[1] << 8) | ((size_t)e[2] << 16) | ((size_t)e[3] << 24);
    BOOST_REQUIRE_EQUAL(count, 1u);
    specie::tx::Word w{};
    std::memcpy(w.data(), e.data() + 4 + 1, 48);
    return w;
  };
  auto cbc2 = [](const specie::tx::Word& owner) {
    specie::tx::Word c{};
    BOOST_REQUIRE(specie::tx::Commitment(specie::tx::Emission(2), owner, specie::tx::CoinbaseSalt(2, 0), c));
    return c;
  };

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-o15-branch");
  const int N = sim.test.params->GetConsensus().nCoinbaseMaturity;
  const int H = N + 2;
  const specie::tx::Word X = Owner(0xAA), Y = Owner(0xBB);

  const Chain trunk = sim.build_trunk(1, 0x01);
  const Chain A = sim.build_branch(trunk, H - 1, 0xAA);
  sim.submit_chain(A);
  BOOST_REQUIRE_EQUAL(sim.test.height(), H);
  const uint256 hA = sim.test.tip();

  const Chain B = sim.build_branch(trunk, H, 0xBB);
  sim.submit_chain(B);
  BOOST_REQUIRE_EQUAL(sim.test.height(), H + 1);
  const uint256 hB = WITH_LOCK(::cs_main, return sim.test.node->Chainstate().GetTip()->pprev->GetBlockHash());
  BOOST_REQUIRE(hA != hB);

  std::vector<uint8_t> ea, eb;
  BOOST_REQUIRE(sim.test.node->GetConfirmedEffectsByHash(hA, ea));
  BOOST_REQUIRE(sim.test.node->GetConfirmedEffectsByHash(hB, eb));
  BOOST_CHECK_MESSAGE(
      matured0(ea) == cbc2(X),
      "off-main candidate A's matured commitment is its OWN source coinbase (owner X @ height 2), not the active tip's");
  BOOST_CHECK_MESSAGE(matured0(eb) == cbc2(Y),
                      "active candidate B's matured commitment is its OWN source coinbase (owner Y @ height 2)");
  BOOST_CHECK_MESSAGE(
      matured0(ea) != matured0(eb),
      "competing parents with different source coinbases yield DIFFERENT matured commitments (branch-selected)");
}

BOOST_AUTO_TEST_CASE(a_failed_reorg_leaves_the_engine_at_a_valid_tip_not_the_fork_prefix) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-failed");
  const Chain trunk = sim.build_trunk(3, 0x01);
  const uint256 t3 = sim.test.tip();

  Chain B = sim.build_branch({trunk[0]}, 4, 0x02);
  ReorgSim::corrupt_state_root(B.back());
  sim.submit_chain(B);

  BOOST_CHECK_MESSAGE(sim.test.height() == 4, "failed reorg falls back to the valid prefix; got " << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.tip() != t3, "did not stay on the old trunk tip");
  BOOST_CHECK_MESSAGE(
      sim.test.engine_tracks_tip(),
      "engine root tracks the fallen-back valid tip — NOT stranded at the fork prefix after the failed connect");
  sim.expect_matches_replay("after the failed reorg");
}

BOOST_AUTO_TEST_CASE(a_value_bearing_reorg_moves_coin_liveness) {
  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  auto m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];
  specie::tx::Word coin1{}, coin2{};
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN1_AMOUNT, owner, specie::testfix::Coin1Salt(), coin1));
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN2_AMOUNT, owner, specie::testfix::Coin2Salt(), coin2));

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-value");
  const Chain trunk = sim.build_trunk_to(10, owner);
  BOOST_REQUIRE_MESSAGE(sim.test.coin_live(coin1) == 1 && sim.test.coin_live(coin2) == 1, "both coins live at h10");

  const Chain A = sim.build_branch_txs(trunk, {m.t1}, 1, 0xA0);
  sim.submit_chain(A);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 11);
  BOOST_CHECK_MESSAGE(sim.test.coin_live(coin1) == 0, "A: coin1 spent by t1");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(coin2) == 1, "A: coin2 still live");
  sim.expect_matches_replay("A");

  const Chain B = sim.build_branch_txs(trunk, {m.tA}, 2, 0xB0);
  sim.submit_chain(B);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 12);
  BOOST_CHECK_MESSAGE(sim.test.coin_live(coin1) == 1, "B: coin1 live again — the reorg's disconnect undid t1");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(coin2) == 0, "B: coin2 spent by tA — the new branch Applied");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the reorged tip");
  sim.expect_matches_replay("B");
}

BOOST_AUTO_TEST_CASE(a_torn_body_read_is_our_fault_not_a_condemnation) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-torn");
  const Chain trunk = sim.build_trunk(5, 0x01);

  const Chain C = sim.build_branch({trunk[0], trunk[1]}, 4, 0x02);
  sim.submit_chain(C);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 6);

  const Chain D = sim.build_branch(trunk, 2, 0x03);

  sim.test.fail_body_reads(true);
  const BlockSubmitOutcome faulted = sim.submit(D[0]);
  BOOST_CHECK_MESSAGE(faulted == BlockSubmitOutcome::SYSTEM_ERROR,
                      "a torn OWN-body read is OUR fault -> SYSTEM_ERROR, not INVALID (condemning a valid block); got "
                          << (int)faulted);
  BOOST_CHECK_MESSAGE(sim.test.height() == 6, "the tip is unchanged — nothing was condemned or corrupted");

  sim.test.fail_body_reads(false);
  sim.submit_chain(D);
  BOOST_CHECK_MESSAGE(
      sim.test.height() == 7,
      "once the disk is healthy the same block reorgs onto the T-chain (height 7) — it was never condemned; got "
          << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the recovered tip");
  sim.expect_matches_replay("after the torn read recovers");
}

BOOST_AUTO_TEST_CASE(finality_floor_refuses_subfloor_reorg_but_adopts_above_floor) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-floor");
  const Chain trunk = sim.build_trunk(5, 0x01);
  const uint256 t5 = sim.test.tip();
  sim.test.set_floor(3);

  const Chain sub = sim.build_branch({trunk[0]}, 5, 0x02);
  sim.submit_chain(sub);
  BOOST_CHECK_MESSAGE(sim.test.height() == 5,
                      "sub-floor heavier reorg REFUSED; tip stays at height 5, got " << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.tip() == t5, "tip did not move off the above-floor chain");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root still tracks the un-reorged tip");
  sim.expect_matches_replay("after the refused sub-floor reorg");

  const Chain above = sim.build_branch({trunk[0], trunk[1], trunk[2], trunk[3]}, 3, 0x03);
  sim.submit_chain(above);
  BOOST_CHECK_MESSAGE(sim.test.height() == 7, "above-floor heavier branch adopted; got " << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.tip() != t5, "tip moved onto the above-floor branch");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the adopted above-floor tip");
  sim.expect_matches_replay("after the above-floor reorg");
}

BOOST_AUTO_TEST_CASE(fork_choice_follows_work_not_height) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-work");
  const Chain trunk = sim.build_trunk(3, 0x01);

  const Chain A = sim.build_branch({trunk[0]}, 4, 0x02);
  sim.submit_chain(A);
  BOOST_REQUIRE_MESSAGE(sim.test.height() == 5, "taller easy branch A adopted first; got " << sim.test.height());
  const uint256 a_tip = sim.test.tip();

  Chain B = sim.build_branch({trunk[0]}, 2, 0x03);
  ReorgSim::set_hard_nbits(B.back());
  sim.submit_chain(B);

  BOOST_CHECK_MESSAGE(sim.test.height() == 3,
                      "the node reorged onto the SHORTER higher-work branch (height 3), not the taller one; got "
                          << sim.test.height());
  BOOST_CHECK_MESSAGE(sim.test.tip() != a_tip, "tip moved off the taller branch A");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the higher-work tip");
  sim.expect_matches_replay("after the higher-work reorg");
}

BOOST_AUTO_TEST_CASE(differential_fork_choice_and_coin_liveness_match_the_reference_model,
                     *boost::unit_test::label("slow")) {
  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  auto m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];
  specie::tx::Word coin1{}, coin2{};
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN1_AMOUNT, owner, specie::testfix::Coin1Salt(), coin1));
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN2_AMOUNT, owner, specie::testfix::Coin2Salt(), coin2));

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-diff");

  struct MB {
    int parent;
    int height;
    bool valid;
    int spends;
  };
  const int TRUNK = 11;
  std::vector<MB> M{{-1, 0, true, 0}};
  const Chain trunk = sim.build_trunk_to(TRUNK, owner);
  for (int i = 1; i <= TRUNK; ++i)
    M.push_back({i - 1, i, true, 0});

  auto coin_live_at = [&M](int idx, int bit) {
    for (int p = idx; p != 0; p = M[p].parent)
      if (M[p].spends & bit)
        return false;
    return true;
  };
  auto best_valid_idx = [&M]() {
    int best = 0;
    for (int i = 0; i < (int)M.size(); ++i) {
      bool ok = true;
      for (int p = i; p != 0; p = M[p].parent)
        if (!M[p].valid) {
          ok = false;
          break;
        }
      if (ok && M[i].height > M[best].height)
        best = i;
    }
    return best;
  };

  Chain main = trunk;
  std::vector<int> main_idx;
  for (int i = 0; i <= TRUNK; ++i)
    main_idx.push_back(i);
  int main_h = TRUNK;

  std::mt19937 rng(0x9E0F9Cu);
  int n_bad = 0, n_bad_heaviest = 0, n_reorg = 0, n_spend = 0, n_restart = 0, n_deep = 0, prev_h = TRUNK;
  for (int step = 0; step < 24; ++step) {
    const bool reorg_step = (rng() % 4 == 0);
    const bool deep = reorg_step && main_h >= 16 && (rng() % 2 == 0);
    const int back = deep ? 4 + (int)(rng() % 4) : (reorg_step ? 1 + (int)(rng() % 2) : 0);
    const int fork = std::max(10, main_h - back);
    const int len = deep ? back + 2 : 1 + (int)(rng() % 3);
    const bool bad = (rng() % 3 == 0);
    const int fidx = main_idx[fork];

    std::vector<SpecieTransaction> txs;
    int spends = 0;
    if (coin_live_at(fidx, 1) && (rng() % 2)) {
      txs.push_back(m.t1);
      spends |= 1;
    }
    if (coin_live_at(fidx, 2) && (rng() % 2)) {
      txs.push_back(m.tA);
      spends |= 2;
    }

    Chain prefix(main.begin(), main.begin() + fork);
    Chain branch = txs.empty() ? sim.build_branch(prefix, len, static_cast<uint8_t>(0x20 + step))
                               : sim.build_branch_txs(prefix, txs, len, static_cast<uint8_t>(0x20 + step));
    if (bad) {
      ReorgSim::corrupt_state_root(branch.back());
      ++n_bad;
    }
    if (spends)
      ++n_spend;

    int parent = fidx;
    std::vector<int> nidx;
    for (int j = 0; j < len; ++j) {
      const int sp = (j == 0 && !(bad && len == 1)) ? spends : 0;
      M.push_back({parent, fork + 1 + j, !(bad && j == len - 1), sp});
      parent = (int)M.size() - 1;
      nidx.push_back(parent);
    }
    sim.submit_chain(branch);

    const int win = best_valid_idx();
    BOOST_REQUIRE_MESSAGE(sim.test.height() == M[win].height,
                          "step " << step << ": real height " << sim.test.height() << " != model " << M[win].height);
    BOOST_REQUIRE_MESSAGE(sim.test.engine_tracks_tip(), "step " << step << ": engine root must track the tip");
    BOOST_REQUIRE_MESSAGE(sim.test.coin_live(coin1) == (coin_live_at(win, 1) ? 1 : 0),
                          "step " << step << ": coin1 liveness diverged from the winning chain");
    BOOST_REQUIRE_MESSAGE(sim.test.coin_live(coin2) == (coin_live_at(win, 2) ? 1 : 0),
                          "step " << step << ": coin2 liveness diverged from the winning chain");

    if (rng() % 5 == 0) {
      sim.test.restart();
      ++n_restart;
      BOOST_REQUIRE_MESSAGE(sim.test.height() == M[win].height,
                            "step " << step << ": restart height " << sim.test.height() << " != " << M[win].height);
      BOOST_REQUIRE_MESSAGE(sim.test.engine_tracks_tip(), "step " << step << ": restart engine must track the tip");
      BOOST_REQUIRE_MESSAGE(sim.test.coin_live(coin1) == (coin_live_at(win, 1) ? 1 : 0),
                            "step " << step << ": restart coin1 diverged");
      BOOST_REQUIRE_MESSAGE(sim.test.coin_live(coin2) == (coin_live_at(win, 2) ? 1 : 0),
                            "step " << step << ": restart coin2 diverged");
    }

    if (bad && fork + len > main_h && (fork + len) > M[win].height)
      ++n_bad_heaviest;
    const int valid_top = fork + (bad ? len - 1 : len);
    if (valid_top > main_h) {
      if (main_h - fork >= 4)
        ++n_deep;
      main.resize(fork);
      main_idx.resize(fork + 1);
      for (int j = 0; j < (bad ? len - 1 : len); ++j) {
        main.push_back(branch[j]);
        main_idx.push_back(nidx[j]);
      }
      main_h = valid_top;
    }
    if (sim.test.height() != prev_h)
      ++n_reorg;
    prev_h = sim.test.height();
  }
  BOOST_CHECK_MESSAGE(n_bad > 0 && n_reorg > 0 && n_bad_heaviest > 0 && n_spend > 0 && n_restart > 0 && n_deep > 0,
                      "fuzz coverage: bad=" << n_bad << " reorg=" << n_reorg << " bad_heaviest=" << n_bad_heaviest
                                            << " spend=" << n_spend << " restart=" << n_restart << " deep=" << n_deep
                                            << " (all must be > 0 or an axis is vacuous)");
  BOOST_CHECK_MESSAGE(sim.test.tip() == BlockHashOf(main.back()), "the tip is the model's winning chain tip");
  sim.expect_matches_replay("after the differential run");
}

BOOST_AUTO_TEST_CASE(bridge_reserve_rewinds_on_reorg_out_and_reapplies_on_reorg_back) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs, or keygen+sign on first run (~30s)");

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-bridge");
  const Chain trunk = sim.build_trunk_to(10, bt.owner);

  const Chain aBranch = sim.build_branch_seq(trunk, {{bt.reg}, {bt.lock}}, 0xA0);
  sim.submit_chain(aBranch);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 12);
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt, "A: the lock credited the reserve on chain");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "A: engine root tracks the bridge tip");
  sim.expect_matches_replay("A", {bt.chain_id});
  Chain aFull = trunk;
  aFull.insert(aFull.end(), aBranch.begin(), aBranch.end());

  const Chain bBranch = sim.build_branch(trunk, 3, 0xB0);
  sim.submit_chain(bBranch);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 13);
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == 0,
                      "B: the reorg disconnected the lock — reserve rewound to 0");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "B: engine root tracks the no-bridge tip");
  sim.expect_matches_replay("B", {bt.chain_id});

  const Chain aExt = sim.build_branch(aFull, 2, 0xA0);
  sim.submit_chain(aExt);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 14);
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt, "A': reconnecting A re-applied the reserve");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "A': engine root tracks the restored bridge tip");
  sim.expect_matches_replay("A'", {bt.chain_id});
}

BOOST_AUTO_TEST_CASE(fork_choice_selects_and_resumes_across_a_release_bearing_reorg) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs, or keygen+sign on first run (~40s)");

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-release-forkchoice");
  const Chain trunk = sim.build_trunk_to(10, bt.owner);

  const Chain base = sim.build_branch_seq(trunk, {{bt.reg}, {bt.lock}}, 0xA0);
  sim.submit_chain(base);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 12);
  BOOST_REQUIRE_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt, "base: the lock funded the reserve on chain");
  Chain baseFull = trunk;
  baseFull.insert(baseFull.end(), base.begin(), base.end());

  const uint64_t gross = 100'000;
  const specie::tx::Word dest = Wd(0xD0), nf = Wd(0x44);
  specie::tx::BlockRelease rel{};
  rel.chain_id = bt.chain_id;
  rel.gross = gross;
  rel.dest = dest;
  rel.nf = nf;
  specie::consensus::ReleaseEffect reff{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(rel, 13, reff) == specie::consensus::ReleaseGateError::Ok);
  const specie::tx::Word rcoin = reff.coin;

  const Chain A = sim.build_release_branch(baseFull, rel, RelWitness(), 0xA1);
  sim.submit_chain(A);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 13);
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt - gross,
                      "A: the release debited the reserve GROSS");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(rcoin) == 1, "A: the released coin is live in S");
  BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(), "A: fork choice is on the heaviest valid tip");
  sim.expect_matches_replay("A (release)", {bt.chain_id});
  Chain aFull = baseFull;
  aFull.insert(aFull.end(), A.begin(), A.end());

  const Chain B = sim.build_branch(baseFull, 3, 0xB0);
  sim.submit_chain(B);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 15);
  BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(), "B: fork choice SELECTED the heavier release-free branch");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt,
                      "B: the release was disconnected — reserve back to the FULL lock amount");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(rcoin) == 0, "B: the released coin is gone from S");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "B: engine root tracks the release-free tip");
  sim.expect_matches_replay("B (release disconnected)", {bt.chain_id});

  sim.test.restart();
  BOOST_CHECK_MESSAGE(sim.test.height() == 15, "restart resumed the heavier B tip");
  BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(),
                      "restart: still on the heaviest valid tip (fork choice resumed B)");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt,
                      "restart: bridge rebuilt from chain — reserve at the full lock amount, release NOT re-applied");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(rcoin) == 0, "restart: the released coin is still gone");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "restart: engine root tracks the resumed tip");
  sim.expect_matches_replay("restart on B", {bt.chain_id});

  const Chain aExt = sim.build_branch(aFull, 3, 0xA1);
  sim.submit_chain(aExt);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 16);
  BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(), "A': fork choice reorged BACK to the heavier release branch");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt - gross,
                      "A': reconnecting the release re-debited the reserve");
  BOOST_CHECK_MESSAGE(sim.test.coin_live(rcoin) == 1, "A': the released coin is live in S again");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "A': engine root tracks the restored release tip");
  sim.expect_matches_replay("A' (release reconnected)", {bt.chain_id});
}

// Invalidating the release block leaves no competing branch to connect, so nothing re-checks the
// bridge root in a header: the full-state replay and re-including the same release are what show the
// nullifier was rewound along with the reserve.
BOOST_AUTO_TEST_CASE(invalidating_a_release_block_rewinds_its_nullifier_and_reserve) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs");
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-release-invalidate");
  const Chain trunk = sim.build_trunk_to(10, bt.owner);
  const Chain base = sim.build_branch_seq(trunk, {{bt.reg}, {bt.lock}}, 0xA0);
  sim.submit_chain(base);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 12);
  Chain baseFull = trunk;
  baseFull.insert(baseFull.end(), base.begin(), base.end());

  specie::tx::BlockRelease rel{};
  rel.chain_id = bt.chain_id;
  rel.gross = 100'000;
  rel.dest = Wd(0xD0);
  rel.nf = Wd(0x44);
  const Chain A = sim.build_release_branch(baseFull, rel, RelWitness(), 0xA1);
  BOOST_REQUIRE(sim.submit(A[0]) == BlockSubmitOutcome::CONNECTED);
  BOOST_REQUIRE_EQUAL(sim.bridge_balance(bt.chain_id), bt.lock_amt - rel.gross);
  sim.expect_matches_replay("release connected", {bt.chain_id});

  BOOST_REQUIRE(sim.test.node->InvalidateBlock(BlockHashOf(A[0])));
  BOOST_REQUIRE_EQUAL(sim.test.height(), 12);
  BOOST_CHECK_EQUAL(sim.bridge_balance(bt.chain_id), bt.lock_amt);
  sim.expect_matches_replay("release invalidated", {bt.chain_id});

  const auto again = sim.test.node->AssembleTemplateBlockBytesWithReleases(Owner(0xA2), {rel}, {RelWitness()});
  BOOST_REQUIRE_MESSAGE(again.has_value(), "the rewound nullifier lets the same release be included again");
  BOOST_CHECK(sim.submit(*again) == BlockSubmitOutcome::CONNECTED);
  BOOST_CHECK_EQUAL(sim.bridge_balance(bt.chain_id), bt.lock_amt - rel.gross);
}

BOOST_AUTO_TEST_CASE(a_deep_reorg_rewinds_a_long_segment_of_coin_and_bridge_state) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs, or keygen+sign on first run (~40s)");

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-deep");
  const Chain trunk = sim.build_trunk_to(10, bt.owner);

  const Chain aBranch = sim.build_branch_seq(trunk, {{bt.reg}, {bt.lock}, {bt.spend3}, {}, {}, {}}, 0xA0);
  sim.submit_chain(aBranch);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 16);
  BOOST_CHECK_MESSAGE(sim.test.coin_live(bt.coin3) == 0, "A: coin3 spent inside the segment");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt, "A: the segment credited the reserve");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "A: engine tracks the deep-segment tip");
  sim.expect_matches_replay("A (deep segment)", {bt.chain_id});
  Chain aFull = trunk;
  aFull.insert(aFull.end(), aBranch.begin(), aBranch.end());

  const Chain bBranch = sim.build_branch(trunk, 7, 0xB0);
  sim.submit_chain(bBranch);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 17);
  BOOST_CHECK_MESSAGE(sim.test.coin_live(bt.coin3) == 1,
                      "B: the deep reorg disconnected the segment — coin3 live again");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == 0, "B: the deep reorg rewound the reserve to 0");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "B: engine tracks the replacement tip");
  sim.expect_matches_replay("B (6 blocks disconnected)", {bt.chain_id});

  const Chain aExt = sim.build_branch(aFull, 2, 0xA0);
  sim.submit_chain(aExt);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 18);
  BOOST_CHECK_MESSAGE(sim.test.coin_live(bt.coin3) == 0, "A': reconnecting the segment re-spent coin3");
  BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == bt.lock_amt, "A': reconnecting re-applied the reserve");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "A': engine tracks the restored deep tip");
  sim.expect_matches_replay("A' (deep segment reconnected)", {bt.chain_id});
}

BOOST_AUTO_TEST_CASE(a_reorg_past_expiry_strands_the_tx_while_a_non_expiring_sibling_resurrects) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs (signs on first run)");

  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-expiry");
  const Chain trunk = sim.build_trunk_to(12, bt.owner);
  BOOST_REQUIRE_MESSAGE(sim.test.coin_live(bt.coin3) == 1 && sim.test.coin_live(bt.coin4) == 1,
                        "both coins live + matured at h12");
  specie::tx::Word s3_id{}, exp_id{};
  BOOST_REQUIRE(specie::tx::Txid(bt.spend3, 3u, 0, s3_id) && specie::tx::Txid(bt.spend_exp, 3u, 0, exp_id));

  const Chain A = sim.build_branch_txs(trunk, {bt.spend3, bt.spend_exp}, 1, 0xA0);
  sim.submit_chain(A);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 13);
  BOOST_REQUIRE_MESSAGE(sim.test.coin_live(bt.coin3) == 0 && sim.test.coin_live(bt.coin4) == 0, "A: both coins spent");

  const Chain B = sim.build_branch(trunk, 7, 0xB0);
  sim.submit_chain(B);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 19);

  BOOST_CHECK_MESSAGE(sim.test.coin_live(bt.coin3) == 1 && sim.test.coin_live(bt.coin4) == 1,
                      "B: both coins live again (disconnected)");
  LOCK(::cs_main);
  auto& mp = sim.test.node->Mempool();
  BOOST_CHECK_MESSAGE(
      mp.Exists(s3_id),
      "the NON-expiring spend3 RESURRECTS into the mempool — still mineable at the new tip (expiry 1M > 19)");
  BOOST_CHECK_MESSAGE(
      !mp.Exists(exp_id),
      "spend_exp is STRANDED — the reorg carried it past its expiry (18 <= tip 19), so the re-add refuses it "
      "and it can never be re-mined; the only difference from spend3 is the expiry_height");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the reorged tip");
}

BOOST_AUTO_TEST_CASE(a_block_that_includes_an_expired_tx_is_rejected_by_consensus) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs");

  const sfs::path tmp = sfs::temp_directory_path() / "specie-consensus-expiry";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);
  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(kExpSmallExpiry + 1), specie::tx::Word{}});
  bb.txs.push_back(bt.spend_exp);
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  std::array<uint8_t, 32> block_hash{};
  block_hash.fill(0xE1);
  std::array<uint8_t, 48> state_root{};
  state_root.fill(0xEE);
  const std::vector<uint8_t> effects(4, 0x00);
  const auto make_entry = [](const FlatFilePos&) { return std::vector<uint8_t>{0x00}; };

  const auto r_past = commit.Connect(kExpSmallExpiry + 1,
                                     specie::consensus::BASE_FEE_GENESIS,
                                     block_hash,
                                     state_root,
                                     {},
                                     {},
                                     make_entry,
                                     body,
                                     effects,
                                     {});
  BOOST_CHECK_MESSAGE(
      r_past == specie::chainstate::CommitResult::EXPIRED_FAIL,
      "a block INCLUDING an expired tx (height 15 > expiry 14) is rejected by the consensus commit funnel "
      "(EXPIRED_FAIL), regardless of what the miner chose to include; got "
          << static_cast<int>(r_past));

  const auto r_at = commit.Connect(kExpSmallExpiry,
                                   specie::consensus::BASE_FEE_GENESIS,
                                   block_hash,
                                   state_root,
                                   {},
                                   {},
                                   make_entry,
                                   body,
                                   effects,
                                   {});
  BOOST_CHECK_MESSAGE(r_at != specie::chainstate::CommitResult::EXPIRED_FAIL,
                      "at height 14 == expiry 14 the tx is still includable — the expiry gate must not fire here; got "
                          << static_cast<int>(r_at));

  sfs::remove_all(tmp);
}
namespace {
struct AcceptAllReleaseVerifier final : specie::consensus::fold::ReleaseVerifier {
  int32_t VerifyBatch(uint64_t,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>,
                      std::span<const uint8_t>) override {
    return 0;
  }
};
}

// Release packing shares MAX_BRIDGE_PROOFS with the template's lock and register txs. A 32-record
// batch fills an empty template, and is left out once a pooled lock takes one of the 32 slots.
BOOST_AUTO_TEST_CASE(release_packing_counts_pooled_bridge_txs_against_the_proof_ceiling) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt), "load cached bridge txs");
  ReorgSim sim(sfs::temp_directory_path() / "specie-reorgsim-release-packing");
  auto& node = *sim.test.node;
  AcceptAllReleaseVerifier verifier;
  node.SetReleaseVerifier(&verifier);
  sim.build_trunk_to(10, bt.owner);

  SpecieTransaction::RegParams p{};
  p.burn_contract = Wd(0x11);
  p.anchor_genesis = Wd(0x12);
  p.recovery_rule = Wd(0x13);
  p.release_vk_commit = Wd(0x14);
  p.envelope_version = 1;
  p.staleness_window = 12;
  const specie::tx::Word cid = specie::tx::RegParamsChainId(p);
  node.SeedBridgeForTest(cid, p.anchor_genesis, 1'000'000'000ull);
  node.SeedRegWordsForTest(cid, p.release_vk_commit, p.burn_contract);
  node.SeedBridgeForTest(bt.chain_id, bt.reg.reg_params.anchor_genesis, 0);

  const uint32_t ceiling = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  specie::tx::ReleaseBatch batch;
  for (uint32_t i = 0; i < ceiling; ++i)
    batch.records.push_back({cid, 100'000ull, Wd(static_cast<uint8_t>(i)), Wd(static_cast<uint8_t>(0x80 + i))});
  batch.witness.b_cnt = ceiling;
  batch.witness.proof = std::vector<uint8_t>(128, 0xAA);
  batch.witness.vk = std::vector<uint8_t>(64, 0xCC);
  batch.witness.params[specie::tx::pw::BURN_CONTRACT] = p.burn_contract;
  batch.witness.params[specie::tx::pw::ANCHOR_GENESIS] = p.anchor_genesis;
  batch.witness.params[specie::tx::pw::RECOVERY_RULE] = p.recovery_rule;
  batch.witness.params[specie::tx::pw::RELEASE_VK_COMMIT] = p.release_vk_commit;
  specie::tx::Word cfg{};
  cfg[0] = 1;
  cfg[4] = 12;
  batch.witness.params[specie::tx::pw::CFG] = cfg;
  const auto r = node.SubmitReleaseBatchRpc(specie::tx::SerializeUnplaced(batch));
  BOOST_REQUIRE_MESSAGE(r.accepted, "the batch is admitted; verdict " << r.verdict);

  auto template_body = [&]() {
    const auto t = node.GetBlockTemplate(Owner(0x01));
    BOOST_REQUIRE_MESSAGE(t.has_value(), "a template is served");
    std::vector<uint8_t> raw(t->body_hex.size() / 2);
    for (size_t i = 0; i < raw.size(); ++i)
      raw[i] = static_cast<uint8_t>(std::strtoul(t->body_hex.substr(i * 2, 2).c_str(), nullptr, 16));
    specie::tx::BlockBody bb;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(raw, bb));
    return bb;
  };

  const auto empty_pool = template_body();
  BOOST_CHECK(empty_pool.txs.empty());
  BOOST_CHECK_EQUAL(empty_pool.releases.size(), static_cast<size_t>(ceiling));

  sim.test.accept(bt.lock);
  const auto with_lock = template_body();
  BOOST_REQUIRE_EQUAL(with_lock.txs.size(), 1u);
  BOOST_CHECK(with_lock.txs[0].version == specie::consensus::TX_VERSION_BRIDGE_LOCK);
  BOOST_CHECK_EQUAL(with_lock.releases.size(), 0u);
}

BOOST_AUTO_TEST_CASE(chaos_bridge_reserve_tracks_the_active_chain_under_random_events,
                     *boost::unit_test::label("slow")) {
  BridgeTxs bt;
  BOOST_REQUIRE_MESSAGE(LoadOrBuildBridgeTxs(bt),
                        "load cached bridge txs, or keygen+sign on first run (relative paths: run from the repo "
                        "root); the same loader is REQUIRED by the op-4 release case above, so skipping here left "
                        "the bridge-reserve reorg invariant unchecked while the suite reported success");
  const char* ev_env = std::getenv("CHAOS_BRIDGE_EVENTS");
  const int events = ev_env ? std::atoi(ev_env) : 30;
  std::mt19937_64 rng(0xB21D6Eull);

  ReorgSim sim(sfs::temp_directory_path() / "specie-chaos-bridge");
  const Chain trunk = sim.build_trunk_to(10, bt.owner);
  const Chain lbranch = sim.build_branch_seq(trunk, {{bt.reg}, {bt.lock}}, 0xA0);
  sim.submit_chain(lbranch);
  const uint256 lock_hash = BlockHashOf(lbranch.back());
  Chain lfull = trunk;
  for (const auto& b : lbranch)
    lfull.push_back(b);
  BOOST_REQUIRE_EQUAL(sim.bridge_balance(bt.chain_id), bt.lock_amt);

  std::vector<Chain> full{lfull};
  uint8_t owner = 0xB0;
  int n_zero = 0, n_credited = 0;
  auto lock_active = [&]() {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = sim.test.node->Chainstate().LookupBlockIndex(lock_hash);
    return pi && sim.test.node->Chainstate().IsOnActiveChain(pi);
  };
  auto check = [&](int i) {
    BOOST_REQUIRE_MESSAGE(
        !sim.test.halted(),
        "event " << i << ": the node HALTED (fatalError) on a valid reorg/invalidate/restart — it must stay running");
    const bool la = lock_active();
    (la ? n_credited : n_zero)++;
    BOOST_CHECK_MESSAGE(sim.bridge_balance(bt.chain_id) == (la ? bt.lock_amt : 0),
                        "event " << i << ": bridge reserve " << sim.bridge_balance(bt.chain_id) << " must be "
                                 << (la ? bt.lock_amt : 0) << " (lock on active chain=" << la
                                 << ") — the reserve must track the chain");
    BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "event " << i << ": engine root must track the tip");
  };

  for (int i = 0; i < events; ++i) {
    const int ev = rng() % 100;
    const Chain base = full[rng() % full.size()];
    if (ev < 38) {
      Chain nb = sim.build_branch(base, 1 + rng() % 3, owner++);
      Chain nf = base;
      for (auto& b : nb)
        nf.push_back(b);
      sim.submit_chain(nf);
      full.push_back(std::move(nf));
    } else if (ev < 62) {
      Chain nb = sim.build_branch(trunk, 2 + rng() % 3, owner++);
      ReorgSim::set_hard_nbits(nb.back());
      Chain nf = trunk;
      for (auto& b : nb)
        nf.push_back(b);
      sim.submit_chain(nf);
      full.push_back(std::move(nf));
    } else if (ev < 80) {
      Chain nb = sim.build_branch(lfull, 2 + rng() % 3, owner++);
      ReorgSim::set_hard_nbits(nb.back());
      Chain nf = lfull;
      for (auto& b : nb)
        nf.push_back(b);
      sim.submit_chain(nf);
      lfull = nf;
      full.push_back(nf);
    } else if (ev < 90) {
      uint256 target;
      {
        LOCK(::cs_main);
        const int h = sim.test.height();
        if (h > 0) {
          const ::CBlockIndex* b = sim.test.node->Chainstate().GetBlockAtHeight(1 + rng() % h);
          if (b)
            target = b->GetBlockHash();
        }
      }
      if (!target.IsNull())
        sim.test.node->InvalidateBlock(target);
    } else {
      sim.test.restart();
    }
    check(i);
  }
  if (!sim.test.halted())
    sim.expect_matches_replay("after the bridge chaos run", {bt.chain_id});
  BOOST_CHECK_MESSAGE(n_zero > 0 && n_credited > 0,
                      "vacuity: the reserve must be observed BOTH rewound (n_zero="
                          << n_zero << ") AND credited (n_credited=" << n_credited
                          << ") — else the rewind/reapply path was not exercised");
}

BOOST_AUTO_TEST_CASE(a_wrong_execroot_body_under_a_header_only_parent_parks_not_condemns) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-a2b-bodymismatch");
  const Chain trunk = sim.build_trunk(3, 0x01);

  Chain pb = sim.build_branch(trunk, 2, 0x02);
  const uint256 p_hash = BlockHashOf(pb[0]);
  ReorgSim::corrupt_exec_root(pb[1]);
  const uint256 b_hash = BlockHashOf(pb[1]);

  BOOST_REQUIRE_MESSAGE(sim.test.submit_header_only(pb[0]) != nullptr, "P's header is accepted (header-only)");
  sim.submit(pb[1]);
  BOOST_REQUIRE_MESSAGE(
      sim.test.status_of(b_hash) & BLOCK_HAVE_DATA,
      "B's body is stored despite the wrong execRoot — the receipt check deferred under a header-only parent");
  BOOST_REQUIRE_MESSAGE(!sim.test.is_failed(b_hash), "B is not condemned at receipt (the check was deferred)");
  BOOST_REQUIRE_EQUAL(sim.test.height(), 3);

  sim.submit(pb[0]);
  BOOST_CHECK_MESSAGE(!sim.test.is_failed(b_hash),
                      "a wrong-execRoot body under a header-only parent must PARK (BODY_MISMATCH), NOT be marked "
                      "BLOCK_FAILED_VALID — condemning durably fails a PoW-valid block + bans the honest peer ");
  BOOST_CHECK_MESSAGE(sim.test.height() == 4, "tip advances to the valid parent P (h4); B is parked, not connected");
  BOOST_CHECK_MESSAGE(!sim.test.is_failed(p_hash), "P (valid) connected");
  BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "engine root tracks the connected tip P");
}

BOOST_AUTO_TEST_CASE(swapped_parent_body_condemns_an_honest_child_KNOWN_RESIDUAL) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-swap-parent");
  const Chain trunk = sim.build_trunk(3, 0x01);
  const Chain P = sim.build_branch(trunk, 1, 0x50);
  const Chain Pp = sim.build_branch(trunk, 1, 0x51);
  sim.submit_chain(trunk);
  sim.submit(P.back());
  const uint256 p_hash = BlockHashOf(P.back());
  BOOST_REQUIRE_EQUAL(sim.test.height(), 4);
  Chain trunk_P = trunk;
  for (const auto& b : P)
    trunk_P.push_back(b);
  const Chain C = sim.build_branch(trunk_P, 1, 0x60);
  const uint256 c_hash = BlockHashOf(C.back());

  FlatFilePos p_pos;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = sim.test.node->Chainstate().LookupBlockIndex(p_hash);
    BOOST_REQUIRE(pi);
    p_pos = pi->GetBlockPos();
  }
  const std::vector<uint8_t> pp_body(Pp.back().begin() + CBlockHeader::HEADER_SIZE, Pp.back().end());
  BOOST_REQUIRE_MESSAGE(sim.test.node->Bodies().TestOverwriteBody(p_pos, pp_body),
                        "overwrote P's stored body with P''s same-length hash-valid frame");
  sim.test.restart();
  BOOST_REQUIRE_EQUAL(sim.test.height(), 4);
  BOOST_REQUIRE_MESSAGE(!sim.test.is_failed(p_hash), "P itself is not re-validated, so the swap does not condemn P");

  const auto co = sim.submit(C.back());
  BOOST_CHECK_MESSAGE(
      co == BlockSubmitOutcome::INVALID,
      "KNOWN RESIDUAL (CSM 4 ⚠): the receipt path condemns an HONEST child (rejects it consensus-INVALID and "
      "bans the relaying peer) on a hash-valid-but-wrong PARENT body — a self-eclipse on a torn LOCAL ancestor "
      "copy. Got outcome "
          << (int)co
          << ". INVERT when the receipt condemn gains the per-input payloadRoot "
             "intactness check: P's torn body must then read as OUR fault (SYSTEM_ERROR), never a verdict on honest C.");
  BOOST_CHECK_MESSAGE(sim.test.height() == 4, "the honest child did not connect — tip stranded at P");
}

BOOST_AUTO_TEST_CASE(a_spurious_matured_slots_body_is_refused_at_receipt_and_cannot_strand_the_child) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-o15-malformed-matured");
  const int N = static_cast<int>(sim.test.params->GetConsensus().nCoinbaseMaturity);

  const Chain trunk = sim.build_trunk(N, 0x01);
  BOOST_REQUIRE_EQUAL(sim.test.height(), N);
  const Chain P = sim.build_branch(trunk, 1, 0x50);
  Chain trunk_P = trunk;
  for (const auto& b : P)
    trunk_P.push_back(b);
  const Chain C = sim.build_branch(trunk_P, 1, 0x60);
  const uint256 c_hash = BlockHashOf(C.back());

  BOOST_REQUIRE(sim.test.submit_header_only(P.back()));
  BOOST_REQUIRE(sim.test.submit_header_only(C.back()));

  std::vector<uint8_t> c_bad(C.back().begin(), C.back().begin() + CBlockHeader::HEADER_SIZE);
  specie::tx::BlockBody cbb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(std::span<const uint8_t>(C.back().data() + CBlockHeader::HEADER_SIZE,
                                                                          C.back().size() - CBlockHeader::HEADER_SIZE),
                                                 cbb));
  BOOST_REQUIRE_MESSAGE(cbb.matured_slots.size() == 1u, "C genuinely matures block 2's single coinbase output");
  specie::tx::BlockBody bad = cbb;
  bad.matured_slots.push_back(0xDEADu);
  const std::vector<uint8_t> bad_body = specie::tx::SerializeBlockBody(bad);
  c_bad.insert(c_bad.end(), bad_body.begin(), bad_body.end());

  const auto obad = sim.submit(c_bad);
  BOOST_REQUIRE_MESSAGE(obad == BlockSubmitOutcome::INVALID,
                        "a spurious-matured body is REFUSED at the receipt payloadRoot check (matured is bound); got "
                            << (int)obad);
  BOOST_REQUIRE_MESSAGE(
      !sim.test.is_failed(c_hash),
      "C's header is NOT condemned — a payloadRoot-mismatching body refuses the BODY, not the valid header");

  BOOST_REQUIRE_MESSAGE(sim.submit(P.back()) == BlockSubmitOutcome::CONNECTED, "genuine parent body connects");
  BOOST_REQUIRE_EQUAL(sim.test.height(), N + 1);

  BOOST_REQUIRE_MESSAGE(sim.submit(C.back()) == BlockSubmitOutcome::CONNECTED,
                        "the honest child body connects (no stored malformed body shadows it)");
  BOOST_CHECK_MESSAGE(sim.test.height() == N + 2,
                      "the honest child connects to N+2; the strand is closed by the payloadRoot binding; tip is "
                          << sim.test.height());
  BOOST_CHECK_MESSAGE(!sim.test.is_failed(c_hash), "the honest child is live at the tip, not failed");
}

BOOST_AUTO_TEST_CASE(recovery_keeps_a_reconsidered_never_connected_block_below_scripts) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-5a-recovery");
  const Chain trunk = sim.build_trunk(3, 0x01);

  Chain D = sim.build_branch({trunk[0]}, 4, 0x02);
  ReorgSim::corrupt_state_root(D.back());
  sim.submit_chain(D);
  const uint256 d4 = BlockHashOf(D[2]);
  const uint256 d5 = BlockHashOf(D[3]);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 4);

  const Chain V = sim.build_branch({trunk[0]}, 6, 0x03);
  sim.submit_chain(V);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 7);

  sim.test.node->ReconsiderBlock(d5);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 7);

  auto is_scripts = [&](const uint256& h) {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = sim.test.node->Chainstate().LookupBlockIndex(h);
    return pi && pi->IsValid(BLOCK_VALID_SCRIPTS);
  };
  BOOST_REQUIRE_MESSAGE(!is_scripts(d5), "pre-restart: D5 was never connected, so it is not SCRIPTS-valid");

  sim.test.restart();

  BOOST_CHECK_MESSAGE(
      !is_scripts(d5),
      "a reconsidered, NEVER-connected block must NOT be raised to SCRIPTS by recovery — else BlockRequestAllowed "
      "serves this unvalidated (here invalid) block to peers, who discourage us");
  BOOST_CHECK_MESSAGE(
      is_scripts(d4),
      "control: a genuinely connected-then-reorged off-chain block persists at SCRIPTS and stays servable "
      "(the fix must not under-raise legitimately-validated fork blocks)");
}

BOOST_AUTO_TEST_CASE(bounded_exhaustive_arrival_orderings_all_converge_to_the_heaviest_valid_tip) {
  const sfs::path root = sfs::temp_directory_path() / "specie-bounded-exhaustive";
  sfs::remove_all(root);

  Chain A, B;
  {
    ReorgSim builder(root / "build");
    A = builder.build_branch({}, 3, 0xA0);
    B = builder.build_branch({}, 2, 0xB0);
    ReorgSim::set_hard_nbits(B[1]);
  }

  uint256 winner;
  arith_uint256 winner_work;
  {
    ReorgSim ref(root / "ref");
    for (const auto& b : A)
      ref.submit(b);
    for (const auto& b : B)
      ref.submit(b);
    BOOST_REQUIRE_MESSAGE(ref.test.height() == 2,
                          "the heaviest VALID chain is the shorter hard-nBits B (height 2), got " << ref.test.height());
    BOOST_REQUIRE_MESSAGE(ref.test.tip_is_heaviest_valid(), "reference tip is independently the max-valid-work chain");
    winner = ref.test.tip();
    winner_work = ref.test.tip_work();
  }

  int run = 0, orderings = 0;
  for (int mask = 0; mask < 32; ++mask) {
    if (__builtin_popcount(mask) != 2)
      continue;
    ++orderings;
    std::vector<const Bytes*> order;
    int ai = 0, bi = 0;
    for (int slot = 0; slot < 5; ++slot)
      order.push_back((mask & (1 << slot)) ? &B[bi++] : &A[ai++]);

    for (int variant = 0; variant < 2; ++variant) {
      const int rpos = (variant == 0) ? -1 : (run % 6);
      ReorgSim s(root / ("ex" + std::to_string(run++)));
      for (int j = 0; j < 5; ++j) {
        s.submit(*order[j]);
        if (j + 1 == rpos)
          s.test.restart();
      }
      if (rpos == 5)
        s.test.restart();
      if (variant == 1)
        for (int j = 0; j < 5; ++j)
          s.submit(*order[j]);

      BOOST_CHECK_MESSAGE(s.test.tip() == winner,
                          "mask " << mask << " variant " << variant
                                  << ": arrival order settled on a DIFFERENT tip than the "
                                     "canonical order — fork choice is order-DEPENDENT");
      BOOST_CHECK_MESSAGE(s.test.height() == 2, "mask " << mask << ": converged tip must be at height 2 (branch B)");
      BOOST_CHECK_MESSAGE(s.test.tip_work() == winner_work,
                          "mask " << mask << ": converged tip work must match the winner");
      BOOST_CHECK_MESSAGE(s.test.tip_is_heaviest_valid(),
                          "mask " << mask << ": settled tip must be the max-valid-work chain");
      BOOST_CHECK_MESSAGE(s.test.engine_tracks_tip(), "mask " << mask << ": engine root must track the settled tip");
    }
  }
  BOOST_CHECK_MESSAGE(orderings == 10, "all C(5,2)=10 arrival interleavings enumerated, got " << orderings);
  sfs::remove_all(root);
}

BOOST_AUTO_TEST_CASE(chaos_headers_first_arrival_orderings_converge_to_the_heaviest_bodied_chain) {
  auto envi = [](const char* k, int d) {
    const char* v = std::getenv(k);
    return v ? std::atoi(v) : d;
  };
  const int seeds = envi("CHAOS_HF_SEEDS", 10);
  const sfs::path root = sfs::temp_directory_path() / "specie-hf";
  sfs::remove_all(root);

  Chain A, B;
  uint256 winner;
  arith_uint256 winner_work;
  {
    ReorgSim builder(root / "build");
    A = builder.build_branch({}, 3, 0xA0);
    B = builder.build_branch({}, 2, 0xB0);
    ReorgSim::set_hard_nbits(B[1]);
    ReorgSim ref(root / "ref");
    for (const auto& b : A)
      ref.submit(b);
    for (const auto& b : B)
      ref.submit(b);
    BOOST_REQUIRE_EQUAL(ref.test.height(), 2);
    winner = ref.test.tip();
    winner_work = ref.test.tip_work();
  }
  struct Blk {
    const Bytes* bytes;
    int parent;
  };
  const std::vector<Blk> blks = {{&A[0], -1}, {&A[1], 0}, {&A[2], 1}, {&B[0], -1}, {&B[1], 3}};

  for (int sd = 0; sd < seeds; ++sd) {
    std::mt19937_64 rng(7000 + sd);
    ReorgSim sim(root / ("hf" + std::to_string(sd)));
    std::vector<bool> hdr_done(blks.size(), false), body_done(blks.size(), false);
    std::vector<std::pair<int, bool>> items;
    for (int k = 0; k < (int)blks.size(); ++k) {
      items.push_back({k, false});
      items.push_back({k, true});
    }
    std::shuffle(items.begin(), items.end(), rng);

    int remaining = (int)items.size(), guard = 0;
    while (remaining > 0 && guard++ < 100) {
      for (const auto& it : items) {
        const int k = it.first;
        const bool body = it.second;
        if (body ? body_done[k] : hdr_done[k])
          continue;
        if (!body) {
          if (blks[k].parent >= 0 && !hdr_done[blks[k].parent])
            continue;
          sim.test.submit_header_only(*blks[k].bytes);
          hdr_done[k] = true;
          --remaining;
        } else {
          if (!hdr_done[k])
            continue;
          sim.submit(*blks[k].bytes);
          body_done[k] = true;
          --remaining;
          if (!sim.test.halted()) {
            BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(),
                                "seed " << (7000 + sd)
                                        << ": after a body arrives the tip must be the heaviest "
                                           "FULLY-BODIED valid chain (a body-less ancestor is not connectable)");
            BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "seed " << (7000 + sd) << ": engine tracks tip");
          }
        }
      }
    }
    BOOST_REQUIRE_MESSAGE(remaining == 0, "seed " << (7000 + sd) << ": all header/body items delivered (no deadlock)");
    BOOST_CHECK_MESSAGE(
        sim.test.tip() == winner,
        "seed " << (7000 + sd)
                << ": headers-first arrival converged to the heaviest bodied chain b2 regardless of order");
    BOOST_CHECK_EQUAL(sim.test.height(), 2);
    BOOST_CHECK_MESSAGE(sim.test.tip_work() == winner_work,
                        "seed " << (7000 + sd) << ": converged tip carries the winner work");
  }
  sfs::remove_all(root);
}

BOOST_AUTO_TEST_CASE(prover_verdict_real_gate_transient_withholds_and_stabilize_converges) {
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  ReorgSim sim(sfs::temp_directory_path() / "specie-pv-struct");
  FlappingVerifier verifier;
  verifier.rc = 0;
  sim.test.node->SetAggproofEnforce(true);
  sim.test.node->SetAggregateVerifier(&verifier);

  const Chain trunk = sim.build_trunk(LAG, 1);
  BOOST_REQUIRE_EQUAL(sim.test.height(), LAG);
  const uint256 covroot = sim.test.tip();
  BOOST_REQUIRE(sim.test.node->AggStore());
  BOOST_REQUIRE(sim.test.node->AggStore()->Write(covroot, std::vector<uint8_t>{0xAB, 0xCD}));

  auto drive = [&] {
    LOCK(::cs_main);
    sim.test.node->Chainstate().ReconsiderCoverage();
    sim.test.node->Chainstate().ActivateBestChain(nullptr);
  };
  auto no_failed = [&] {
    LOCK(::cs_main);
    for (const auto& [h, bi] : sim.test.node->Chainstate().BlockManagerForRecovery().GetBlockIndex())
      if (bi.nStatus & BLOCK_FAILED_VALID)
        return false;
    return true;
  };

  using specie::consensus::fold::VERIFIER_UNAVAILABLE;
  using specie::consensus::fold::VK_UNAVAILABLE;

  verifier.rc = VERIFIER_UNAVAILABLE;
  const Chain br = sim.build_branch(trunk, LAG, 0x02);
  for (const auto& b : br)
    sim.submit(b);
  drive();
  BOOST_CHECK_MESSAGE(sim.test.height() == LAG,
                      "rc<0 (prover busy): the branch is withheld, tip stays at the ramp; got h=" << sim.test.height());
  BOOST_CHECK_MESSAGE(no_failed(), "a transient rc<0 must NEVER condemn a block");
  BOOST_CHECK_MESSAGE(!sim.test.halted(), "a coverage rc<0 must NEVER halt the node");

  for (int32_t rc : {4, VK_UNAVAILABLE, VERIFIER_UNAVAILABLE, 0, 4, VERIFIER_UNAVAILABLE, VK_UNAVAILABLE}) {
    verifier.rc = rc;
    drive();
    BOOST_CHECK_MESSAGE(no_failed(),
                        "verifier rc=" << rc << " condemned a block (coverage must withhold, not condemn)");
    BOOST_CHECK_MESSAGE(!sim.test.halted(), "verifier rc=" << rc << " halted the node (coverage is not a fatal fault)");
  }

  sim.test.node->AggStore()->Write(covroot, std::vector<uint8_t>{0xAB, 0xCD});
  verifier.rc = 0;
  drive();
  BOOST_CHECK_MESSAGE(sim.test.height() == 2 * LAG,
                      "rc==0: the withheld branch converges and connects; got h=" << sim.test.height());
  BOOST_CHECK(sim.test.engine_tracks_tip());
}

BOOST_AUTO_TEST_CASE(verifier_recovery_alone_retries_withheld_blocks_via_production_path) {
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  ReorgSim sim(sfs::temp_directory_path() / "specie-pv-recover-retry");
  FlappingVerifier verifier;
  verifier.rc = 0;
  sim.test.node->SetAggproofEnforce(true);
  sim.test.node->SetAggregateVerifier(&verifier);

  const Chain trunk = sim.build_trunk(LAG, 1);
  const uint256 covroot = sim.test.tip();
  BOOST_REQUIRE(sim.test.node->AggStore() &&
                sim.test.node->AggStore()->Write(covroot, std::vector<uint8_t>{0xAB, 0xCD}));

  using specie::consensus::fold::VERIFIER_UNAVAILABLE;

  verifier.rc = VERIFIER_UNAVAILABLE;
  const Chain br = sim.build_branch(trunk, LAG, 0x02);
  for (const auto& b : br)
    sim.submit(b);
  BOOST_REQUIRE_MESSAGE(sim.test.height() == LAG, "rc<0: the branch is withheld, tip stays at the ramp");
  BOOST_CHECK_MESSAGE(
      sim.test.node->CoverageRetryArmedForTest(),
      "the gate ARMED the coverage re-drive on a transient (rc<0) withhold — without this nothing schedules a retry");

  BOOST_CHECK_MESSAGE(
      sim.test.node->RetryWithheldCoverageOnceForTest(),
      "still down: the production re-drive re-issues the verify, stays stuck, and re-arms for another attempt");
  BOOST_CHECK_MESSAGE(sim.test.height() == LAG, "still down: tip has not moved");

  verifier.rc = 0;
  const bool still_stuck = sim.test.node->RetryWithheldCoverageOnceForTest();
  BOOST_CHECK_MESSAGE(!still_stuck, "verifier recovered: the production re-drive converges and DISARMS (not stuck)");
  BOOST_CHECK_MESSAGE(
      sim.test.height() == 2 * LAG,
      "verifier recovery ALONE retried the withheld branch to the covered tip — through the production path, "
      "with no new block/aggregate and no manual reconsideration; got h="
          << sim.test.height());
  BOOST_CHECK_MESSAGE(!sim.test.node->CoverageRetryArmedForTest(), "converged → the arm is cleared");
  BOOST_CHECK(sim.test.engine_tracks_tip());
}

BOOST_AUTO_TEST_CASE(chaos_prover_verdict_under_churn, *boost::unit_test::label("slow")) {
  auto envi = [](const char* k, int d) {
    const char* v = std::getenv(k);
    return v ? std::atoi(v) : d;
  };
  const int seeds = envi("CHAOS_PV_SEEDS", 4), events = envi("CHAOS_PV_EVENTS", 50);
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int32_t RCS[] = {0, specie::consensus::fold::VERIFIER_UNAVAILABLE, 4, specie::consensus::fold::VK_UNAVAILABLE};
  int n_withheld = 0, n_connected = 0;

  for (int sd = 0; sd < seeds; ++sd) {
    const uint64_t seed = 9000 + sd;
    std::mt19937_64 rng(seed);
    FlappingVerifier verifier;
    verifier.rc = 0;
    const sfs::path root = sfs::temp_directory_path() / ("specie-pv-chaos-" + std::to_string(sd));
    sfs::remove_all(root);
    ReorgSim sim(root);
    auto install = [&] {
      sim.test.node->SetAggproofEnforce(true);
      sim.test.node->SetAggregateVerifier(&verifier);
    };
    install();
    const Chain trunk = sim.build_trunk(LAG, 1);
    const uint256 covroot = sim.test.tip();
    auto seed_cov = [&] { sim.test.node->AggStore()->Write(covroot, std::vector<uint8_t>{0xAB, 0xCD}); };
    seed_cov();
    auto drive = [&] {
      LOCK(::cs_main);
      sim.test.node->Chainstate().ReconsiderCoverage();
      sim.test.node->Chainstate().ActivateBestChain(nullptr);
    };
    auto no_failed = [&] {
      LOCK(::cs_main);
      for (const auto& [h, bi] : sim.test.node->Chainstate().BlockManagerForRecovery().GetBlockIndex())
        if (bi.nStatus & BLOCK_FAILED_VALID)
          return false;
      return true;
    };
    uint8_t owner = 20;

    for (int i = 0; i < events; ++i) {
      const int ev = rng() % 100;
      if (ev < 28) {
        Chain nb = sim.build_branch(trunk, 1 + rng() % LAG, owner++);
        for (const auto& b : nb)
          sim.submit(b);
      } else if (ev < 46) {
        verifier.rc = RCS[rng() % 4];
        drive();
      } else if (ev < 60) {
        Chain nb = sim.build_branch(trunk, 1 + rng() % LAG, owner++);
        ReorgSim::set_hard_nbits(nb.back());
        for (const auto& b : nb)
          sim.submit(b);
      } else if (ev < 74) {
        seed_cov();
        verifier.rc = 0;
        drive();
      } else if (ev < 88) {
        verifier.rc = specie::consensus::fold::VERIFIER_UNAVAILABLE;
        drive();
      } else {
        sim.test.restart();
        install();
        seed_cov();
      }
      BOOST_CHECK_MESSAGE(no_failed(),
                          "seed " << seed << " ev " << i << ": coverage churn condemned a block (BLOCK_FAILED_VALID)");
      if (!sim.test.halted()) {
        BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(),
                            "seed " << seed << " ev " << i << ": engine must track the tip");
        (sim.test.height() > LAG ? n_connected : n_withheld)++;
      } else {
        BOOST_CHECK_MESSAGE(false,
                            "seed " << seed << " ev " << i
                                    << ": coverage churn HALTED the node (coverage is not a fatal fault)");
      }
    }
  }
  if (seeds * events >= 150)
    BOOST_CHECK_MESSAGE(
        n_withheld > 0 && n_connected > 0,
        "vacuity: both the withheld (tip at ramp) and connected (tip past ramp) states must be observed "
        "(withheld="
            << n_withheld << " connected=" << n_connected << ") — else the rc flap did nothing");
}

BOOST_AUTO_TEST_CASE(chaos_random_reorg_sequences_hold_the_invariants, *boost::unit_test::label("slow")) {
  auto envi = [](const char* k, int d) {
    const char* v = std::getenv(k);
    return v ? std::atoi(v) : d;
  };
  const int seeds = envi("CHAOS_SEEDS", 3), events = envi("CHAOS_EVENTS", 40);
  const int seed_base = envi("CHAOS_SEED_BASE", 2000);

  int n_torn_attempt = 0, n_torn_fired = 0;
  int n_cov_withhold = 0, n_cov_land = 0;
  int n_value_mined = 0;
  int n_converged_withheld = 0;

  specie::tx::Word fowner{};
  std::vector<std::vector<uint8_t>> fsigs;
  const bool have_value = LoadFixture(fowner, fsigs) && (int)fsigs.size() == specie::testfix::FIXTURE_NSIGS;
  specie::testfix::MechanicsTxs mtx{};
  if (have_value) {
    mtx = specie::testfix::BuildMechanicsTxs(fowner);
    mtx.t1.inputs[0].sig = fsigs[0];
    mtx.tA.inputs[0].sig = fsigs[3];
  }

  for (int sd = 0; sd < seeds; ++sd) {
    const uint64_t seed = seed_base + sd;
    BOOST_TEST_MESSAGE("chaos-real seed " << seed);
    std::mt19937_64 rng(seed);
    const sfs::path root = sfs::temp_directory_path() / ("specie-chaos-real-" + std::to_string(sd));
    sfs::remove_all(root);
    ReorgSim sim(root);
    sim.test.enable_coverage_control();
    std::vector<Chain> full;
    std::vector<int> full_mask;
    std::vector<uint256> withheld;
    full.push_back(have_value ? sim.build_trunk_to(11, fowner) : sim.build_trunk(2, 1));
    full_mask.push_back(0);
    uint8_t owner = 10;
    auto submit_full = [&](const Chain& c) {
      for (const auto& b : c)
        sim.submit(b);
    };

    for (int i = 0; i < events; ++i) {
      const int ev = rng() % 100;
      const size_t bidx = rng() % full.size();
      const Chain base = full[bidx];
      const int base_mask = full_mask[bidx];
      if (ev < 45) {
        std::vector<SpecieTransaction> txs;
        int mask = base_mask;
        if (have_value && rng() % 3 == 0) {
          if (!(mask & 1)) {
            txs.push_back(mtx.t1);
            mask |= 1;
          } else if (!(mask & 2)) {
            txs.push_back(mtx.tA);
            mask |= 2;
          }
        }
        Chain nb = txs.empty() ? sim.build_branch(base, 1 + rng() % 3, owner++)
                               : sim.build_branch_txs(base, txs, 1 + rng() % 3, owner++);
        if (!txs.empty())
          ++n_value_mined;
        Chain nf = base;
        for (auto& b : nb)
          nf.push_back(b);
        submit_full(nf);
        full.push_back(std::move(nf));
        full_mask.push_back(mask);
      } else if (ev < 62) {
        Chain nb = sim.build_branch(base, 1 + rng() % 2, owner++);
        ReorgSim::set_hard_nbits(nb.back());
        Chain nf = base;
        for (auto& b : nb)
          nf.push_back(b);
        submit_full(nf);
        full.push_back(std::move(nf));
        full_mask.push_back(base_mask);
      } else if (ev < 74) {
        Chain nb = sim.build_branch(base, 1, owner++);
        submit_full(base);
        ReorgSim::corrupt_state_root(nb.back());
        sim.submit(nb.back());
      } else if (ev < 80) {
        uint256 target;
        {
          LOCK(::cs_main);
          const int hgt = sim.test.height();
          if (hgt > 0) {
            const ::CBlockIndex* b = sim.test.node->Chainstate().GetBlockAtHeight(1 + rng() % hgt);
            if (b)
              target = b->GetBlockHash();
          }
        }
        if (!target.IsNull())
          sim.test.node->InvalidateBlock(target);
      } else if (ev < 82) {
        sim.test.node->ReconsiderBlock(sim.test.tip());
      } else if (ev < 90) {
        const int mode = (withheld.empty() || rng() % 4 == 0) ? 0 : 1 + (int)(rng() % 2);
        if (mode == 0) {
          Chain nb = sim.build_branch(base, 1 + rng() % 2, owner++);
          ReorgSim::set_hard_nbits(nb.back());
          Chain nf = base;
          for (auto& b : nb)
            nf.push_back(b);
          const uint256 leaf = BlockHashOf(nf.back());
          sim.test.set_covered(leaf, false);
          submit_full(nf);
          full.push_back(std::move(nf));
          full_mask.push_back(base_mask);
          withheld.push_back(leaf);
          ++n_cov_withhold;
        } else if (mode == 1) {
          const size_t k = rng() % withheld.size();
          const uint256 leaf = withheld[k];
          withheld.erase(withheld.begin() + k);
          sim.test.set_covered(leaf, true);
          {
            LOCK(::cs_main);
            sim.test.node->Chainstate().ReconsiderCoverage();
            sim.test.node->Chainstate().ActivateBestChain(nullptr);
          }
          ++n_cov_land;
        } else {
          const uint256 leaf = withheld[rng() % withheld.size()];
          sim.test.set_covered(leaf, true);
          {
            LOCK(::cs_main);
            sim.test.node->Chainstate().ReconsiderCoverage();
          }
          sim.test.set_covered(leaf, false);
          {
            LOCK(::cs_main);
            sim.test.node->Chainstate().ActivateBestChain(nullptr);
          }
          {
            LOCK(::cs_main);
            const ::CBlockIndex* pi = sim.test.node->Chainstate().LookupBlockIndex(leaf);
            bool ancestry_clean = true;
            for (const ::CBlockIndex* p = pi ? pi->pprev : nullptr; p; p = p->pprev)
              if (p->nStatus & BLOCK_FAILED_VALID) {
                ancestry_clean = false;
                break;
              }
            if (pi && ancestry_clean)
              BOOST_CHECK_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID),
                                  "a coverage-lost candidate on a VALID chain must be DROPPED, not condemned (seed "
                                      << seed << " event " << i << ")");
          }
        }
      } else if (ev < 94) {
        Chain nb = sim.build_branch(base, 1 + rng() % 2, owner++);
        ReorgSim::set_hard_nbits(nb.back());
        Chain nf = base;
        for (auto& b : nb)
          nf.push_back(b);
        const uint256 leaf = BlockHashOf(nf.back());
        ++n_torn_attempt;
        sim.test.fail_body_reads(true);
        for (const auto& b : nf)
          if (sim.submit(b) == BlockSubmitOutcome::SYSTEM_ERROR)
            ++n_torn_fired;
        sim.test.fail_body_reads(false);
        if (!sim.test.halted()) {
          LOCK(::cs_main);
          const ::CBlockIndex* pi = sim.test.node->Chainstate().LookupBlockIndex(leaf);
          if (pi)
            BOOST_CHECK_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID),
                                "a torn OWN-body read must fail closed, NOT condemn the block (seed "
                                    << seed << " event " << i << ")");
        }
        submit_full(nf);
        full.push_back(std::move(nf));
        full_mask.push_back(base_mask);
      } else {
        sim.test.restart();
        sim.test.m_uncovered.clear();
        withheld.clear();
      }
      if (!sim.test.halted()) {
        BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(),
                            "coin-state root must track the active tip after event " << i << " (seed " << seed << ")");
        BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(),
                            "active tip must carry the max valid chainwork after event "
                                << i << " (seed " << seed
                                << ") — a lighter tip means fork choice left a heavier fully-valid chain unadopted");
      }
    }
    if (!sim.test.halted()) {
      const bool had_withheld = !withheld.empty();
      sim.test.m_uncovered.clear();
      withheld.clear();
      {
        LOCK(::cs_main);
        sim.test.node->Chainstate().ReconsiderCoverage();
        sim.test.node->Chainstate().ActivateBestChain(nullptr);
      }
      BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(),
                          "LIVENESS (seed " << seed
                                            << "): after landing all coverage the tip must reach the heaviest "
                                               "valid chain — a withheld valid chain was permanently stranded");
      const arith_uint256 tip1 = sim.test.tip_work();
      {
        LOCK(::cs_main);
        sim.test.node->Chainstate().ActivateBestChain(nullptr);
      }
      BOOST_CHECK_MESSAGE(sim.test.tip_work() == tip1,
                          "LIVENESS (seed " << seed
                                            << "): the tip must be a FIXED POINT after convergence — it moved on "
                                               "a second re-drive (oscillation)");
      if (had_withheld)
        ++n_converged_withheld;
      sim.expect_matches_replay("chaos seed " + std::to_string(seed));
    }
    sfs::remove_all(root);
  }
  BOOST_TEST_MESSAGE("chaos coverage: torn " << n_torn_fired << "/" << n_torn_attempt << " withhold " << n_cov_withhold
                                             << " land " << n_cov_land << " value " << n_value_mined << " converged "
                                             << n_converged_withheld);
  if (events >= 40) {
    BOOST_CHECK_MESSAGE(n_torn_fired > 0,
                        "torn-body fault never fired across "
                            << n_torn_attempt
                            << " attempts — the event is vacuous "
                               "(reorgs are not re-reading off-main ancestor bodies under the fault)");
    BOOST_CHECK_MESSAGE(n_cov_withhold > 0 && n_cov_land > 0,
                        "the coverage withhold/land cycle did not both execute (withhold="
                            << n_cov_withhold << " land=" << n_cov_land
                            << ") — the coverage axis is vacuous; the differential oracle checks their correctness");
    if (have_value)
      BOOST_CHECK_MESSAGE(n_value_mined > 0,
                          "no value spend was ever mined — the coin-state axis is vacuous (engine_tracks_tip only saw "
                          "coinbase-only blocks, never a spend rewound/reapplied across a reorg)");
    BOOST_CHECK_MESSAGE(n_converged_withheld > 0,
                        "terminal liveness never landed a still-withheld chain (n_converged_withheld="
                            << n_converged_withheld
                            << ") — the convergence oracle is vacuous (no seed ended with a withheld branch to adopt)");
  }
}

BOOST_AUTO_TEST_CASE(chaos_headers_first_under_reorgs_holds_the_invariants, *boost::unit_test::label("slow")) {
  auto envi = [](const char* k, int d) {
    const char* v = std::getenv(k);
    return v ? std::atoi(v) : d;
  };
  const int seeds = envi("CHAOS_HFC_SEEDS", 6), events = envi("CHAOS_HFC_EVENTS", 40);
  int n_hdr_first = 0, n_body_delivered = 0;

  for (int sd = 0; sd < seeds; ++sd) {
    const uint64_t seed = 8000 + sd;
    std::mt19937_64 rng(seed);
    const sfs::path root = sfs::temp_directory_path() / ("specie-hfc-" + std::to_string(sd));
    sfs::remove_all(root);
    ReorgSim sim(root);
    std::vector<Chain> full;
    std::vector<Bytes> pending;
    full.push_back(sim.build_trunk(2, 1));
    uint8_t owner = 10;
    auto submit_full = [&](const Chain& c) {
      for (const auto& b : c)
        sim.submit(b);
    };

    for (int i = 0; i < events; ++i) {
      const int ev = rng() % 100;
      const Chain base = full[rng() % full.size()];
      if (ev < 30) {
        Chain nb = sim.build_branch(base, 1 + rng() % 3, owner++);
        Chain nf = base;
        for (auto& b : nb)
          nf.push_back(b);
        submit_full(nf);
        full.push_back(std::move(nf));
      } else if (ev < 52) {
        Chain nb = sim.build_branch(base, 1 + rng() % 2, owner++);
        if (rng() % 2)
          ReorgSim::set_hard_nbits(nb.back());
        submit_full(base);
        for (const auto& b : nb) {
          sim.test.submit_header_only(b);
          pending.push_back(b);
          ++n_hdr_first;
        }
        Chain nf = base;
        for (auto& b : nb)
          nf.push_back(b);
        full.push_back(std::move(nf));
      } else if (ev < 74) {
        if (!pending.empty()) {
          const size_t k = rng() % pending.size();
          sim.submit(pending[k]);
          pending.erase(pending.begin() + k);
          ++n_body_delivered;
        }
      } else if (ev < 86) {
        uint256 target;
        {
          LOCK(::cs_main);
          const int h = sim.test.height();
          if (h > 0) {
            const ::CBlockIndex* b = sim.test.node->Chainstate().GetBlockAtHeight(1 + rng() % h);
            if (b)
              target = b->GetBlockHash();
          }
        }
        if (!target.IsNull())
          sim.test.node->InvalidateBlock(target);
      } else {
        sim.test.restart();
        pending.clear();
      }
      if (!sim.test.halted()) {
        BOOST_CHECK_MESSAGE(sim.test.tip_is_heaviest_valid(),
                            "seed " << seed << " event " << i
                                    << ": tip must be the heaviest fully-bodied valid chain "
                                       "(a body-less ancestor is unconnectable) under headers-first + reorg churn");
        BOOST_CHECK_MESSAGE(sim.test.engine_tracks_tip(), "seed " << seed << " event " << i << ": engine tracks tip");
      }
    }
    if (!sim.test.halted())
      sim.expect_matches_replay("headers-first chaos seed " + std::to_string(seed));
    sfs::remove_all(root);
  }
  if (seeds * events >= 200) {
    BOOST_CHECK_MESSAGE(n_hdr_first > 0, "no block was ever delivered header-first — the axis is vacuous");
    BOOST_CHECK_MESSAGE(n_body_delivered > 0, "no queued body was ever delivered — the axis is vacuous");
  }
}

namespace {
struct ScriptableFold final : specie::consensus::fold::IStatelessFold {
  std::array<uint8_t, 32> gid{};
  int32_t next_rc = specie::consensus::fold::kFoldSuccess;
  std::function<void()> on_fold;
  explicit ScriptableFold(std::array<uint8_t, 32> g) : gid(g) {}
  int32_t Fold(std::span<const uint8_t>,
               std::span<const uint8_t> block_wire,
               std::span<const uint8_t>,
               std::vector<uint8_t>& out_agg) override {
    if (on_fold) {
      auto f = on_fold;
      on_fold = nullptr;
      f();
    }
    if (next_rc != specie::consensus::fold::kFoldSuccess) {
      const int32_t rc = next_rc;
      next_rc = specie::consensus::fold::kFoldSuccess;
      return rc;
    }
    const std::array<uint8_t, 48> groot = specie::consensus::RGenesisStateRootBytes();
    const auto s = specie::consensus::fold::MockAggregateSentinel(
        block_wire.subspan(0, static_cast<size_t>(specie::consensus::HEADER_BYTES)),
        groot,
        gid);
    out_agg.assign(s.begin(), s.end());
    return specie::consensus::fold::kFoldSuccess;
  }
};
ScriptableFold* ArmProducer(SimNode& s) {
  std::array<uint8_t, 32> gid{};
  const uint256 gh = s.params->GenesisBlock().GetHash();
  std::memcpy(gid.data(), gh.begin(), 32);
  auto fold = std::make_unique<ScriptableFold>(gid);
  auto* p = fold.get();
  s.node->BuildProducerEnv();
  s.node->SetFoldClient(std::move(fold));
  return p;
}
int64_t DriveProducer(SimNode& s, int max_passes = 300) {
  int64_t cov = s.node->ProducerCoverageForTest(), prev = -1;
  for (int i = 0; i < max_passes && cov != prev; ++i) {
    prev = cov;
    s.node->DriveProducerOnceForTest();
    cov = s.node->ProducerCoverageForTest();
  }
  return cov;
}
void CheckProducerInvariants(SimNode& s) {
  const int64_t cov = s.node->ProducerCoverageForTest();
  const int64_t th = s.node->ProducerTrailingHeightForTest();
  BOOST_CHECK_MESSAGE(cov >= 0 && cov <= s.height(), "cov " << cov << " in [0, tip " << s.height() << "]");
  BOOST_CHECK_MESSAGE(th == cov, "trailing height " << th << " tracks cov " << cov);
  if (th > 0) {
    specie::ledger::Word hr{};
    BOOST_REQUIRE(s.node->GetConfirmedStateRoot(th, hr));
    BOOST_CHECK_MESSAGE(s.node->ProducerTrailingRootForTest() == hr,
                        "trailing root must equal header(" << th << ").stateRoot — never a stale/wrong root");
  }
}
}

BOOST_AUTO_TEST_CASE(producer_covers_reorgs_and_resumes_on_restart) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-1");
  ArmProducer(sim.test);

  Chain trunk = sim.build_trunk(6, 0xA0);
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), 6);
  CheckProducerInvariants(sim.test);

  Chain branch = sim.build_branch(Chain(trunk.begin(), trunk.begin() + 3), 5, 0xB0);
  sim.submit_chain(branch);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 8);
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), 8);
  CheckProducerInvariants(sim.test);

  sim.test.restart();
  ArmProducer(sim.test);
  BOOST_CHECK_GT(sim.test.node->ProducerTrailingHeightForTest(), 0);
  CheckProducerInvariants(sim.test);

  sim.build_trunk_to(3, Owner(0xB0));
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), sim.test.height());
  CheckProducerInvariants(sim.test);
}

BOOST_AUTO_TEST_CASE(producer_chaos_random_interleavings, *boost::unit_test::label("slow")) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-2");
  ArmProducer(sim.test);
  std::mt19937 rng(0xC0FFEEu);
  Chain active = sim.build_trunk(2, 0x01);
  uint8_t owner = 0x10;
  BOOST_REQUIRE_EQUAL(sim.test.height(), static_cast<int>(active.size()));
  DriveProducer(sim.test);
  CheckProducerInvariants(sim.test);

  for (int step = 0; step < 24; ++step) {
    const int op = rng() % 3;
    if (op == 0) {
      const int k = 1 + static_cast<int>(rng() % 2);
      Chain minted = sim.build_trunk_to(k, Owner(owner++));
      active.insert(active.end(), minted.begin(), minted.end());
    } else if (op == 1 && active.size() >= 2) {
      const int D = 1 + static_cast<int>(rng() % active.size());
      const int F = static_cast<int>(active.size()) - D;
      Chain prefix(active.begin(), active.begin() + F);
      Chain branch = sim.build_branch(prefix, D + 1, owner++);
      sim.submit_chain(branch);
      active = prefix;
      active.insert(active.end(), branch.begin(), branch.end());
    } else {
      sim.test.restart();
      ArmProducer(sim.test);
    }
    BOOST_REQUIRE_MESSAGE(sim.test.height() == static_cast<int>(active.size()),
                          "step " << step << " op " << op << ": height " << sim.test.height() << " != model "
                                  << active.size());
    DriveProducer(sim.test);
    CheckProducerInvariants(sim.test);
  }
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), sim.test.height());
}

BOOST_AUTO_TEST_CASE(aggproof_producer_self_measurement) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-selfmeasure");
  ArmProducer(sim.test);
  Chain active = sim.build_trunk(5, 0x01);
  BOOST_REQUIRE_EQUAL(sim.test.height(), static_cast<int>(active.size()));

  const auto s0 = sim.test.node->GetAggproofStatus();
  BOOST_CHECK_EQUAL(s0.folds_this_session, 0);
  BOOST_CHECK_EQUAL(s0.last_prove_ms, -1);
  BOOST_CHECK_EQUAL(s0.avg_prove_ms, -1);

  const int64_t cov = DriveProducer(sim.test);
  BOOST_REQUIRE(cov > 0);

  const auto s = sim.test.node->GetAggproofStatus();
  BOOST_CHECK_MESSAGE(s.own_production_height == cov,
                      "own_production_height " << s.own_production_height << " tracks producer coverage " << cov);
  BOOST_CHECK_MESSAGE(s.folds_this_session == cov,
                      "folds_this_session " << s.folds_this_session << " counts every block folded (" << cov << ")");
  BOOST_CHECK_MESSAGE(s.last_prove_ms >= 0, "a per-fold wall time was recorded (>=0): " << s.last_prove_ms);
  BOOST_CHECK_MESSAGE(s.avg_prove_ms >= 0, "an average fold wall time was recorded (>=0): " << s.avg_prove_ms);
  if (s.coverage_height >= 0) {
    BOOST_CHECK_MESSAGE(s.own_production_height <= s.coverage_height,
                        "own production (" << s.own_production_height << ") never exceeds the held frontier ("
                                           << s.coverage_height << ")");
    BOOST_CHECK_MESSAGE(s.frontier_aggregate_bytes > 0,
                        "frontier aggregate size reported at coverage: " << s.frontier_aggregate_bytes);
  }
}

BOOST_AUTO_TEST_CASE(aggproof_producer_metrics_publish_during_the_pass) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-midpass");
  ScriptableFold* fold = ArmProducer(sim.test);
  sim.build_trunk(3, 0x02);

  int calls = 0;
  int64_t folds_at_second_fold = -1, last_at_second_fold = -2;
  std::function<void()> probe = [&]() {
    if (++calls == 1) {
      fold->on_fold = probe;
      return;
    }
    const auto mid = sim.test.node->GetAggproofStatus();
    folds_at_second_fold = mid.folds_this_session;
    last_at_second_fold = mid.last_prove_ms;
  };
  fold->on_fold = probe;

  const int64_t cov = DriveProducer(sim.test);
  BOOST_REQUIRE(cov >= 2);
  BOOST_REQUIRE_MESSAGE(calls >= 2, "the pass folded at least twice (calls " << calls << ")");
  BOOST_CHECK_MESSAGE(folds_at_second_fold == 1,
                      "block 1's fold is visible DURING the pass: folds_this_session " << folds_at_second_fold
                                                                                       << " == 1");
  BOOST_CHECK_MESSAGE(last_at_second_fold >= 0, "its prove cost is visible too, not -1: " << last_at_second_fold);
}

BOOST_AUTO_TEST_CASE(aggproof_own_production_excludes_adopted_aggregates) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-authorship");
  ArmProducer(sim.test);
  sim.build_trunk(3, 0x03);

  for (int64_t h = 1; h <= 3; ++h) {
    uint256 id;
    BOOST_REQUIRE(sim.test.node->ActiveBlockId(h, id));
    BOOST_REQUIRE(sim.test.node->CommitAggregate(id, std::vector<uint8_t>{0x31}));
  }

  DriveProducer(sim.test);

  const auto s = sim.test.node->GetAggproofStatus();
  BOOST_CHECK_MESSAGE(s.folds_this_session == 0, "this node folded nothing: " << s.folds_this_session);
  BOOST_CHECK_MESSAGE(s.own_production_height == -1,
                      "own production stays -1 on adopted coverage: " << s.own_production_height);
  BOOST_CHECK_MESSAGE(s.last_prove_ms == -1 && s.avg_prove_ms == -1,
                      "and so do the prove timings: last " << s.last_prove_ms << ", avg " << s.avg_prove_ms);
  BOOST_CHECK_MESSAGE(sim.test.node->ProducerCoverageForTest() == 3,
                      "availability coverage advanced to 3: " << sim.test.node->ProducerCoverageForTest());

  sim.build_trunk(1, 0x04);
  DriveProducer(sim.test);

  const auto s2 = sim.test.node->GetAggproofStatus();
  BOOST_CHECK_MESSAGE(s2.folds_this_session == 1, "exactly one height was folded here: " << s2.folds_this_session);
  BOOST_CHECK_MESSAGE(s2.own_production_height == 4,
                      "the high-water mark is the tip it folded: " << s2.own_production_height);
  BOOST_CHECK_MESSAGE(sim.test.node->ProducerCoverageForTest() == 4,
                      "coverage is the same number: " << sim.test.node->ProducerCoverageForTest());
  BOOST_CHECK_MESSAGE(s2.own_production_height - sim.test.node->ProducerCoverageForTest() == 0,
                      "so the distance is zero with three heights unproduced: "
                          << s2.own_production_height - sim.test.node->ProducerCoverageForTest());
}

BOOST_AUTO_TEST_CASE(producer_chaos_with_halt_injection, *boost::unit_test::label("slow")) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-3");
  ScriptableFold* fold = ArmProducer(sim.test);
  std::mt19937 rng(0xBADF00Du);
  Chain active = sim.build_trunk(3, 0x01);
  uint8_t owner = 0x10;
  BOOST_REQUIRE_EQUAL(sim.test.height(), static_cast<int>(active.size()));
  DriveProducer(sim.test);
  CheckProducerInvariants(sim.test);

  for (int step = 0; step < 24; ++step) {
    const int op = rng() % 4;
    if (op == 0) {
      const int k = 1 + static_cast<int>(rng() % 2);
      Chain minted = sim.build_trunk_to(k, Owner(owner++));
      active.insert(active.end(), minted.begin(), minted.end());
    } else if (op == 1 && active.size() >= 2) {
      const int D = 1 + static_cast<int>(rng() % active.size());
      const int F = static_cast<int>(active.size()) - D;
      Chain prefix(active.begin(), active.begin() + F);
      Chain branch = sim.build_branch(prefix, D + 1, owner++);
      sim.submit_chain(branch);
      active = prefix;
      active.insert(active.end(), branch.begin(), branch.end());
    } else if (op == 2) {
      sim.test.restart();
      fold = ArmProducer(sim.test);
    } else {
      Chain minted = sim.build_trunk_to(1, Owner(owner++));
      active.insert(active.end(), minted.begin(), minted.end());
      BOOST_REQUIRE_EQUAL(sim.test.height(), static_cast<int>(active.size()));
      const int64_t cov_before = sim.test.node->ProducerCoverageForTest();
      if (cov_before < sim.test.height()) {
        fold->next_rc = specie::consensus::fold::kFoldHaltSRootMismatch;
        sim.test.node->DriveProducerOnceForTest();
        BOOST_CHECK_MESSAGE(sim.test.node->ProducerCoverageForTest() == cov_before,
                            "halt WITHHELD coverage — cov must not advance (step " << step << ")");
        BOOST_CHECK_MESSAGE(sim.test.height() == static_cast<int>(active.size()),
                            "halt CONDEMNED nothing — the chain is intact (step " << step << ")");
      }
    }
    BOOST_REQUIRE_MESSAGE(sim.test.height() == static_cast<int>(active.size()),
                          "step " << step << " op " << op << ": height/model mismatch");
    DriveProducer(sim.test);
    CheckProducerInvariants(sim.test);
  }
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), sim.test.height());
}

BOOST_AUTO_TEST_CASE(producer_reorg_mid_assemble_gather_is_caught_by_the_anchor) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-i5");
  Chain trunk = sim.build_trunk(6, 0xA0);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 6);

  specie::ledger::CoinState trailing(sim.test.dir / "i5-trail");
  specie::node::NodeProducerEnv env(*sim.test.node, trailing);

  Chain heavier = sim.build_branch(Chain(trunk.begin(), trunk.begin() + 3), 5, 0xC0);
  bool fired = false;
  env.SetAssembleInterleaveHookForTest([&]() {
    if (fired)
      return;
    fired = true;
    sim.submit_chain(heavier);
  });

  std::vector<uint8_t> bw, wb, pa;
  BOOST_CHECK_MESSAGE(
      !env.Assemble(6, bw, wb, pa),
      "a reorg landing mid-gather is caught by the snapshot anchor — Assemble refuses (re-assemble), not a mix");
  BOOST_CHECK(fired);
  BOOST_CHECK_MESSAGE(sim.test.height() == 8,
                      "the heavier branch was adopted mid-gather; height " << sim.test.height());

  std::vector<uint8_t> bw2, wb2, pa2;
  BOOST_CHECK_MESSAGE(env.Assemble(6, bw2, wb2, pa2), "the next Assemble on the settled branch succeeds");
}

BOOST_AUTO_TEST_CASE(producer_reorg_aba_mid_assemble_gathers_one_coherent_branch) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-aba");
  const int N = static_cast<int>(sim.test.params->GetConsensus().nCoinbaseMaturity);
  uint8_t ring_depth = 0;
  for (int s = N; s > 1; s >>= 1)
    ++ring_depth;
  const int H = N + 3;

  const specie::tx::Word ownerA = Owner(0xA0);
  Chain trunkA = sim.build_trunk(H, 0xA0);
  BOOST_REQUIRE_EQUAL(sim.test.height(), H);
  uint256 anchorA{};
  BOOST_REQUIRE(sim.test.node->ActiveBlockId(H, anchorA));

  Chain prefixB(trunkA.begin(), trunkA.begin() + (H - N - 1));
  Chain B = sim.build_branch(prefixB, N + 2, 0xB0);
  const specie::tx::Word ownerB = Owner(0xB0);
  Chain Aprime = sim.build_branch(trunkA, 2, 0xA2);

  specie::ledger::CoinState trailing(sim.test.dir / "aba-trail");
  specie::node::NodeProducerEnv env(*sim.test.node, trailing);

  bool landed_B = false, restored_A = false;
  env.SetAssembleReadHookForTest([&](int after_read) {
    if (after_read == 2 && !landed_B) {
      landed_B = true;
      sim.submit_chain(B);
      BOOST_REQUIRE_EQUAL(sim.test.height(), H + 1);
    } else if (after_read == 3 && !restored_A) {
      restored_A = true;
      sim.submit_chain(Aprime);
      BOOST_REQUIRE_EQUAL(sim.test.height(), H + 2);
    }
  });

  std::vector<uint8_t> bw, wb, pa;
  const bool assembled = env.Assemble(H, bw, wb, pa);
  BOOST_REQUIRE_MESSAGE(landed_B && restored_A, "the A→B→A interleave fired at both inter-read points");

  BOOST_REQUIRE_MESSAGE(assembled, "the coherent hash-keyed gather produces A's bundle through the A→B→A interleave");

  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(bw.data(), CBlockHeader::HEADER_SIZE));
  BOOST_CHECK_MESSAGE(hdr.GetHash() == anchorA, "block_wire identifies A's captured block at H");

  specie::consensus::fold::WitnessBundle out;
  BOOST_REQUIRE(specie::consensus::fold::DecodeWitnessBundle(wb, ring_depth, out) ==
                specie::consensus::fold::BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(out.matured.size(), 1u);
  BOOST_TEST_MESSAGE("matured[0].owner first byte = 0x" << std::hex << (int)out.matured[0].owner[0] << " (A=0x"
                                                        << (int)ownerA[0] << ", B=0x" << (int)ownerB[0] << ")");
  BOOST_CHECK_MESSAGE(
      out.matured[0].owner == ownerA,
      "the matured preimages belong to block_wire's branch (A), not the B snapshot the interleave injected");
  BOOST_CHECK(out.matured[0].owner != ownerB);
}

BOOST_AUTO_TEST_CASE(producer_prev_agg_is_bound_to_the_assembled_blocks_parent) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-prevagg");
  const int N = static_cast<int>(sim.test.params->GetConsensus().nCoinbaseMaturity);
  const int H = N + 3;

  Chain trunkA = sim.build_trunk(H, 0xA0);
  BOOST_REQUIRE_EQUAL(sim.test.height(), H);
  uint256 anchorA{};
  BOOST_REQUIRE(sim.test.node->ActiveBlockId(H, anchorA));
  uint256 parentA{};
  BOOST_REQUIRE(sim.test.node->ActiveBlockId(H - 1, parentA));

  Chain prefixB(trunkA.begin(), trunkA.begin() + (H - N - 1));
  Chain B = sim.build_branch(prefixB, N + 2, 0xB0);
  const uint256 parentB = BlockHashOf(B[N - 1]);
  Chain Aprime = sim.build_branch(trunkA, 2, 0xA2);
  BOOST_REQUIRE(parentA != parentB);

  const std::vector<uint8_t> aggA{0xAA, 0x01, 0xA5};
  const std::vector<uint8_t> aggB{0xBB, 0x02, 0xB5};
  BOOST_REQUIRE(sim.test.node->AggStore());
  BOOST_REQUIRE(sim.test.node->AggStore()->Write(parentA, aggA));
  BOOST_REQUIRE(sim.test.node->AggStore()->Write(parentB, aggB));

  specie::ledger::CoinState trailing(sim.test.dir / "prevagg-trail");
  specie::node::NodeProducerEnv env(*sim.test.node, trailing);

  bool landed_B = false, restored_A = false;
  env.SetAssembleReadHookForTest([&](int after_read) {
    if (after_read == 1 && !landed_B) {
      landed_B = true;
      sim.submit_chain(B);
      BOOST_REQUIRE_EQUAL(sim.test.height(), H + 1);
    } else if (after_read == 3 && !restored_A) {
      restored_A = true;
      sim.submit_chain(Aprime);
      BOOST_REQUIRE_EQUAL(sim.test.height(), H + 2);
    }
  });

  std::vector<uint8_t> bw, wb, prev_agg;
  const bool assembled = env.Assemble(H, bw, wb, prev_agg);
  BOOST_REQUIRE_MESSAGE(landed_B && restored_A, "the A→B→A interleave fired around the prev_agg read");
  BOOST_REQUIRE_MESSAGE(assembled, "the coherent gather still assembles A's bundle through the interleave");

  BOOST_CHECK_MESSAGE(
      prev_agg == aggA,
      "prev_agg is the ASSEMBLED block's parent aggregate (A's), bound by the immutable parent hash — never B's");
  BOOST_CHECK(prev_agg != aggB);
}

BOOST_AUTO_TEST_CASE(producer_reorg_during_fold_commits_under_the_folded_block) {
  ReorgSim sim(sfs::temp_directory_path() / "specie-prodsim-i3");
  ScriptableFold* fold = ArmProducer(sim.test);

  Chain trunk = sim.build_trunk(6, 0xA0);
  BOOST_CHECK_EQUAL(DriveProducer(sim.test), 6);
  Chain x = sim.build_branch(trunk, 1, 0xB0);
  sim.submit_chain(x);
  BOOST_REQUIRE_EQUAL(sim.test.height(), 7);

  uint256 id_X{};
  BOOST_REQUIRE(sim.test.node->ActiveBlockId(7, id_X));

  Chain heavier = sim.build_branch(trunk, 2, 0xC0);

  bool fold_fired = false;
  fold->on_fold = [&]() {
    fold_fired = true;
    sim.submit_chain(heavier);
  };
  sim.test.node->DriveProducerOnceForTest();
  BOOST_REQUIRE_MESSAGE(fold_fired, "the reorg was injected during the fold of X");
  BOOST_REQUIRE_MESSAGE(sim.test.height() == 8, "the heavier branch replaced X during the fold");
  BOOST_CHECK_MESSAGE(sim.test.tip() == BlockHashOf(heavier.back()), "the tip is the heavier branch tip");

  BOOST_CHECK_MESSAGE(sim.test.node->AggStore()->Has(id_X),
                      "the folded block X's proof is keyed by X's own id, not the reorg's new tip@7 (commit keying)");

  DriveProducer(sim.test);
  BOOST_CHECK_EQUAL(sim.test.node->ProducerCoverageForTest(), sim.test.height());

  Chain full = trunk;
  full.insert(full.end(), heavier.begin(), heavier.end());
  Chain more = sim.build_branch(full, 1, 0xD0);
  sim.submit_chain(more);
  DriveProducer(sim.test);
  CheckProducerInvariants(sim.test);
}

BOOST_AUTO_TEST_SUITE_END()
