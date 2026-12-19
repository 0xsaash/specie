// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the NodeContext assembly and startup-recovery wiring.
// A fresh datadir initializes genesis (coin state at the genesis root equals the genesis stateRoot,
// and genesis is committed to the substrate); a restart on the same datadir rebuilds the chain from
// the substrate instead of re-initializing. Further cases cover base-fee derivation, invalidation and
// reorg recovery, template assembly, fault injection on durable writes and reads, finality floor and
// anchor-conflict persistence, and frontier catch-up.
// NodeContext holds its own per-instance coin state and an absolute temporary datadir, so cases
// can coexist.

#include <node/node_context.hpp>
#include <node/history_service.hpp>
#include <node/history_archive.hpp>
#include <ledger/word_codec.h>
#include <anchor/anchor.h>
#include <chain.h>
#include <arith_uint256.h>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/block_submit_outcome.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/body_store.hpp>
#include <storage/block_db.hpp>
#include <chainstate/state_commit_sink.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/block_shape.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/validation.hpp>
#include <ledger/payload_root.hpp>
#include <node/fee_assembly.hpp>
#include <consensus/fold/witness_emitter.hpp>
#include <ledger/ledger_abi.h>
#include <node/frontier_follower.hpp>
#include <tx/transaction.hpp>
#include <anchor/bitcoin_spv.h>
#include <anchor/spv_chain.h>
#include <mempool/mempool.hpp>
#include <leveldb/db.h>
#include <storage/block_db.hpp>
#include "util/mempool_fixture.hpp"
#include <consensus/mmr.hpp>
#include <consensus/state_tree.hpp>
#include <crypto/sha256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <thread>
#include <fstream>
#include <vector>

namespace {
specie_mmr::Hash MmrTargetBe(uint32_t nBits) {
  arith_uint256 t;
  t.SetCompact(nBits);
  const uint256 le = ArithToUint256(t);
  specie_mmr::Hash be{};
  for (int i = 0; i < 32; ++i)
    be[i] = le.begin()[31 - i];
  return be;
}

bool LoadMempoolSigFixture(specie::tx::Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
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

// Canonical Word whose first two limbs carry (i, tag).
specie::tx::Word ShapeWord(uint32_t tag, uint32_t i) {
  specie::tx::Word w{};
  for (int k = 0; k < 4; ++k) {
    w[k] = static_cast<uint8_t>(i >> (8 * k));
    w[4 + k] = static_cast<uint8_t>(tag >> (8 * k));
  }
  return w;
}

// Unsigned tx whose version and input/output counts are all the shape tally reads.
specie::tx::SpecieTransaction ShapeTx(uint8_t version, uint32_t n_in, uint32_t n_out, uint32_t tag) {
  specie::tx::SpecieTransaction t;
  t.version = version;
  t.fee_max = 1000;
  t.expiry_height = 1000000;
  if (version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
    t.chain_id = ShapeWord(0xC1, tag);
    t.a_lock = 300000;
    t.mint_selector = 7;
    t.dest = ShapeWord(0xC2, tag);
    t.nonce = ShapeWord(0xC3, tag);
  } else if (version == specie::tx::TX_VERSION_BRIDGE_REGISTER) {
    t.reg_params.burn_contract = ShapeWord(0xD1, tag);
    t.reg_params.anchor_genesis = ShapeWord(0xD2, tag);
    t.reg_params.recovery_rule = ShapeWord(0xD3, tag);
    t.reg_params.release_vk_commit = ShapeWord(0xD4, tag);
  }
  for (uint32_t i = 0; i < n_in; ++i)
    t.inputs.push_back({1000000ull, ShapeWord(0xA1, tag), ShapeWord(0xA2, tag * 64 + i), {}, 0});
  for (uint32_t j = 0; j < n_out; ++j)
    t.outputs.push_back({1ull, ShapeWord(0xB1, tag), ShapeWord(0xB2, tag * 64 + j), 0});
  return t;
}

// Appends zero-input v1 txs holding n_out outputs in total, at most 32 per tx.
void AddOutputFiller(specie::tx::BlockBody& bb, uint32_t n_out, uint32_t tag) {
  while (n_out > 0) {
    const uint32_t k = std::min<uint32_t>(32, n_out);
    bb.txs.push_back(ShapeTx(1, 0, k, tag++));
    n_out -= k;
  }
}

// Appends n releases that pass the release gate, covered by one witness.
void AddShapeReleases(specie::tx::BlockBody& bb, uint32_t n) {
  for (uint32_t i = 0; i < n; ++i)
    bb.releases.push_back({ShapeWord(0xE1, 1), 100000ull, ShapeWord(0xE2, i), ShapeWord(0xE3, i), 0});
  specie::tx::ReleaseWitness w;
  w.b_cnt = n;
  w.proof = std::vector<uint8_t>(64, 0x11);
  w.vk = std::vector<uint8_t>(64, 0x22);
  for (size_t k = 0; k < specie::tx::pw::COUNT; ++k)
    w.params[k] = ShapeWord(0xE4, static_cast<uint32_t>(k));
  bb.witnesses.push_back(w);
}

std::vector<uint8_t> HeaderPlusBody(const CBlockHeader& h, const specie::tx::BlockBody& bb) {
  const auto hb = h.Serialize();
  std::vector<uint8_t> out(hb.begin(), hb.end());
  const auto body = specie::tx::SerializeBlockBody(bb);
  out.insert(out.end(), body.begin(), body.end());
  return out;
}

void SplitBlock(const std::vector<uint8_t>& block, CBlockHeader& h, specie::tx::BlockBody& bb) {
  BOOST_REQUIRE(block.size() > CBlockHeader::HEADER_SIZE);
  BOOST_REQUIRE(h.Deserialize(block.data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(block.data() + CBlockHeader::HEADER_SIZE, block.size() - CBlockHeader::HEADER_SIZE),
      bb));
}

void SetPayloadRoot(CBlockHeader& h, const specie::tx::BlockBody& bb) {
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
}
}

namespace sfs = std::filesystem;
using MO = specie::node::NodeContext::MintOutcome;

BOOST_AUTO_TEST_SUITE(node_context)

BOOST_AUTO_TEST_CASE(assemble_init_genesis_then_restart_rebuild) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-m1-nodectx";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const auto genesis_hash = params->GenesisBlock().GetHash();

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    BOOST_CHECK_MESSAGE(node.Height() == 0, "chain height == 0 (genesis only)");
    const auto* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE_MESSAGE(tip && tip->GetBlockHash() == genesis_hash, "tip == genesis");
    BOOST_CHECK_MESSAGE(std::memcmp(tip->stateRoot.data(), node.EnginePersistedRoot().data(), 32) == 0,
                        "coin state persisted root == genesis stateRoot (== R_GENESIS)");
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    BOOST_CHECK_MESSAGE(node.Height() == 0, "recovered chain height == 0");
    const auto* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE_MESSAGE(tip && tip->GetBlockHash() == genesis_hash, "recovered tip == genesis");
    BOOST_CHECK_MESSAGE(std::memcmp(tip->stateRoot.data(), node.EnginePersistedRoot().data(), 32) == 0,
                        "coin state persisted root == recovered tip stateRoot");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(startup_refuses_a_corrupt_coinstate_high_water) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-nodectx-corrupt-H";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "fresh Startup");
  }

  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    BOOST_REQUIRE(leveldb::DB::Open(o, (dir / "coinstate").string(), &db).ok());
    leveldb::WriteOptions wo;
    wo.sync = true;
    BOOST_REQUIRE(db->Put(wo, "H", std::string(4, '\0')).ok());
    delete db;
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_CHECK_MESSAGE(!node.Startup(), "Startup must refuse (not throw) a corrupt coin-state high-water");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(restart_recovery_seeds_best_header) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-restart-bestheader";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 3; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    BOOST_REQUIRE_MESSAGE(node.BestHeaderHeight() == 3, "fresh path seeds best-header to tip (sanity)");
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    BOOST_CHECK_MESSAGE(node.BestHeaderHeight() == 3,
                        "recovery MUST seed m_best_header to the recovered tip; got "
                            << node.BestHeaderHeight()
                            << " (-1 == the recovery-seeding bug — GetBestHeader() is null after recovery)");
    const ::CBlockIndex* rtip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE(rtip && rtip->nHeight == 3);
    BOOST_CHECK_MESSAGE(
        (rtip->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_SCRIPTS,
        "a fully-validated block must come back at BLOCK_VALID_SCRIPTS after restart (recovery re-raise)");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(connected_block_reaches_scripts_validity) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-validity-ladder";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  std::string h;
  BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine a block");
  BOOST_REQUIRE_EQUAL(node.Height(), 1);

  const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
  BOOST_REQUIRE_MESSAGE(tip && tip->nHeight == 1, "tip at height 1");
  BOOST_CHECK_MESSAGE((tip->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_SCRIPTS,
                      "a fully-connected block must reach BLOCK_VALID_SCRIPTS so net serves it off the active chain; "
                      "capping at BLOCK_VALID_TREE was the bug");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(shutdown_interrupts_the_mining_grind) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mine-shutdown";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  std::string h;
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, h) == MO::Connected, "mines with no shutdown pending");
  BOOST_REQUIRE_EQUAL(node.Height(), 1);

  node.SetShutdownCheck([] { return true; });
  const MO out = node.GenerateBlock(owner, {}, h);
  BOOST_CHECK_MESSAGE(out == MO::StaleTip,
                      "a pending shutdown must interrupt the grind (got " << static_cast<int>(out) << ")");
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(live_base_fee_floor_on_low_usage) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-basefee-floor";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  {
    const ::CBlockIndex* g = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE(g && g->nHeight == 0);
    BOOST_CHECK_EQUAL(g->baseFee, 2u);
  }

  std::string h;
  for (int i = 1; i <= 4; ++i)
    BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
  BOOST_REQUIRE_EQUAL(node.Height(), 4);

  const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
  for (const ::CBlockIndex* p = tip; p; p = p->pprev) {
    BOOST_CHECK_MESSAGE(p->baseFee == 2u,
                        "block " << p->nHeight << " baseFee should be the F_FEE floor (2); got " << p->baseFee);
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(mint_stamped_base_fee_equals_the_validation_required_fee_off_the_floor) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-basefee-mint-eq-validation";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const_cast<specie::chainstate::ConsensusParams&>(params->GetConsensus()).nBaseFeeTargetPayload = 32;
  const uint64_t target = static_cast<uint64_t>(params->GetConsensus().nBaseFeeTargetPayload);

  specie::tx::Word owner{};
  owner[0] = 7;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  std::string hh;
  for (int i = 1; i <= 12; ++i)
    BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, hh) == MO::Connected, "mine block " << i);
  BOOST_REQUIRE_EQUAL(node.Height(), 12);

  bool saw_off_floor = false;
  {
    LOCK(::cs_main);
    for (const ::CBlockIndex* p = node.Chainstate().GetTip(); p && p->nHeight > 0; p = p->pprev) {
      bool io = false;
      const uint64_t required = node.RequiredBaseFeeForTest(p->pprev, target, &io);
      BOOST_REQUIRE_MESSAGE(!io, "no io fault deriving the required fee at height " << p->nHeight);
      BOOST_CHECK_MESSAGE(p->baseFee == required,
                          "height " << p->nHeight << ": mint-stamped baseFee " << p->baseFee
                                    << " must equal the validation-required " << required);
      if (p->baseFee > 2u)
        saw_off_floor = true;
    }
  }
  BOOST_CHECK_MESSAGE(saw_off_floor, "the lowered target drove baseFee above the F_FEE floor (non-vacuous)");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(base_fee_parent_read_fault_fails_closed_not_genesis) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-basefee-readfault";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  BOOST_REQUIRE_MESSAGE(node.MineTo(12), "mine a real chain the child's baseFee + ring derive against");
  BOOST_REQUIRE_EQUAL(node.Height(), 12);

  {
    auto ok = node.GetBlockTemplate(owner);
    BOOST_REQUIRE_MESSAGE(ok.has_value(), "template builds on a healthy parent body");
  }

  node.Bodies().TestSetFailReads(true);

  {
    auto bad = node.GetBlockTemplate(owner);
    BOOST_CHECK_MESSAGE(
        !bad.has_value(),
        "getblocktemplate must fail closed on a parent-body read fault, not serve a template whose baseFee "
        "silently fell back to BASE_FEE_GENESIS (RequiredBaseFee must pass io_err and abort)");
    if (bad.has_value())
      BOOST_CHECK_MESSAGE(
          bad->base_fee != static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS),
          "the served template carried the genesis-fallback baseFee — the read-fault degraded silently");
  }

  {
    const bool mined = node.MineTo(13);
    BOOST_CHECK_MESSAGE(!mined,
                        "mining on an unreadable parent body must fail closed (GenerateBlock -> MintOutcome::Failed)");
    BOOST_CHECK_MESSAGE(node.Height() == 12,
                        "the tip must not advance onto a block whose baseFee was substituted from a silent read fault; "
                        "height is now "
                            << node.Height());
  }

  node.Bodies().TestSetFailReads(false);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(required_base_fee_io_errs_on_a_bodyless_nongenesis_parent_not_a_silent_zero) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-basefee-r2";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  const uint64_t TB = static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES);

  uint256 ph{};
  ::CBlockIndex p;
  p.phashBlock = &ph;
  p.nHeight = 5;
  p.nStatus = 0;
  p.baseFee = 2;
  bool io_err = false;
  node.RequiredBaseFeeForTest(&p, TB, &io_err);
  BOOST_CHECK_MESSAGE(
      io_err,
      "a non-genesis bodyless parent must io_err (-> SYSTEM_ERROR), not silently return (0,0) and condemn a "
      "successor");

  uint256 gh{};
  ::CBlockIndex g;
  g.phashBlock = &gh;
  g.nHeight = 0;
  g.nStatus = 0;
  g.baseFee = 2;
  bool g_io = false;
  node.RequiredBaseFeeForTest(&g, TB, &g_io);
  BOOST_CHECK_MESSAGE(!g_io, "genesis (height 0) is legitimately bodyless — (0,0) is its TRUE input, must NOT io_err");

  sfs::remove_all(dir);
}

// The parent's payload vbytes and load come from its stored body. Each term (coinbase outputs, every
// tx's version and input/output counts, releases) is pinned through the fee: at target == payload
// the fee is unchanged only if the payload is exact, and far above it the load branch moves the fee
// by 512 per unit of load at baseFee 2^20.
BOOST_AUTO_TEST_CASE(required_base_fee_counts_every_shape_term_of_the_parent_body) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-basefee-shape-terms";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  auto body_with = [](uint32_t n_cb) {
    specie::tx::BlockBody bb;
    for (uint32_t j = 0; j < n_cb; ++j)
      bb.coinbase.push_back({1000ull, ShapeWord(0x01, j)});
    bb.txs.push_back(ShapeTx(1, 1, 32, 1));
    bb.txs.push_back(ShapeTx(specie::consensus::TX_VERSION_BRIDGE_LOCK, 1, 1, 2));
    bb.txs.push_back(ShapeTx(specie::tx::TX_VERSION_BRIDGE_REGISTER, 1, 1, 3));
    AddShapeReleases(bb, 8);
    return bb;
  };
  const uint64_t B = uint64_t{1} << 20;
  auto fee_for = [&](const specie::tx::BlockBody& bb, uint64_t target) {
    const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
    specie::tx::BlockBody back;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(body, back));
    BOOST_REQUIRE_EQUAL(back.txs.size(), 3u);
    BOOST_REQUIRE_EQUAL(back.releases.size(), 8u);
    const FlatFilePos pos = node.Bodies().WriteBody(body);
    BOOST_REQUIRE(!pos.IsNull());
    uint256 ph{};
    ph.begin()[0] = 0x5A;
    ::CBlockIndex p;
    bool io = true;
    uint64_t fee = 0;
    {
      LOCK(::cs_main);
      const auto pr = specie::ledger::ComputePayloadRoot(bb);
      std::memcpy(p.payloadRoot.begin(), pr.data(), 32);
      p.phashBlock = &ph;
      p.nHeight = 9;
      p.baseFee = B;
      p.nStatus = BLOCK_HAVE_DATA;
      p.nFile = pos.nFile;
      p.nDataPos = pos.nPos;
      fee = node.RequiredBaseFeeForTest(&p, target, &io);
    }
    BOOST_REQUIRE(!io);
    return fee;
  };
  const uint64_t far = uint64_t{1} << 40;
  const uint64_t tb = static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES);

  // vsize: v1 1-in 32-out 10647, lock 1-in 1-out 7579, register 1-in 1-out 7623 (sum 25849).
  // Two coinbase outputs: payload 13 + 2*56 + 25849 + 8*152 = 27190; segments 2+3+34+1+1+8 = 49, load 7.
  const auto two_cb = body_with(2);
  BOOST_CHECK_EQUAL(fee_for(two_cb, 27190), B);
  BOOST_CHECK_EQUAL(fee_for(two_cb, 27189), B + 4);
  BOOST_CHECK_EQUAL(fee_for(two_cb, 27191), B - 4);
  BOOST_CHECK_EQUAL(fee_for(two_cb, far), B - 512 * (256 - 7));
  BOOST_CHECK_EQUAL(fee_for(two_cb, tb), B - 512 * (256 - 7));

  // One coinbase output: payload 27134; segments 48, load 6. Any term counted once too often gives 49.
  const auto one_cb = body_with(1);
  BOOST_CHECK_EQUAL(fee_for(one_cb, 27134), B);
  BOOST_CHECK_EQUAL(fee_for(one_cb, far), B - 512 * (256 - 6));
  BOOST_CHECK_EQUAL(fee_for(one_cb, tb), B - 512 * (256 - 6));

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(blockchaininfo_disk_breakdown_classified_by_subtree) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-diskbreakdown";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  const sfs::path dd = node.Datadir();

  auto drop = [&](const sfs::path& rel, size_t n) -> uint64_t {
    const sfs::path p = dd / rel;
    sfs::create_directories(p.parent_path());
    std::ofstream(p, std::ios::binary).write(std::string(n, 'x').data(), static_cast<std::streamsize>(n));
    return n;
  };

  auto info = [&] { return node.GetBlockchainInfo(true); };

  const auto b0 = info();
  const uint64_t nb = drop(sfs::path("blocks") / "probe.zzz", 4096);
  const auto b1 = info();
  BOOST_CHECK_EQUAL(b1.size_on_disk, b0.size_on_disk + nb);
  BOOST_CHECK_EQUAL(b1.disk_blockdb, b0.disk_blockdb);
  BOOST_CHECK_EQUAL(b1.disk_state, b0.disk_state);
  BOOST_CHECK_EQUAL(b1.disk_total, b0.disk_total + nb);

  const uint64_t ndb = drop(sfs::path("blockdb") / "probe.zzz", 8192);
  const auto b2 = info();
  BOOST_CHECK_EQUAL(b2.disk_blockdb, b1.disk_blockdb + ndb);
  BOOST_CHECK_EQUAL(b2.size_on_disk, b1.size_on_disk);
  BOOST_CHECK_EQUAL(b2.disk_state, b1.disk_state);
  BOOST_CHECK_EQUAL(b2.disk_total, b1.disk_total + ndb);

  const uint64_t ns = drop(sfs::path("coinstate") / "probe.zzz", 16384);
  const auto b3 = info();
  BOOST_CHECK_EQUAL(b3.disk_state, b2.disk_state + ns);
  BOOST_CHECK_EQUAL(b3.size_on_disk, b2.size_on_disk);
  BOOST_CHECK_EQUAL(b3.disk_blockdb, b2.disk_blockdb);
  BOOST_CHECK_EQUAL(b3.disk_total, b2.disk_total + ns);

  const uint64_t nr = drop(sfs::path("probe-root.zzz"), 32768);
  const auto b4 = info();
  BOOST_CHECK_EQUAL(b4.size_on_disk, b3.size_on_disk);
  BOOST_CHECK_EQUAL(b4.disk_blockdb, b3.disk_blockdb);
  BOOST_CHECK_EQUAL(b4.disk_state, b3.disk_state);
  BOOST_CHECK_EQUAL(b4.disk_total, b3.disk_total + nr);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(an_invalidated_heavier_subtree_stays_invalid_and_is_not_re_adopted_after_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h3h6-invalidate-restart";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 a1_hash, a2_hash, a3_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 3; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    {
      const ::CBlockIndex* a3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
      BOOST_REQUIRE(a3 && a3->pprev && a3->pprev->pprev);
      a3_hash = a3->GetBlockHash();
      a2_hash = a3->pprev->GetBlockHash();
      a1_hash = a3->pprev->pprev->GetBlockHash();
    }
    BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(a2_hash), "invalidate A2");
    BOOST_REQUIRE_EQUAL(node.Height(), 1);
    const ::CBlockIndex* t = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE_MESSAGE(t && t->GetBlockHash() == a1_hash, "tip rolled back to A1 after invalidate");
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover) — must NOT SIGABRT");
    BOOST_CHECK_MESSAGE(
        node.Height() == 1,
        "the invalidated heavier subtree must NOT be re-adopted by startup re-activation; height=" << node.Height());
    const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE_MESSAGE(tip && tip->GetBlockHash() == a1_hash, "recovered tip is the honest A1");
    const ::CBlockIndex* ra2 = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(a2_hash));
    const ::CBlockIndex* ra3 = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(a3_hash));
    BOOST_REQUIRE_MESSAGE(ra2 && ra3, "full-tree recovery materialized the off-main A2/positional gate subtree");
    BOOST_CHECK_MESSAGE(ra2->nStatus & BLOCK_FAILED_VALID, "reloads FAILED");
    BOOST_CHECK_MESSAGE(ra3->nStatus & BLOCK_FAILED_VALID,
                        "#6: positional gate (RAM-only descendant) is re-failed by propagation across the restart");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_crash_after_the_durable_invalidate_mark_still_rolls_back_and_stays_failed) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h2-invalidate-crashwindow";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 a1_hash, a2_hash, a3_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 3; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    {
      const ::CBlockIndex* a3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
      BOOST_REQUIRE(a3 && a3->pprev && a3->pprev->pprev);
      a3_hash = a3->GetBlockHash();
      a2_hash = a3->pprev->GetBlockHash();
      a1_hash = a3->pprev->pprev->GetBlockHash();
    }
    BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Chainstate().TestPersistFailedNoDisconnect(a2_hash)),
                          "persist A2 FAILED without disconnecting (the durable-first crash window)");
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir — must NOT SIGABRT on a FAILED tip");
    BOOST_CHECK_MESSAGE(
        node.Height() == 1,
        "recovery rolled the FAILED subtree back to the honest A1 (completing the interrupted invalidate); height="
            << node.Height());
    const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE_MESSAGE(tip && tip->GetBlockHash() == a1_hash, "recovered tip is the honest A1");
    const ::CBlockIndex* ra2 = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(a2_hash));
    const ::CBlockIndex* ra3 = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(a3_hash));
    BOOST_REQUIRE_MESSAGE(ra2 && ra3, "A2/positional gate materialized on restart");
    BOOST_CHECK_MESSAGE(ra2->nStatus & BLOCK_FAILED_VALID, "the invalidate SURVIVED the crash: A2 stays FAILED");
    BOOST_CHECK_MESSAGE(ra3->nStatus & BLOCK_FAILED_VALID, "stays FAILED");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(crash_mid_invalidate_restart_resurrects_the_rolled_back_tx) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h2-invalidate-resurrect";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));
  uint256 failed_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
    for (int hh = 2; hh <= 1 + 8; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    {
      LOCK(::cs_main);
      BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
    }
    std::string h;
    BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, h) == MO::Connected, "mine B carrying t1");
    BOOST_REQUIRE_EQUAL(node.Height(), 10);
    failed_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
    BOOST_REQUIRE_MESSAGE(!WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                          "t1 left the pool once mined into B");
    BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Chainstate().TestPersistFailedNoDisconnect(failed_hash)),
                          "persist B FAILED without disconnecting (the durable-first crash window)");
    BOOST_REQUIRE_EQUAL(node.Height(), 10);
  }
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir — must roll the FAILED tip back");
    BOOST_CHECK_MESSAGE(node.Height() == 9, "recovery rolled the FAILED tip back to height 9; got " << node.Height());
    BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                        "t1 did NOT re-resurrect on restart — the startup UpdateForReorg re-add did not fire");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_reorg_after_snapshot_exhaustion_rebuilds_the_bridge_once_not_per_block) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h4-bridge-rebuild-once";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 a2_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 3; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    const ::CBlockIndex* a3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE(a3 && a3->pprev);
    a2_hash = a3->pprev->GetBlockHash();
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    const uint64_t before = node.BridgeRebuildCountForTest();
    BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(a2_hash), "invalidate A2 → disconnects positional gate, A2 (2 blocks)");
    BOOST_REQUIRE_EQUAL(node.Height(), 1);
    const uint64_t did = node.BridgeRebuildCountForTest() - before;
    BOOST_CHECK_MESSAGE(
        did == 1,
        "a 2-block reorg after snapshot exhaustion must rebuild the bridge exactly ONCE (the rebuild primes "
        "the whole replay path so the 2nd disconnect hits a snapshot); got "
            << did << " rebuilds (pre-fix = one per disconnected block = O(depth) genesis replays under cs_main)");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(bridge_rebuild_cost_vs_height) {
  if (!std::getenv("SPECIE_BRIDGE_REBUILD_BENCH")) {
    BOOST_TEST_MESSAGE("bridge_rebuild_cost_vs_height: skip (set SPECIE_BRIDGE_REBUILD_BENCH=1 to run the bench)");
    return;
  }
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-rebuild-bench";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  std::string hh;
  int cur = 0;
  for (int mark : {256, 1024, 4096}) {
    for (; cur < mark; ++cur)
      BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, hh) == MO::Connected, "mine to " << mark);
    const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE(tip && tip->nHeight == mark);
    const auto t0 = std::chrono::steady_clock::now();
    const bool ok = WITH_LOCK(::cs_main, return node.RebuildBridgeTo(tip));
    const double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    BOOST_REQUIRE(ok);
    BOOST_TEST_MESSAGE("  height=" << mark << "  cold RebuildBridgeTo=" << ms << " ms  (" << (ms * 1000.0 / mark)
                                   << " us/block, body-read dominated)");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_full_node_reorg_past_bridge_retention_rebuilds_and_keeps_coin_spendable) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-deep-reorg-retention";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));
  specie::tx::Word coin1{};
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN1_AMOUNT, owner, specie::testfix::Coin1Salt(), coin1));

  auto roots_track_tip = [](specie::node::NodeContext& n) -> bool {
    auto tip_sr = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->stateRoot);
    auto tip_br = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->bridgeRoot);
    return std::memcmp(n.EnginePersistedRoot().data(), tip_sr.data(), 48) == 0 &&
           std::memcmp(n.BridgeRoot().data(), tip_br.data(), 48) == 0;
  };

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  uint256 fork_hash;
  for (int hh = 2; hh <= 70; ++hh) {
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    if (hh == 5)
      fork_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  }
  BOOST_REQUIRE_EQUAL(node.Height(), 70);
  BOOST_REQUIRE_MESSAGE(node.CoinIsLive(coin1.data()) == 1, "coin1 is live + matured at h70");

  const uint64_t rebuilds_before = node.BridgeRebuildCountForTest();
  BOOST_REQUIRE(node.InvalidateBlock(fork_hash));
  BOOST_REQUIRE_EQUAL(node.Height(), 4);
  BOOST_CHECK_MESSAGE(
      !node.HadFatalError(),
      "a disconnect deeper than the 64-snapshot retention must REBUILD the bridge from the chain, not halt");
  BOOST_CHECK_MESSAGE(
      node.BridgeRebuildCountForTest() > rebuilds_before,
      "the beyond-retention disconnect actually took the rebuild path (a snapshot miss), not a snapshot hit");
  BOOST_CHECK_MESSAGE(roots_track_tip(node), "after the deep disconnect, coin-state + bridge roots track h4");
  BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 0, "coin1 reads immature at h4 (matures at h9), not live yet");

  specie::tx::Word owner2{};
  owner2[0] = 2;
  for (int hh = 5; hh <= 12; ++hh)
    BOOST_REQUIRE_MESSAGE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner2}}),
                          "re-mine block h" << hh);
  BOOST_REQUIRE_EQUAL(node.Height(), 12);
  BOOST_REQUIRE_MESSAGE(node.CoinIsLive(coin1.data()) == 1, "coin1 still live + matured on the re-mined chain");
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }
  std::string h;
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {t1id}, h) == MO::Connected, "the matured coin1 spends + connects");
  BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 0,
                      "coin1 is now spent — the coin state was intact through the deep reorg");
  BOOST_CHECK_MESSAGE(roots_track_tip(node), "after the spend, roots track the new tip");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_deep_reorg_rebuild_primes_a_bounded_suffix_not_the_full_height) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h4mem-bounded-prime";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 b7_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 8; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 8);
    const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_REQUIRE(tip && tip->pprev);
    b7_hash = tip->pprev->GetBlockHash();
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    WITH_LOCK(::cs_main, node.Chainstate().SetFinalityFloor(5));
    BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(b7_hash), "invalidate weld 7 → disconnects weld 8, weld 7 → tip 6");
    BOOST_REQUIRE_EQUAL(node.Height(), 6);

    const uint64_t primed = node.BridgePrimedCountForTest();
    BOOST_CHECK_MESSAGE(
        primed <= 2,
        "the rebuild must prime ONLY the reorg-reachable suffix above the finality floor (heights 6..7 = 2), "
        "not the full genesis->target path (7). got "
            << primed
            << " — an O(height) full-Encode memory spike "
               "under cs_main, forceable by any post-restart reorg on a mature bridge-active chain.");
    BOOST_CHECK_MESSAGE(
        primed >= 1,
        "sanity: the rebuild DID prime the reachable suffix, so the one-rebuild-per-reorg win still holds "
        "(the 2nd disconnect hits a primed snapshot rather than re-rebuilding).");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_post_restart_rebuild_without_anchor_floor_caps_primed_snapshots_at_snapshot_depth) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-prime-cap-no-floor";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 b10_hash;
  uint256 b79_hash;

  constexpr int kHeight = 80;
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= kHeight; ++i) {
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
      if (i == 10)
        b10_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
      if (i == kHeight - 1)
        b79_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
    }
    BOOST_REQUIRE_EQUAL(node.Height(), kHeight);
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    auto roots_track_tip = [](specie::node::NodeContext& n) -> bool {
      auto tip_sr = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->stateRoot);
      auto tip_br = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->bridgeRoot);
      return std::memcmp(n.EnginePersistedRoot().data(), tip_sr.data(), 48) == 0 &&
             std::memcmp(n.BridgeRoot().data(), tip_br.data(), 48) == 0;
    };
    // With anchoring off (floor 0), rebuild must still cap primed snapshots at kSnapshotDepth.
    BOOST_REQUIRE_EQUAL(WITH_LOCK(::cs_main, return node.Chainstate().FinalityFloor()), 0);
    const uint64_t rebuilds_before = node.BridgeRebuildCountForTest();

    BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(b79_hash), "invalidate block 79 -> tip 78");
    BOOST_REQUIRE_EQUAL(node.Height(), kHeight - 2);
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "coin-state and bridge roots track tip 78 after disconnect");
    BOOST_CHECK_EQUAL(node.BridgePrimedCountForTest(), specie::chainstate::BridgeState::kSnapshotDepth);
    BOOST_CHECK_EQUAL(node.BridgeRebuildCountForTest(), rebuilds_before + 1);

    // Reorg deeper than kSnapshotDepth (78 -> 9) must rebuild again and keep both roots valid.
    BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(b10_hash), "invalidate block 10 -> tip 9");
    BOOST_REQUIRE_EQUAL(node.Height(), 9);
    BOOST_CHECK_MESSAGE(!node.HadFatalError(), "deep post-restart reorg must not trigger a fatal error");
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "coin-state and bridge roots track tip 9 after deep reorg");
    BOOST_CHECK_MESSAGE(node.BridgeRebuildCountForTest() > rebuilds_before + 1,
                        "reorg deeper than kSnapshotDepth must trigger another rebuild (got "
                            << node.BridgeRebuildCountForTest() - rebuilds_before << ")");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_valid_heavier_off_main_suffix_is_re_adopted_from_disk_after_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-h1-e2e-readopt";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  uint256 a3_hash;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
    std::string h;
    for (int i = 1; i <= 3; ++i)
      BOOST_REQUIRE_MESSAGE((node.GenerateBlock(owner, {}, h) == MO::Connected), "mine block " << i);
    BOOST_REQUIRE_EQUAL(node.Height(), 3);
    a3_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

    BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Chainstate().TestDisconnectToHeightNoReactivate(1)),
                          "disconnect to height 1 without re-activating");
    BOOST_REQUIRE_EQUAL(node.Height(), 1);
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    BOOST_CHECK_MESSAGE(node.Height() == 3,
                        "the heavier valid off-main suffix must be re-adopted from disk on restart (no peers); height="
                            << node.Height());
    const ::CBlockIndex* tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip());
    BOOST_CHECK_MESSAGE(tip && tip->GetBlockHash() == a3_hash, "re-adopted tip is the original positional gate");
  }

  sfs::remove_all(dir);
}

namespace {
size_t EffCount(const std::vector<uint8_t>& e) {
  return e.size() < 4 ? SIZE_MAX : (size_t)e[0] | ((size_t)e[1] << 8) | ((size_t)e[2] << 16) | ((size_t)e[3] << 24);
}
specie::tx::Word EffCommitment(const std::vector<uint8_t>& e, size_t i) {
  specie::tx::Word w{};
  std::memcpy(w.data(), e.data() + 4 + i * (1 + 48) + 1, 48);
  return w;
}
specie::tx::Word Cbc(uint64_t h, uint32_t j, uint64_t amount, const specie::tx::Word& owner) {
  specie::tx::Word c{};
  BOOST_REQUIRE(specie::tx::Commitment(amount, owner, specie::tx::CoinbaseSalt(h, j), c));
  return c;
}
specie::tx::Word OwnerSeed(uint8_t s) {
  specie::tx::Word w{};
  w[0] = s;
  return w;
}
}

BOOST_AUTO_TEST_CASE(o15_matured_derivation_honors_the_maturity_boundary_and_commitment_formula) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-o15-boundary";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int N = params->GetConsensus().nCoinbaseMaturity;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  for (int h = 1; h <= N + 3; ++h)
    BOOST_REQUIRE_MESSAGE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), OwnerSeed((uint8_t)h)}}),
                          "connect coinbase block " << h);
  BOOST_REQUIRE_EQUAL(node.Height(), N + 3);

  for (int h = 1; h <= N; ++h) {
    std::vector<uint8_t> eff;
    BOOST_REQUIRE(node.GetConfirmedEffects(h, eff));
    BOOST_CHECK_MESSAGE(EffCount(eff) == 0, "height " << h << " (<= maturity N=" << N << ") matures nothing");
  }
  for (int k = 1; k <= 3; ++k) {
    const int h = N + k;
    std::vector<uint8_t> eff;
    BOOST_REQUIRE(node.GetConfirmedEffects(h, eff));
    BOOST_REQUIRE_MESSAGE(EffCount(eff) == 1,
                          "height " << h << " matures exactly block " << k << "'s one coinbase output");
    BOOST_CHECK_MESSAGE(EffCommitment(eff, 0) ==
                            Cbc((uint64_t)k, 0, specie::tx::Emission((uint64_t)k), OwnerSeed((uint8_t)k)),
                        "height " << h << " matured commitment == Commitment(Emission(" << k << "), owner_" << k
                                  << ", CoinbaseSalt(" << k << ",0))");
    BOOST_CHECK(EffCommitment(eff, 0) !=
                Cbc((uint64_t)(k + 1), 0, specie::tx::Emission((uint64_t)(k + 1)), OwnerSeed((uint8_t)(k + 1))));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(o15_matured_derivation_preserves_two_output_order_and_per_output_salt_index) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-o15-order";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int N = params->GetConsensus().nCoinbaseMaturity;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  const specie::tx::Word owner0 = OwnerSeed(0x20), owner1 = OwnerSeed(0x21);
  const uint64_t e2 = specie::tx::Emission(2);
  const uint64_t a0 = e2 / 2 + 1, a1 = e2 - a0;
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), OwnerSeed(1)}}));
  BOOST_REQUIRE_MESSAGE(node.ConnectCoinbaseBlock({{a0, owner0}, {a1, owner1}}),
                        "a two-output coinbase at height 2 (MAXCB=2) connects");
  for (int h = 3; h <= 2 + N; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), OwnerSeed((uint8_t)h)}}));

  std::vector<uint8_t> eff;
  BOOST_REQUIRE(node.GetConfirmedEffects(2 + N, eff));
  BOOST_REQUIRE_MESSAGE(EffCount(eff) == 2, "a two-output source coinbase matures BOTH outputs");

  const specie::tx::Word exp0 = Cbc(2, 0, a0, owner0);
  const specie::tx::Word exp1 = Cbc(2, 1, a1, owner1);
  BOOST_REQUIRE(exp0 != exp1);
  BOOST_CHECK_MESSAGE(EffCommitment(eff, 0) == exp0, "matured[0] is output 0, with CoinbaseSalt(2,0)");
  BOOST_CHECK_MESSAGE(EffCommitment(eff, 1) == exp1, "matured[1] is output 1, with CoinbaseSalt(2,1)");
  BOOST_CHECK_MESSAGE(EffCommitment(eff, 0) != exp1 && EffCommitment(eff, 1) != exp0, "matured order is not reversed");
  BOOST_CHECK_MESSAGE(EffCommitment(eff, 1) != Cbc(2, 0, a1, owner1),
                      "output 1 is salted with its OWN index (1), not a reused index-0 salt");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(o15_matured_witness_preimages_reconstruct_to_the_node_derived_matured_commitments) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-o15-witness";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int N = params->GetConsensus().nCoinbaseMaturity;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  const specie::tx::Word owner0 = OwnerSeed(0x30), owner1 = OwnerSeed(0x31);
  const uint64_t e2 = specie::tx::Emission(2);
  const uint64_t a0 = e2 / 2 + 1, a1 = e2 - a0;
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), OwnerSeed(1)}}));
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{a0, owner0}, {a1, owner1}}));
  for (int h = 3; h <= 2 + N; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), OwnerSeed((uint8_t)h)}}));

  for (int64_t H = 1; H <= N; ++H) {
    specie::consensus::fold::RingSlot rs;
    std::vector<specie::consensus::fold::CoinbasePreimage> matured;
    BOOST_REQUIRE(node.GetConfirmedRingWitness(H, rs, matured));
    BOOST_CHECK_MESSAGE(matured.empty(), "pre-maturity height " << H << " supplies no matured preimages");
    std::vector<uint8_t> eff;
    BOOST_REQUIRE(node.GetConfirmedEffects(H, eff));
    BOOST_CHECK_MESSAGE(EffCount(eff) == 0, "pre-maturity height " << H << " derives no matured inserts");
  }

  specie::consensus::fold::RingSlot rs;
  std::vector<specie::consensus::fold::CoinbasePreimage> matured;
  BOOST_REQUIRE(node.GetConfirmedRingWitness(2 + N, rs, matured));
  std::vector<uint8_t> eff;
  BOOST_REQUIRE(node.GetConfirmedEffects(2 + N, eff));
  BOOST_REQUIRE_MESSAGE(matured.size() == 2u, "the witness matures BOTH source outputs");
  BOOST_REQUIRE_MESSAGE(EffCount(eff) == 2u, "derivation matures BOTH source outputs");

  BOOST_CHECK(matured[0].amount == a0 && matured[0].owner == owner0);
  BOOST_CHECK(matured[1].amount == a1 && matured[1].owner == owner1);
  BOOST_CHECK_MESSAGE(matured[0].salt == specie::tx::CoinbaseSalt(2, 0),
                      "preimage 0 salt = CoinbaseSalt(source=2, index=0)");
  BOOST_CHECK_MESSAGE(matured[1].salt == specie::tx::CoinbaseSalt(2, 1),
                      "preimage 1 salt = CoinbaseSalt(source=2, index=1)");

  specie::tx::Word recon0{}, recon1{};
  BOOST_REQUIRE(specie::tx::Commitment(matured[0].amount, matured[0].owner, matured[0].salt, recon0));
  BOOST_REQUIRE(specie::tx::Commitment(matured[1].amount, matured[1].owner, matured[1].salt, recon1));
  BOOST_CHECK_MESSAGE(recon0 == EffCommitment(eff, 0), "witness preimage 0 reconstructs to node-derived matured[0]");
  BOOST_CHECK_MESSAGE(recon1 == EffCommitment(eff, 1), "witness preimage 1 reconstructs to node-derived matured[1]");

  BOOST_CHECK_MESSAGE(recon0 != EffCommitment(eff, 1) && recon1 != EffCommitment(eff, 0),
                      "the matured witness list is not reversed");
  BOOST_CHECK(recon0 == Cbc(2, 0, a0, owner0) && recon1 == Cbc(2, 1, a1, owner1));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(aggproof_halted_truth_table) {
  using specie::node::AggproofHalted;
  const int64_t best = 1000, cap = 6;

  BOOST_CHECK(!AggproofHalted(false, false, best, cap));
  BOOST_CHECK(!AggproofHalted(false, true, best, cap));

  BOOST_CHECK(!AggproofHalted(true, true, best, cap));

  BOOST_CHECK(AggproofHalted(true, false, best, cap));

  BOOST_CHECK(!AggproofHalted(true, false, cap - 1, cap));
  BOOST_CHECK(!AggproofHalted(true, false, cap, cap));
}

BOOST_AUTO_TEST_CASE(aggproof_blocked_seconds_resets_per_episode_and_is_clock_safe) {
  using specie::node::AggproofBlockedSeconds;
  uint64_t ep = 0;
  uint64_t prev_ep = 0;
  int64_t since = 0;

  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(false, ep, 1000, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 0);

  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1000, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 1000);
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1020, prev_ep, since), 20);

  ++ep;
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1030, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 1030);
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1045, prev_ep, since), 15);

  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1060, prev_ep, since), 30);
  BOOST_CHECK_EQUAL(since, 1030);

  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(false, ep, 1070, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 0);
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1100, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 1100);
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1130, prev_ep, since), 30);

  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1095, prev_ep, since), 0);
  BOOST_CHECK_EQUAL(since, 1095);
  BOOST_CHECK_EQUAL(AggproofBlockedSeconds(true, ep, 1110, prev_ep, since), 15);
}

BOOST_AUTO_TEST_CASE(auto_template_policy_filters_bridge_before_byte_budget_so_payments_backfill) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-tpl-policy-order";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  auto Lock = [](uint8_t tag, size_t pad) {
    specie::tx::SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = specie::testfix::Wd(0xE0 + tag);
    t.a_lock = 300000;
    t.mint_selector = 7;
    t.dest = specie::testfix::Wd(0x70 + tag);
    t.nonce = specie::testfix::Wd(0x90 + tag);
    t.inputs.push_back({90000000ull,
                        specie::testfix::Wd(0xC0 + tag),
                        specie::testfix::Wd(0x50 + tag),
                        std::vector<uint8_t>(pad, 0xAB)});
    return t;
  };
  auto Pay = [](uint8_t tag) {
    specie::tx::SpecieTransaction t;
    t.version = 1;
    t.fee_max = 1000000;
    t.expiry_height = 4000000000ull;
    t.inputs.push_back({50000000ull, specie::testfix::Wd(0xA0 + tag), specie::testfix::Wd(0xB0 + tag), {}});
    t.outputs.push_back({49999000ull, specie::testfix::Wd(0xD0 + tag), specie::testfix::Wd(0xE8 + tag)});
    return t;
  };

  specie::tx::BlockBody bb;
  for (uint8_t i = 0; i < 5; ++i)
    bb.txs.push_back(Lock(i, 40000));
  bb.txs.push_back(Pay(0));
  bb.txs.push_back(Pay(1));

  size_t lock_bytes = 0;
  for (uint8_t i = 0; i < 5; ++i)
    lock_bytes += specie::tx::Serialize(bb.txs[i]).size();

  specie::tx::Word pay0{}, pay1{};
  BOOST_REQUIRE(specie::tx::Txid(Pay(0), 3u, 0, pay0) && specie::tx::Txid(Pay(1), 3u, 0, pay1));

  {
    LOCK(::cs_main);
    node.ApplyAutoTemplatePolicy(bb, specie::consensus::BASE_FEE_GENESIS, 1, lock_bytes);
  }

  size_t n_bridge = 0, n_pay = 0;
  for (const auto& t : bb.txs) {
    if (specie::consensus::BridgeOpsInTx(t) != 0)
      ++n_bridge;
    specie::tx::Word id{};
    specie::tx::Txid(t, 3u, 0, id);
    if (id == pay0 || id == pay1)
      ++n_pay;
  }
  BOOST_CHECK_MESSAGE(n_bridge == 0, "every unappliable bridge lock must be dropped; found " << n_bridge);
  BOOST_CHECK_MESSAGE(n_pay == 2,
                      "both honest payments must backfill past the dropped bridges (bridge filters ran before the byte "
                      "budget); found "
                          << n_pay << " — a truncate-first order would show 0");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(auto_template_truncates_to_the_class_the_named_path_refuses) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-tpl-capacity-polarity";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  auto FatPay = [](uint8_t tag, uint32_t n_out) {
    specie::tx::SpecieTransaction t;
    t.version = 1;
    t.fee_max = 1000000;
    t.expiry_height = 4000000000ull;
    t.inputs.push_back({50000000ull, specie::testfix::Wd(0xA0 + tag), specie::testfix::Wd(0xB0 + tag), {}});
    for (uint32_t k = 0; k < n_out; ++k)
      t.outputs.push_back({1000ull, specie::testfix::Wd(0xD0 + tag), specie::testfix::Wd(0xE8 + tag)});
    return t;
  };

  const uint64_t H = 1;
  auto class_of = [&](const specie::tx::BlockBody& b) {
    const uint64_t cb = specie::node::CoinbaseOutputCount(specie::tx::Emission(H) + specie::node::SumSecFee(b.txs, H));
    return specie::consensus::BlockCapacityClass(specie::consensus::TallyTxShape(b.txs), cb, 0, b.releases.size());
  };

  specie::tx::BlockBody bb;
  for (uint8_t i = 0; i < 4; ++i)
    bb.txs.push_back(FatPay(i, 2048));

  BOOST_REQUIRE_MESSAGE(class_of(bb) == 0,
                        "the untrimmed 4-tx set must be over the top capacity class (the body the named path refuses)");

  {
    LOCK(::cs_main);
    node.ApplyAutoTemplatePolicy(bb, specie::consensus::BASE_FEE_GENESIS, H, size_t{8} << 20);
  }
  BOOST_CHECK_MESSAGE(!bb.txs.empty() && bb.txs.size() < 4,
                      "auto truncates the over-class overflow to a non-empty prefix; kept " << bb.txs.size());
  BOOST_CHECK_MESSAGE(
      class_of(bb) != 0,
      "whatever auto emits must be WITHIN the top class its own connect gate enforces (never over-class)");

  // At the limit: 1 coinbase output, MAXCB matured and 1 release leave 4091 of the 4095 capacity
  // segments for txs: 127 txs of 1+31 and one of 1+26. The trailing 1-segment tx is one too many.
  specie::tx::BlockBody edge;
  for (uint32_t i = 0; i < 127; ++i)
    edge.txs.push_back(ShapeTx(1, 1, 31, 200 + i));
  edge.txs.push_back(ShapeTx(1, 1, 26, 400));
  edge.txs.push_back(ShapeTx(1, 1, 0, 401));
  AddShapeReleases(edge, 1);
  BOOST_REQUIRE_EQUAL(specie::node::CoinbaseOutputCount(specie::node::CoinbaseReward(edge.txs, edge.releases, H)), 1u);
  {
    LOCK(::cs_main);
    node.ApplyAutoTemplatePolicy(edge, specie::consensus::BASE_FEE_GENESIS, H, size_t{8} << 20);
  }
  BOOST_CHECK_EQUAL(edge.txs.size(), 128u);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(prune_unappliable_bridge_txs_drops_past_the_trial_budget_and_keeps_the_good_tx) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-prune-unappliable-budget";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  auto Lock = [](uint8_t tag) {
    specie::tx::SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = specie::testfix::Wd(tag + 1);
    t.a_lock = 300000;
    t.mint_selector = 7;
    t.dest = specie::testfix::Wd(tag + 40);
    t.nonce = specie::testfix::Wd(tag + 80);
    t.inputs.push_back({90000000ull, specie::testfix::Wd(tag + 120), specie::testfix::Wd(tag + 160), {}});
    return t;
  };
  specie::tx::SpecieTransaction pay;
  pay.version = 1;
  pay.fee_max = 1000000;
  pay.expiry_height = 4000000000ull;
  pay.inputs.push_back({50000000ull, specie::testfix::Wd(0xA0), specie::testfix::Wd(0xB0), {}});
  pay.outputs.push_back({49999000ull, specie::testfix::Wd(0xD0), specie::testfix::Wd(0xE8)});
  specie::tx::Word pay_id{};
  BOOST_REQUIRE(specie::tx::Txid(pay, 3u, 0, pay_id));

  specie::tx::BlockBody bb;
  for (uint8_t i = 0; i < 33; ++i)
    bb.txs.push_back(Lock(i));
  bb.txs.push_back(pay);

  bool pruned;
  {
    LOCK(::cs_main);
    pruned = node.PruneUnappliableBridgeTxs(bb, specie::consensus::BASE_FEE_GENESIS, 1);
  }

  BOOST_REQUIRE_MESSAGE(pruned, "the 33 unappliable locks must be pruned (something was dropped)");
  size_t n_bridge = 0;
  bool pay_survives = false;
  for (const auto& t : bb.txs) {
    if (specie::consensus::BridgeOpsInTx(t) != 0)
      ++n_bridge;
    specie::tx::Word id{};
    specie::tx::Txid(t, 3u, 0, id);
    if (id == pay_id)
      pay_survives = true;
  }
  BOOST_CHECK_MESSAGE(n_bridge == 0,
                      "every unappliable lock is omitted (32 examined + 1 unexamined past the budget); found "
                          << n_bridge);
  BOOST_CHECK_MESSAGE(pay_survives && bb.txs.size() == 1,
                      "the good payment survives the junk-lock flood — OMIT, not abort; kept " << bb.txs.size());

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(auto_template_after_invalidate_does_not_reproduce_the_failed_block) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-reorg-failed-guard";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  for (int hh = 2; hh <= 9; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }

  std::string hb;
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, hb) == MO::Connected, "B (t1) mints");
  BOOST_REQUIRE_EQUAL(node.Height(), 10);
  const uint256 b_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Size()) == 0u, "B mined t1");

  BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(b_hash), "invalidate B");
  BOOST_REQUIRE_EQUAL(node.Height(), 9);
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Size()) == 1u, "t1 resurrected to the pool");

  std::string hbp;
  const MO r = node.GenerateBlock(owner, {}, hbp);
  BOOST_REQUIRE_MESSAGE(r == MO::Connected, "the re-mint must CONNECT, not wedge on the cached-invalid B");
  BOOST_REQUIRE_EQUAL(node.Height(), 10);
  const uint256 bp_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_CHECK_MESSAGE(bp_hash != b_hash,
                      "the guard must NOT reproduce the invalidated block B — the tip is a distinct block");
  BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Size()) == 1u,
                      "the empty template left t1 pooled to re-mine at the next height");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(getblocktemplate_selects_from_a_non_empty_pool) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-gbt-nonempty-pool";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN2_AMOUNT, owner}}) && node.Height() == 2);
  for (int hh = 3; hh <= 10; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));

  {
    LOCK(::cs_main);
    BOOST_REQUIRE_MESSAGE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED, "t1 pooled");
    BOOST_REQUIRE_MESSAGE(node.Mempool().Accept(m.tA) == specie::mempool::AcceptResult::ACCEPTED, "tA pooled");
  }

  const auto tmpl = node.GetBlockTemplate(owner);
  BOOST_REQUIRE_MESSAGE(tmpl.has_value(), "a template is built on a live tip");
  BOOST_CHECK_MESSAGE(tmpl->tx_hex.size() == 2,
                      "both pooled payments must be selected into the served template; got " << tmpl->tx_hex.size());
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(mint_and_submitted_template_commit_identical_state_on_one_mempool) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];

  auto seed = [&](specie::node::NodeContext& node) {
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN2_AMOUNT, owner}}) && node.Height() == 2);
    for (int hh = 3; hh <= 10; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(node.Mempool().Accept(m.tA) == specie::mempool::AcceptResult::ACCEPTED);
  };

  const sfs::path dir_mint = sfs::temp_directory_path() / "specie-parity-mint";
  sfs::remove_all(dir_mint);
  specie::node::NodeContext mint(*params, dir_mint);
  seed(mint);
  std::string h_mint;
  BOOST_REQUIRE_MESSAGE(mint.GenerateBlock(owner, {}, h_mint) == MO::Connected, "the direct mint connects");
  BOOST_REQUIRE_EQUAL(mint.Height(), 11);
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return mint.Mempool().Size()) == 0u,
                        "both pooled txs were mined (the mint selected them, not an empty block)");
  const specie::ledger::Word mint_state = mint.EnginePersistedRoot();
  const specie::tx::Word mint_bridge = mint.BridgeRoot();

  const sfs::path dir_submit = sfs::temp_directory_path() / "specie-parity-submit";
  sfs::remove_all(dir_submit);
  specie::node::NodeContext submit(*params, dir_submit);
  seed(submit);
  auto served = submit.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(served.has_value(), "a template is served on the live tip");
  {
    LOCK(::cs_main);
    submit.Chainstate().TestSetSkipPoWChecks(true);
  }
  BOOST_REQUIRE_MESSAGE(submit.SubmitBlock(*served) == Outcome::CONNECTED,
                        "the served template must be a connectable block (submit path accepts the mint's output)");
  BOOST_REQUIRE_EQUAL(submit.Height(), 11);
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return submit.Mempool().Size()) == 0u,
                        "the served+submitted template carried both pooled txs");
  const specie::ledger::Word submit_state = submit.EnginePersistedRoot();
  const specie::tx::Word submit_bridge = submit.BridgeRoot();

  BOOST_CHECK_MESSAGE(
      mint_state == submit_state,
      "mint and submitted-template must commit the SAME coin state (incl. RecomputeFloatingChange rewrite)");
  BOOST_CHECK_MESSAGE(mint_bridge == submit_bridge, "mint and submitted-template must commit the SAME bridge root");

  sfs::remove_all(dir_mint);
  sfs::remove_all(dir_submit);
}

BOOST_AUTO_TEST_CASE(an_unmined_pooled_tx_does_not_survive_a_clean_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-pool-unmined-restart";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
    for (int hh = 2; hh <= 9; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    {
      LOCK(::cs_main);
      BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
    }
    BOOST_REQUIRE_EQUAL(WITH_LOCK(::cs_main, return node.Mempool().Size()), 1u);
  }
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Size()) == 0u,
                        "an unmined pooled tx must not survive a clean restart — the mempool is memory-only");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_loaded_reorg_moves_the_coin_state_and_roots_track_the_tip_across_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-loaded-reorg";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  m.tA.inputs[0].sig = sigs[3];
  specie::tx::Word t1id{}, tAid{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id) && specie::tx::Txid(m.tA, 3u, 0, tAid));

  specie::tx::Word coin1{}, coin2{};
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN1_AMOUNT, owner, specie::testfix::Coin1Salt(), coin1));
  BOOST_REQUIRE(specie::tx::Commitment(specie::testfix::COIN2_AMOUNT, owner, specie::testfix::Coin2Salt(), coin2));

  auto roots_track_tip = [](specie::node::NodeContext& n) -> bool {
    auto tip_sr = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->stateRoot);
    auto tip_br = WITH_LOCK(::cs_main, return n.Chainstate().GetTip()->bridgeRoot);
    const auto eng = n.EnginePersistedRoot();
    const auto br = n.BridgeRoot();
    return std::memcmp(eng.data(), tip_sr.data(), 48) == 0 && std::memcmp(br.data(), tip_br.data(), 48) == 0;
  };

  uint256 a11;
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN2_AMOUNT, owner}}) && node.Height() == 2);
    for (int hh = 3; hh <= 10; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    BOOST_REQUIRE_MESSAGE(node.CoinIsLive(coin1.data()) == 1 && node.CoinIsLive(coin2.data()) == 1, "both coins live");

    {
      LOCK(::cs_main);
      BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
      BOOST_REQUIRE(node.Mempool().Accept(m.tA) == specie::mempool::AcceptResult::ACCEPTED);
    }

    std::string h;
    BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {t1id}, h) == MO::Connected, "connects");
    BOOST_REQUIRE_EQUAL(node.Height(), 11);
    a11 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 0, "A: coin1 spent by t1");
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin2.data()) == 1, "A: coin2 still live");
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "A: coin-state + bridge roots track A11's committed header");

    BOOST_REQUIRE(node.InvalidateBlock(a11));
    BOOST_REQUIRE_EQUAL(node.Height(), 10);
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 1,
                        "disconnect restored the coin state — coin1 live again (t1 undone)");
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "after disconnect, roots track h10");

    BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {tAid}, h) == MO::Connected, "connects");
    BOOST_REQUIRE_EQUAL(node.Height(), 11);
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 1, "B: coin1 live — t1 is not on this branch");
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin2.data()) == 0, "B: coin2 spent by tA — the NEW branch's Apply ran");
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "B: coin-state + bridge roots track committed header");
  }
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE_EQUAL(node.Height(), 11);
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin1.data()) == 1, "restart: coin1 live (B's state, not A's)");
    BOOST_CHECK_MESSAGE(node.CoinIsLive(coin2.data()) == 0, "restart: coin2 spent (B's state)");
    BOOST_CHECK_MESSAGE(roots_track_tip(node), "restart: coin-state + bridge roots track the recovered tip (IN_SYNC)");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(startup_refuses_a_reloaded_chain_whose_h0_root_mismatches_the_shipped_r0) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-ws-startup";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 1;
  const uint64_t H0 = 3;

  std::array<uint8_t, 48> r0{};
  {
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    for (int h = 1; h <= 5; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
    auto opt = node.RootAtHeight(H0);
    BOOST_REQUIRE_MESSAGE(opt.has_value(), "root_at(H0) is available on the live chain");
    r0 = *opt;
  }

  auto with_ws = [&](specie::chainstate::ChainParams& p, const std::array<uint8_t, 48>& root) {
    auto& c = const_cast<specie::chainstate::ConsensusParams&>(p.GetConsensus());
    c.nAnchorFloorHeight = H0;
    c.anchorFloorRoot = root;
  };

  {
    const sfs::path d = sfs::temp_directory_path() / "specie-ws-startup-wrong";
    sfs::remove_all(d);
    sfs::copy(dir, d, sfs::copy_options::recursive);
    std::array<uint8_t, 48> wrong = r0;
    wrong[0] ^= 0xFF;
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    with_ws(*params, wrong);
    specie::node::NodeContext node(*params, d);
    BOOST_CHECK_MESSAGE(!node.Startup(),
                        "Startup must REFUSE: the reloaded chain's H0 block does not commit the shipped R0");
    sfs::remove_all(d);
  }

  {
    const sfs::path d = sfs::temp_directory_path() / "specie-ws-startup-ok";
    sfs::remove_all(d);
    sfs::copy(dir, d, sfs::copy_options::recursive);
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    with_ws(*params, r0);
    specie::node::NodeContext node(*params, d);
    BOOST_CHECK_MESSAGE(node.Startup(), "Startup must SERVE the chain whose H0 block commits the shipped R0");
    sfs::remove_all(d);
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(startup_refuses_an_unversioned_blockdb) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-blockdbfv-node";
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  {
    std::array<uint8_t, 32> h{};
    h[0] = 0xAB;
    specie::storage::BlockDB raw(dir / "blockdb", false, false);
    raw.WriteIndexSync(h, std::vector<uint8_t>{1, 2, 3, 4});
  }
  {
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext node(*params, dir);
    BOOST_CHECK_MESSAGE(
        !node.Startup(),
        "Startup must REFUSE (clean false) on a populated, unversioned blockdb — pre-launch reset-not-migrate");
  }
  {
    const sfs::path ok = sfs::temp_directory_path() / "specie-blockdbfv-node-ok";
    sfs::remove_all(ok);
    auto p2 = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext n2(*p2, ok);
    BOOST_CHECK_MESSAGE(n2.Startup(), "a fully-fresh datadir starts (control: the refusal above is the gate)");
    sfs::remove_all(ok);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(connecttip_gate_rejects_wrong_root_h0_and_accepts_the_honest_one) {
  using O = specie::chainstate::BlockSubmitOutcome;
  const uint64_t H0 = 3;
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::tx::Word owner2{};
  owner2[0] = 2;

  auto mine_capture = [](specie::node::NodeContext& n,
                         const specie::tx::Word& o) -> std::optional<std::vector<uint8_t>> {
    auto t = n.AssembleTemplateBlockBytes(o);
    if (!t)
      return std::nullopt;
    if (n.SubmitBlock(*t) != O::CONNECTED)
      return std::nullopt;
    return t;
  };

  std::vector<std::vector<uint8_t>> honest;
  std::vector<uint8_t> wrong_h0;
  std::array<uint8_t, 48> r0{};
  {
    const sfs::path dref = sfs::temp_directory_path() / "specie-wsgate-ref";
    sfs::remove_all(dref);
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext ref(*params, dref);
    BOOST_REQUIRE(ref.Startup());
    {
      LOCK(::cs_main);
      ref.Chainstate().TestSetSkipPoWChecks(true);
    }
    for (uint64_t h = 1; h < H0; ++h) {
      auto b = mine_capture(ref, owner);
      BOOST_REQUIRE_MESSAGE(b.has_value(), "reference below-H0 block mines");
      honest.push_back(*b);
    }
    {
      auto w = ref.AssembleTemplateBlockBytes(owner2);
      BOOST_REQUIRE(w.has_value());
      wrong_h0 = *w;
    }
    auto hb = mine_capture(ref, owner);
    BOOST_REQUIRE_MESSAGE(hb.has_value(), "reference H0 block mines");
    honest.push_back(*hb);
    BOOST_REQUIRE_EQUAL(ref.Height(), (int64_t)H0);
    auto opt = ref.RootAtHeight(H0);
    BOOST_REQUIRE(opt.has_value());
    r0 = *opt;
    sfs::remove_all(dref);
  }

  const sfs::path dtest = sfs::temp_directory_path() / "specie-wsgate-test";
  sfs::remove_all(dtest);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  {
    auto& c = const_cast<specie::chainstate::ConsensusParams&>(params->GetConsensus());
    c.nAnchorFloorHeight = H0;
    c.anchorFloorRoot = r0;
  }
  specie::node::NodeContext node(*params, dtest);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "fresh node below H0 starts (self-check deferred, gate armed)");
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  for (uint64_t h = 1; h < H0; ++h)
    BOOST_REQUIRE_MESSAGE(node.SubmitBlock(honest[h - 1]) == O::CONNECTED, "below-H0 block connects");
  BOOST_REQUIRE_EQUAL(node.Height(), (int64_t)(H0 - 1));

  BOOST_CHECK_MESSAGE(
      node.SubmitBlock(wrong_h0) == O::INVALID,
      "a WRONG-root H0 candidate must be refused INVALID by the armed weak-subjectivity ConnectTip gate");
  BOOST_CHECK_EQUAL(node.Height(), (int64_t)(H0 - 1));
  {
    CBlockHeader wh;
    BOOST_REQUIRE(wh.Deserialize(wrong_h0.data(), CBlockHeader::HEADER_SIZE));
    const uint256 whid = wh.GetHash();
    const ::CBlockIndex* pi = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(whid));
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the wrong-root H0 candidate was header-indexed");
    BOOST_CHECK_MESSAGE(
        (pi->nStatus & BLOCK_FAILED_VALID) != 0,
        "the refused wrong-root H0 block must be marked BLOCK_FAILED_VALID (condemned), not merely unconnected");
  }

  BOOST_CHECK_MESSAGE(
      node.SubmitBlock(honest[H0 - 1]) == O::CONNECTED,
      "the honest H0 block (root_at(H0) == R0) must CONNECT — the gate must hash the CANDIDATE's ancestry, "
      "not the active tip's (the active-tip-vs-candidate regression)");
  BOOST_CHECK_EQUAL(node.Height(), (int64_t)H0);

  sfs::remove_all(dtest);
}

BOOST_AUTO_TEST_CASE(startup_refuses_to_serve_an_unrecoverable_coin_state) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-startup-lastresort";
  const sfs::path snap = sfs::temp_directory_path() / "specie-startup-lastresort-snap";
  sfs::remove_all(dir);
  sfs::remove_all(snap);
  specie::tx::Word owner{};
  owner[0] = 1;
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    for (int h = 1; h <= 2; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
  }
  sfs::copy(dir / "coinstate", snap, sfs::copy_options::recursive);

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    for (int h = 3; h <= 10; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
    BOOST_REQUIRE_EQUAL(node.Height(), 10);
  }

  sfs::remove_all(dir / "coinstate");
  sfs::copy(snap, dir / "coinstate", sfs::copy_options::recursive);

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_CHECK_MESSAGE(
        !node.Startup(),
        "Startup must refuse to serve: the reverted coin state is unrecoverable against the committed tip");
  }

  sfs::remove_all(dir);
  sfs::remove_all(snap);
}

BOOST_AUTO_TEST_CASE(a_reorg_relays_the_disconnected_txs_through_the_txrelay_hook) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-reorg-relay";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  for (int hh = 2; hh <= 9; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }

  std::string hb;
  BOOST_REQUIRE(node.GenerateBlock(owner, {}, hb) == MO::Connected);
  const uint256 b_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE_EQUAL(WITH_LOCK(::cs_main, return node.Mempool().Size()), 0u);

  std::vector<specie::tx::Word> relayed;
  node.SetTxRelay([&](const specie::tx::Word& id) { relayed.push_back(id); });
  BOOST_REQUIRE(node.InvalidateBlock(b_hash));

  BOOST_CHECK_MESSAGE(std::find(relayed.begin(), relayed.end(), t1id) != relayed.end(),
                      "the reorg must re-announce the disconnected tx t1 through RelayTx; relayed " << relayed.size()
                                                                                                    << " txids");
  node.SetTxRelay(nullptr);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(startup_catches_up_the_frontier_when_servemembership_is_first_enabled) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-frontier-first-enable";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 1;
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int64_t LAG = static_cast<int64_t>(specie::consensus::AGG_LAG);
  const int TIP = 30;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    for (int h = 1; h <= TIP; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
    BOOST_REQUIRE_EQUAL(node.Height(), TIP);
    BOOST_REQUIRE_MESSAGE(node.Frontier() == nullptr, "no follower while -servemembership is off");
  }

  {
    specie::node::NodeContext node(*params, dir);
    node.SetServeMembership(true);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE_EQUAL(node.Height(), TIP);
    BOOST_REQUIRE_MESSAGE(node.Frontier() != nullptr, "the follower exists once -servemembership is on");
    BOOST_CHECK_MESSAGE(node.Frontier()->Height() == TIP - LAG,
                        "first-enable Startup must catch the follower up to tip - AGG_LAG ("
                            << (TIP - LAG) << ") before the next block; got " << node.Frontier()->Height());
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(startup_catches_up_a_frontier_that_lags_the_durable_chain) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-frontier-crash-lag";
  const sfs::path snap = sfs::temp_directory_path() / "specie-frontier-crash-lag-snap";
  sfs::remove_all(dir);
  sfs::remove_all(snap);
  specie::tx::Word owner{};
  owner[0] = 1;
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int64_t LAG = static_cast<int64_t>(specie::consensus::AGG_LAG);

  {
    specie::node::NodeContext node(*params, dir);
    node.SetServeMembership(true);
    BOOST_REQUIRE(node.Startup());
    for (int h = 1; h <= 20; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
    BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), 20 - LAG);
  }
  sfs::copy(dir / "frontierstate", snap, sfs::copy_options::recursive);

  {
    specie::node::NodeContext node(*params, dir);
    node.SetServeMembership(true);
    BOOST_REQUIRE(node.Startup());
    for (int h = 21; h <= 30; ++h)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));
    BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), 30 - LAG);
  }

  sfs::remove_all(dir / "frontierstate");
  sfs::copy(snap, dir / "frontierstate", sfs::copy_options::recursive);

  {
    specie::node::NodeContext node(*params, dir);
    node.SetServeMembership(true);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE_EQUAL(node.Height(), 30);
    BOOST_CHECK_MESSAGE(node.Frontier()->Height() == 30 - LAG,
                        "Startup must catch a lagging follower up to tip - AGG_LAG ("
                            << (30 - LAG) << ") with no new block; got " << node.Frontier()->Height());
  }

  sfs::remove_all(dir);
  sfs::remove_all(snap);
}

BOOST_AUTO_TEST_CASE(value_bearing_startup_refuses_without_a_release_verifier) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-r1-verify-posture";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateTestNet();
  specie::node::NodeContext node(*params, dir);
  BOOST_CHECK_MESSAGE(
      !node.Startup(),
      "a value-bearing node with require_release_verify=true and no release verifier MUST refuse to start, "
      "never enter the boot-loop trap (nor degrade to accepting unverified releases)");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(mine_refresh_retemplates_on_tx_admitted_mid_grind) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mine-refresh";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  for (int hh = 2; hh <= 1 + 8; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 9);
  BOOST_REQUIRE_MESSAGE(!WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)), "pool empty before the grind");

  int probe_calls = 0;
  node.SetMineRefreshProbeForTest([&]() -> bool {
    if (probe_calls++ == 0) {
      LOCK(::cs_main);
      BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
      return true;
    }
    return false;
  });

  std::string h;
  BOOST_CHECK_MESSAGE(
      node.GenerateBlock(owner, {}, h) == MO::StaleTip,
      "a tx admitted mid-grind must force a re-template (StaleTip), not commit the stale empty snapshot");
  BOOST_CHECK_MESSAGE(probe_calls >= 1, "the grind reached the refresh checkpoint");
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                        "t1 is now pooled (admitted mid-grind) and still UNMINED after the re-template signal");
  BOOST_CHECK_EQUAL(node.Height(), 9);

  node.SetMineRefreshProbeForTest(nullptr);
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, h) == MO::Connected, "the re-templated block carries t1");
  BOOST_CHECK_EQUAL(node.Height(), 10);
  BOOST_CHECK_MESSAGE(!WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                      "t1 was mined into the re-templated block (left the pool)");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reconsiderblock_under_write_fault_reports_failure) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-s3-1b-reconsider-writefault";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 1;
  for (int hh = 1; hh <= 3; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 3);
  const uint256 a3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

  BOOST_REQUIRE_MESSAGE(node.InvalidateBlock(a3), "invalidate positional gate -> tip rolls back to A2");
  BOOST_REQUIRE_EQUAL(node.Height(), 2);

  node.Db().TestSetFailWrites(true);
  const bool r = node.ReconsiderBlock(a3);
  node.Db().TestSetFailWrites(false);
  BOOST_CHECK_MESSAGE(
      !r,
      "reconsiderblock must report FAILURE when re-adoption hits a durable-write fault — the old wrapper "
      "ignored ActivateBestChain's result and returned a false success");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(invalidateblock_under_failed_mark_write_halts_before_disconnect) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-con4-invalidate-markfault";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 1;
  for (int hh = 1; hh <= 3; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 3);
  const uint256 a3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

  node.Db().TestSetFailWrites(true);
  const bool r = node.InvalidateBlock(a3);
  node.Db().TestSetFailWrites(false);

  BOOST_CHECK_MESSAGE(!r, "invalidateblock must report FAILURE when the durable FAILED mark cannot be persisted");
  BOOST_CHECK_MESSAGE(
      node.Height() == 3,
      "MUTATION CONTROL: a failed FAILED-mark write must halt BEFORE the disconnect loop — the tip must NOT "
      "have rolled back (a reporting-only fix would leave the tip at 2 with no durable mark); got height "
          << node.Height());
  const uint256 tip_now = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_CHECK_MESSAGE(tip_now == a3, "the active tip must still be positional gate — not one DisconnectTip ran");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(finality_floor_raise_write_fault_leaves_ram_unchanged_and_is_retryable) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-pd2-raise-writefault";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 1;
  for (int hh = 1; hh <= 3; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  const auto id3 = node.HeaderIdAtHeight(3);
  BOOST_REQUIRE_MESSAGE(id3.has_value(), "id_H at 3 available on the live chain");
  BOOST_REQUIRE_EQUAL(node.FinalityFloor(), 0u);

  node.Db().TestSetFailWrites(true);
  const bool faulted = node.RaiseFinalityFloor(3, *id3);
  node.Db().TestSetFailWrites(false);
  BOOST_CHECK_MESSAGE(!faulted, "a raise whose durable write fails must report FAILURE — the persist never landed");
  BOOST_CHECK_MESSAGE(node.FinalityFloor() == 0u, "RAM floor must be UNCHANGED after a failed persist (write-first)");
  uint64_t durable = 999;
  BOOST_CHECK_MESSAGE(!node.Db().ReadFinalityFloor(durable), "no durable floor was written on the failed raise");

  const bool retried = node.RaiseFinalityFloor(3, *id3);
  BOOST_CHECK_MESSAGE(retried, "retrying the identical height after the fault clears must SUCCEED");
  BOOST_CHECK_MESSAGE(node.FinalityFloor() == 3u, "the RAM floor is now 3");
  BOOST_REQUIRE(node.Db().ReadFinalityFloor(durable));
  BOOST_CHECK_MESSAGE(durable == 3u, "and the durable floor is 3");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(finality_floor_survives_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-pd2-restart";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    for (int hh = 1; hh <= 3; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
    const auto id3 = node.HeaderIdAtHeight(3);
    BOOST_REQUIRE(id3.has_value());
    BOOST_REQUIRE_MESSAGE(node.RaiseFinalityFloor(3, *id3), "raise to 3 succeeds and persists");
    BOOST_REQUIRE_EQUAL(node.FinalityFloor(), 3u);
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on existing datadir (recover)");
    BOOST_CHECK_MESSAGE(node.FinalityFloor() == 3u, "a successfully raised floor is RETAINED across restart");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(finality_floor_failed_advance_preserves_existing_floor) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-pd2-failed-advance";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 1;
  for (int hh = 1; hh <= 5; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));

  const auto id3 = node.HeaderIdAtHeight(3);
  const auto id5 = node.HeaderIdAtHeight(5);
  BOOST_REQUIRE(id3.has_value() && id5.has_value());
  BOOST_REQUIRE_MESSAGE(node.RaiseFinalityFloor(3, *id3), "establish an existing floor at 3");
  BOOST_REQUIRE_EQUAL(node.FinalityFloor(), 3u);

  node.Db().TestSetFailWrites(true);
  const bool advanced = node.RaiseFinalityFloor(5, *id5);
  node.Db().TestSetFailWrites(false);
  BOOST_CHECK_MESSAGE(!advanced, "a faulted advance from a nonzero floor must report FAILURE");
  BOOST_CHECK_MESSAGE(node.FinalityFloor() == 3u, "the existing floor 3 is PRESERVED (not lowered, not raised)");
  uint64_t durable = 0;
  BOOST_REQUIRE(node.Db().ReadFinalityFloor(durable));
  BOOST_CHECK_MESSAGE(durable == 3u, "and the durable floor is still 3");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_persist_fault_retains_live_signal) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-q2-conflict-persistfault";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::node::NodeContext::AnchorConflict c;
  c.height = 42;
  c.our_id.fill(0x11);
  c.anchored_id.fill(0x99);
  c.btc_txid.fill(0x5a);

  node.Db().TestSetFailWrites(true);
  node.RecordAnchorConflict(c);
  node.Db().TestSetFailWrites(false);

  const auto got = node.GetAnchorConflict();
  BOOST_REQUIRE_MESSAGE(got.has_value(), "conflict retained in memory despite the persist fault");
  BOOST_CHECK_EQUAL(got->height, 42u);
  BOOST_CHECK(got->anchored_id == c.anchored_id);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_ack_height_guard_atomic) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-q2-conflict-ackguard";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::node::NodeContext::AnchorConflict c4;
  c4.height = 4;
  c4.our_id.fill(1);
  c4.anchored_id.fill(2);
  specie::node::NodeContext::AnchorConflict c6;
  c6.height = 6;
  c6.our_id.fill(3);
  c6.anchored_id.fill(4);
  node.RecordAnchorConflict(c4);
  node.RecordAnchorConflict(c6);

  // Multi-conflict list: recording c6 does NOT overwrite c4; clearing by height removes only the
  // specified height while preserving other latched conflicts.
  const auto miss = node.ClearAnchorConflict(99);
  BOOST_CHECK_MESSAGE(!miss.cleared, "acking an absent height must NOT clear");
  BOOST_CHECK(miss.had_conflict && miss.latched_height == 4u && miss.remaining == 2u);
  BOOST_REQUIRE_EQUAL(node.GetAnchorConflicts().size(), 2u);

  const auto hit4 = node.ClearAnchorConflict(4);
  BOOST_CHECK(hit4.cleared && hit4.remaining == 1u);
  BOOST_REQUIRE(node.GetAnchorConflict().has_value());
  BOOST_CHECK_EQUAL(node.GetAnchorConflict()->height, 6u);

  const auto hit6 = node.ClearAnchorConflict(6);
  BOOST_CHECK(hit6.cleared && hit6.remaining == 0u);
  BOOST_CHECK(!node.GetAnchorConflict().has_value());
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(finality_floor_rejects_overflow_reconciles_identity_and_tracks_unbacked) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-floor-durability-a2";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  // 1. On-disk floor >= 2^63 is rejected as malformed.
  {
    specie::storage::BlockDB db(dir / "db_overflow");
    BOOST_CHECK(!db.WriteFinalityFloor(uint64_t{1} << 63));
    specie::storage::BlockDB::FinalityFloorRecord bad;
    bad.height = uint64_t{1} << 63;
    BOOST_CHECK(!db.WriteFinalityFloorRecord(bad));
  }

  // 2. Storage write failure during RaiseFinalityFloorEx reports StorageError (not RacedOrIneligible).
  {
    specie::node::NodeContext node(*params, dir / "storage_err");
    BOOST_REQUIRE(node.Startup());
    for (int hh = 1; hh <= 3; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(hh)), owner}}));
    const auto id3 = node.HeaderIdAtHeight(3);
    BOOST_REQUIRE(id3.has_value());
    node.Db().TestSetFailWrites(true);
    const auto res = node.RaiseFinalityFloorEx(3, *id3);
    node.Db().TestSetFailWrites(false);
    BOOST_CHECK(res == specie::node::NodeContext::FloorRaiseResult::StorageError);
    BOOST_CHECK_EQUAL(node.FinalityFloor(), 0u);
  }

  // 3. Startup reconciliation refuses a persisted floor whose recorded block hash disagrees with
  //    the recovered active chain.
  {
    const sfs::path rdir = dir / "reconcile_mismatch";
    {
      specie::node::NodeContext node(*params, rdir);
      BOOST_REQUIRE(node.Startup());
      for (int hh = 1; hh <= 3; ++hh)
        BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(hh)), owner}}));
      specie::storage::BlockDB::FinalityFloorRecord rec;
      rec.height = 3;
      rec.has_identity = true;
      rec.block_hash.fill(0xab);  // wrong hash for height 3
      BOOST_REQUIRE(node.Db().WriteFinalityFloorRecord(rec));
    }
    {
      specie::node::NodeContext node(*params, rdir);
      BOOST_CHECK_MESSAGE(!node.Startup(), "startup must refuse when persisted floor hash mismatches recovered chain");
    }
  }

  // 4. Justifying Bitcoin anchor leaving the tracked Bitcoin chain latches floor_unbacked=true.
  {
    const sfs::path udir = dir / "unbacked";
    specie::node::NodeContext node(*params, udir);
    BOOST_REQUIRE(node.Startup());
    for (int hh = 1; hh <= 8; ++hh)
      BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(hh)), owner}}));
    const auto id2 = node.HeaderIdAtHeight(2);
    BOOST_REQUIRE(id2.has_value());

    const uint32_t kEasyBits = 0x2000ffff;
    arith_uint256 t;
    t.SetCompact(kEasyBits);
    const uint256 pl = ArithToUint256(t);
    auto mine_btc = [&](const uint256& prev, uint32_t tm, uint64_t salt) {
      specie::spv::BtcHeader h;
      h.version = 0x20000000;
      h.hashPrev = prev;
      h.merkleRoot = ArithToUint256(arith_uint256{salt});
      h.time = tm;
      h.bits = kEasyBits;
      while (!specie::spv::CheckHeaderPoW(h, pl))
        ++h.nonce;
      return h;
    };
    const auto cp = mine_btc(uint256{}, 1000000, 1);
    const auto a1 = mine_btc(cp.Hash(), 1000600, 2);
    const auto a2 = mine_btc(a1.Hash(), 1001200, 3);
    node.ConfigureBtcAnchorChain(cp, 0, specie::spv::SpvChainParams{pl, 2016});
    BOOST_REQUIRE_EQUAL(node.SubmitBtcHeaders({a1, a2}), 2);

    const auto fr = node.RaiseFinalityFloorForBtcAnchorEx(2, *id2, a1.Hash(), ArithToUint256(arith_uint256{77}), 2);
    BOOST_REQUIRE(fr == specie::node::NodeContext::FloorRaiseResult::Raised);
    BOOST_CHECK_EQUAL(node.FinalityFloor(), 2u);
    BOOST_CHECK(!node.IsFloorUnbacked());
    BOOST_CHECK_EQUAL(node.BtcFloorBackingStatus(), "backed");

    // Heavier competing Bitcoin branch drops a1 off the tracked chain -> floor_unbacked latches.
    const auto b1 = mine_btc(cp.Hash(), 1000601, 10);
    const auto b2 = mine_btc(b1.Hash(), 1001201, 11);
    const auto b3 = mine_btc(b2.Hash(), 1001801, 12);
    BOOST_REQUIRE_EQUAL(node.SubmitBtcHeaders({b1, b2, b3}), 3);
    BOOST_CHECK(node.IsFloorUnbacked());
    BOOST_CHECK_EQUAL(node.BtcFloorBackingStatus(), "unbacked");
    BOOST_CHECK_EQUAL(node.FinalityFloor(), 2u);
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_ack_erase_fault_preserves_alert) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-q2-conflict-erasefault";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::node::NodeContext::AnchorConflict c;
  c.height = 7;
  c.our_id.fill(1);
  c.anchored_id.fill(2);
  node.RecordAnchorConflict(c);
  BOOST_REQUIRE(node.GetAnchorConflict().has_value());

  node.Db().TestSetFailWrites(true);
  const auto oc = node.ClearAnchorConflict(7);
  node.Db().TestSetFailWrites(false);
  BOOST_CHECK_MESSAGE(!oc.cleared, "a failed erase must NOT report cleared");
  BOOST_CHECK_MESSAGE(oc.storage_error, "a failed erase reports a storage error");
  BOOST_REQUIRE_MESSAGE(node.GetAnchorConflict().has_value(), "the live alert is PRESERVED on a failed erase");

  const auto ok = node.ClearAnchorConflict(7);
  BOOST_CHECK(ok.cleared && !ok.storage_error);
  BOOST_CHECK(!node.GetAnchorConflict().has_value());
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_persist_and_ack_survive_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-q2-conflict-restart";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    specie::node::NodeContext::AnchorConflict c;
    c.height = 9;
    c.our_id.fill(5);
    c.anchored_id.fill(6);
    node.RecordAnchorConflict(c);
  }
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE_MESSAGE(node.GetAnchorConflict().has_value(), "a recorded conflict survives restart");
    BOOST_CHECK_EQUAL(node.GetAnchorConflict()->height, 9u);
    BOOST_CHECK(node.ClearAnchorConflict(9).cleared);
  }
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_CHECK_MESSAGE(!node.GetAnchorConflict().has_value(), "an acknowledged conflict does NOT resurrect");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_record_vs_ack_forced_interleaving) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-q2-conflict-forced";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::node::NodeContext::AnchorConflict c;
  c.height = 9;
  c.our_id.fill(5);
  c.anchored_id.fill(6);

  std::atomic<bool> hook_reached{false};
  std::atomic<bool> ack_attempting{false};
  std::atomic<bool> ack_done{false};

  std::thread acker([&] {
    while (!hook_reached.load())
      std::this_thread::yield();
    ack_attempting.store(true);
    node.ClearAnchorConflict(9);
    ack_done.store(true);
  });

  node.Db().TestSetAnchorWriteHook([&] {
    hook_reached.store(true);
    while (!ack_attempting.load())
      std::this_thread::yield();
    std::this_thread::sleep_for(std::chrono::milliseconds(150));
  });

  node.RecordAnchorConflict(c);
  acker.join();
  node.Db().TestSetAnchorWriteHook(nullptr);

  const bool mem = node.GetAnchorConflict().has_value();
  uint64_t h;
  std::array<uint8_t, 32> a{}, b{}, t{};
  const bool durable = node.Db().ReadAnchorConflict(h, a, b, t);
  BOOST_CHECK_MESSAGE(mem == durable,
                      "forced interleaving left memory/durable disagreeing (mem="
                          << mem << " durable=" << durable << ") — the resurrection race is reachable");
  BOOST_CHECK_MESSAGE(ack_done.load(), "the ack actually ran (the interleaving happened)");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(admission_verdict_classifies_match_lie_and_torn) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-admission-verdict-p1";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 1;
  for (int hh = 1; hh <= 10; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 10);

  using V = specie::chainstate::AdmissionVerdict;
  const uint256 tip_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  ::CBlockIndex* tip =
      const_cast<::CBlockIndex*>(WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(tip_hash)));
  BOOST_REQUIRE(tip && tip->nHeight == 10);

  BOOST_CHECK(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::MATCH);

  {
    const uint384 save = tip->executionRoot;
    tip->executionRoot.begin()[0] ^= 0xff;
    BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::LIE,
                        "a wrong executionRoot with a matching payloadRoot + authenticated ancestry is a LIE");
    tip->executionRoot = save;
  }
  {
    const uint64_t save = tip->baseFee;
    tip->baseFee = save + 1;
    BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::LIE,
                        "a wrong baseFee is a LIE");
    tip->baseFee = save;
  }
  BOOST_CHECK(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::MATCH);

  {
    const uint256 save = tip->payloadRoot;
    tip->payloadRoot.begin()[0] ^= 0xff;
    BOOST_CHECK_MESSAGE(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::TORN,
                        "a payloadRoot the stored body does not reproduce is TORN, not LIE");
    tip->payloadRoot = save;
  }

  {
    ::CBlockIndex* anc = tip->pprev->pprev->pprev;
    BOOST_REQUIRE(anc && anc->nHeight == 7);
    const uint256 save = anc->payloadRoot;
    anc->payloadRoot.begin()[0] ^= 0xff;
    BOOST_CHECK_MESSAGE(
        WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::TORN,
        "an ancestor body that no longer matches its header must yield TORN against the child (authenticated-ancestry precondition)");
    anc->payloadRoot = save;
  }
  BOOST_CHECK(WITH_LOCK(::cs_main, return node.VerifyBlockRootsForAdmission(*tip)) == V::MATCH);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_throwing_journal_read_during_disconnect_is_fatal_not_escaping) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-disconnect-journal-io-fatal";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}) && node.Height() == 1);
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(2), owner}}) && node.Height() == 2);
  BOOST_REQUIRE(!node.HadFatalError());

  node.Db().TestSetFailJournalReads(true);

  bool ok = true;
  BOOST_REQUIRE_NO_THROW(ok = node.DisconnectTip());
  BOOST_CHECK_MESSAGE(!ok, "DisconnectTip must report failure when the journal read faults");
  BOOST_CHECK_MESSAGE(
      node.HadFatalError(),
      "a journal-read I/O fault during disconnect must raise the FATAL state (caught -> DB_READ_FAIL -> "
      "ENGINE_POISONED), not be swallowed while the bridge and coin state describe different blocks");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_tx_location_index_fault_during_reorg_still_completes_resurrection) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-txloc-reorg-resurrect";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  for (int hh = 2; hh <= 1 + 8; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }
  std::string h;
  BOOST_REQUIRE_MESSAGE(node.GenerateBlock(owner, {}, h) == MO::Connected, "mine B carrying t1");
  BOOST_REQUIRE_EQUAL(node.Height(), 10);
  BOOST_REQUIRE_MESSAGE(!WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                        "t1 left the pool once mined into B");
  BOOST_REQUIRE(!node.HadFatalError());

  node.Db().TestSetFailTxLocationWrites(true);
  bool ok = true;
  BOOST_REQUIRE_NO_THROW(ok = node.DisconnectTip());
  BOOST_CHECK_MESSAGE(ok, "DisconnectTip succeeds — an aux-index fault must not fail the reorg");
  BOOST_REQUIRE_EQUAL(node.Height(), 9);
  node.Db().TestSetFailTxLocationWrites(false);

  BOOST_CHECK_MESSAGE(
      WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
      "t1 must resurrect — a tx-location index fault must not abort UpdateForReorg's resurrection re-add");
  BOOST_CHECK_MESSAGE(!node.HadFatalError(),
                      "an auxiliary tx-location index fault must be isolated (log+continue), not halt the node");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_tx_location_write_fault_on_connect_still_reconciles_the_frontier) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-txloc-connect-write-frontier";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int64_t LAG = static_cast<int64_t>(specie::consensus::AGG_LAG);

  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadMempoolSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS);
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  specie::tx::Word t1id{};
  BOOST_REQUIRE(specie::tx::Txid(m.t1, 3u, 0, t1id));

  specie::node::NodeContext node(*params, dir);
  node.SetServeMembership(true);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE_MESSAGE(node.Frontier() != nullptr, "the follower exists with -servemembership");
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node.Height() == 1);
  for (int hh = 2; hh <= 1 + 8; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node.Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }
  BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), 9 - LAG);

  node.Db().TestSetFailTxLocationWrites(true);
  MO mo = MO::Failed;
  std::string h;
  BOOST_REQUIRE_NO_THROW(mo = node.GenerateBlock(owner, {}, h));
  node.Db().TestSetFailTxLocationWrites(false);

  BOOST_CHECK_MESSAGE(mo == MO::Connected, "block B (carrying t1) connects despite the aux tx-index write fault");
  BOOST_REQUIRE_EQUAL(node.Height(), 10);
  BOOST_CHECK_MESSAGE(!WITH_LOCK(::cs_main, return node.Mempool().Exists(t1id)),
                      "t1 confirmed into B (connect committed)");
  BOOST_CHECK_MESSAGE(
      node.Frontier()->Height() == 10 - LAG,
      "frontier reconciliation (DriveFrontier) must complete despite the connected-side tx-index write fault; got "
          << node.Frontier()->Height() << " expected " << (10 - LAG));
  BOOST_CHECK_MESSAGE(!node.HadFatalError(), "aux-index write fault isolated, not fatal");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(frontier_root_at_is_memoized_and_reorg_safe) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-frontier-root-memo";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  specie::tx::Word owner{};
  owner[0] = 1;
  for (int h = 1; h <= 8; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));

  const uint64_t H = 5;
  const auto r1 = node.RootAtHeight(H);
  BOOST_REQUIRE(r1.has_value());
  const uint64_t after_cold = node.FrontierRootReplayCountForTest();

  const auto r1b = node.RootAtHeight(H);
  BOOST_REQUIRE(r1b.has_value());
  BOOST_CHECK_MESSAGE(*r1b == *r1, "a repeat root_at(H) returns the identical memoized root");
  BOOST_CHECK_MESSAGE(
      node.FrontierRootReplayCountForTest() == after_cold,
      "a repeat poll for the same target must be served from the memo — no second O(H) replay under cs_main");

  const auto rprev = node.RootAtHeight(H - 1);
  BOOST_REQUIRE(rprev.has_value());
  BOOST_CHECK_EQUAL(node.FrontierRootReplayCountForTest(), after_cold + 1);
  BOOST_CHECK_MESSAGE(*rprev != *r1, "root_at(H-1) covers [0..H-1] — a different frontier than [0..H]");

  // (2) REORG-SAFETY: change the block at height H, then the SAME height must recompute (new block hash = new
  uint256 at_H{};
  BOOST_REQUIRE(node.ActiveBlockId(H, at_H));
  BOOST_REQUIRE(node.InvalidateBlock(at_H));
  BOOST_REQUIRE_EQUAL(node.Height(), static_cast<int>(H - 1));
  specie::tx::Word owner2{};
  owner2[0] = 2;
  for (int h = (int)H; h <= 8; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner2}}));

  const uint64_t before_reorg_read = node.FrontierRootReplayCountForTest();
  const auto r2 = node.RootAtHeight(H);
  BOOST_REQUIRE(r2.has_value());
  BOOST_CHECK_MESSAGE(node.FrontierRootReplayCountForTest() == before_reorg_read + 1,
                      "a reorg changing block H is a new cache key → a fresh replay, not a stale memo hit");
  BOOST_CHECK_MESSAGE(
      *r2 != *r1,
      "root_at(H) after the reorg reflects the NEW block at H — the memo did not serve the pre-reorg root");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(frontier_root_at_is_served_off_the_servehistory_accumulator) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-frontier-root-fastpath";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeHistory(true);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.History());
  specie::tx::Word owner{};
  owner[0] = 1;
  for (int h = 1; h <= 8; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner}}));

  const uint64_t H = 5;
  auto active_H_id = [&]() {
    uint256 id{};
    BOOST_REQUIRE(node.ActiveBlockId(H, id));
    std::array<uint8_t, 32> a{};
    std::copy(id.begin(), id.end(), a.begin());
    return a;
  };
  auto wait_ready = [&](const std::array<uint8_t, 32>& want) {
    for (int i = 0; i < 4000; ++i) {
      if (node.History()->Count() == 9 && node.History()->RootAtCount(H + 1, want).has_value())
        return true;
      std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    return false;
  };
  BOOST_REQUIRE_MESSAGE(wait_ready(active_H_id()), "the -servehistory accumulator reached the tip and covers [0..H]");

  auto replay_root = [&](uint64_t upto) {
    specie::node::HistoryArchive arc;
    for (uint64_t h = 0; h <= upto; ++h) {
      uint256 id{};
      BOOST_REQUIRE(node.ActiveBlockId(h, id));
      BOOST_REQUIRE(arc.Append(id.begin()));
    }
    const auto f = arc.FrontierAt(upto + 1);
    BOOST_REQUIRE(f.has_value());
    specie::anchor::AnchorRoot out{};
    specie::ledger::WordToBytes(f->root().data(), out.data());
    return out;
  };

  const uint64_t before = node.FrontierRootReplayCountForTest();
  const auto rfast = node.RootAtHeight(H);
  BOOST_REQUIRE(rfast.has_value());
  BOOST_CHECK_MESSAGE(
      node.FrontierRootReplayCountForTest() == before,
      "with -servehistory covering the target, root_at(H) is served off the accumulator — NO O(H) replay under ::cs_main");
  BOOST_CHECK_MESSAGE(
      *rfast == replay_root(H),
      "the fast-path root_at(H) equals a replay of EXACTLY [0..H] (the served value is correct, not just present)");

  const auto rprev = node.RootAtHeight(H - 1);
  BOOST_REQUIRE(rprev.has_value());
  BOOST_CHECK_MESSAGE(*rprev != *rfast, "root_at(H-1) is a different frontier than root_at(H)");
  BOOST_CHECK_MESSAGE(node.FrontierRootReplayCountForTest() == before,
                      "the second fast-path read also avoids the replay");

  // REORG-SAFETY: change block H, re-mine to a distinct owner, wait for the accumulator to re-drive onto the new
  uint256 at_H{};
  BOOST_REQUIRE(node.ActiveBlockId(H, at_H));
  BOOST_REQUIRE(node.InvalidateBlock(at_H));
  BOOST_REQUIRE_EQUAL(node.Height(), static_cast<int>(H - 1));
  specie::tx::Word owner2{};
  owner2[0] = 2;
  for (int h = (int)H; h <= 8; ++h)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission((uint64_t)h), owner2}}));
  BOOST_REQUIRE_MESSAGE(wait_ready(active_H_id()), "the accumulator re-drove onto the NEW branch's [0..H]");

  std::array<uint8_t, 32> other_branch_H{};
  std::copy(at_H.begin(), at_H.end(), other_branch_H.begin());
  BOOST_CHECK_MESSAGE(
      !node.History()->RootAtCount(H + 1, other_branch_H).has_value(),
      "RootAtCount refuses the OTHER branch's tip id (leaf-id guard) — it never serves the wrong branch's root");

  const uint64_t before_reorg = node.FrontierRootReplayCountForTest();
  const auto r2 = node.RootAtHeight(H);
  BOOST_REQUIRE(r2.has_value());
  BOOST_CHECK_MESSAGE(*r2 != *rfast, "root_at(H) after the reorg reflects the NEW block at H, not a stale root");
  BOOST_CHECK_MESSAGE(
      *r2 == replay_root(H),
      "the post-reorg fast-path root_at(H) equals a replay of EXACTLY the NEW [0..H] (correct value on the new branch)");
  BOOST_CHECK_MESSAGE(node.FrontierRootReplayCountForTest() == before_reorg,
                      "the post-reorg read is served off the re-driven accumulator — still no O(H) replay");

  sfs::remove_all(dir);
}

// The top class holds 4095 capacity segments. Receipt counts coinbase outputs, tx inputs and outputs,
// lock and register txs, and releases. Under a header-only parent nothing later re-checks the body,
// so a body one segment over is refused here while one at the limit is stored.
BOOST_AUTO_TEST_CASE(receipt_capacity_gate_counts_coinbase_bridge_txs_and_releases) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  const sfs::path dir = sfs::temp_directory_path() / "specie-receipt-capacity";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(static_cast<int>(specie::consensus::AGG_LAG)));
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
    node.Chainstate().TestSetSkipContextualChecks(true);
  }

  const auto pbytes = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(pbytes.has_value());
  CBlockHeader ph;
  BOOST_REQUIRE(ph.Deserialize(pbytes->data(), CBlockHeader::HEADER_SIZE));
  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    BOOST_REQUIRE_MESSAGE(node.Chainstate().AcceptBlockHeader(ph, st), "the parent is known header-only");
  }

  auto child = [&](uint32_t n_plain_out) {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({1000ull, ShapeWord(0x01, 0)});
    bb.coinbase.push_back({1000ull, ShapeWord(0x01, 1)});
    AddOutputFiller(bb, n_plain_out, 100);
    bb.txs.push_back(ShapeTx(specie::consensus::TX_VERSION_BRIDGE_LOCK, 0, 1, 7));
    bb.txs.push_back(ShapeTx(specie::tx::TX_VERSION_BRIDGE_REGISTER, 0, 1, 8));
    AddShapeReleases(bb, 8);
    CBlockHeader h = ph;
    h.hashPrevBlock = ph.GetHash();
    h.nTime = ph.nTime + 1;
    SetPayloadRoot(h, bb);
    return HeaderPlusBody(h, bb);
  };

  // 2 coinbase + 4082 plain outputs + 2 bridge tx outputs + 1 lock + 1 register + 8 releases = 4096 segments.
  const auto over = child(4082);
  const auto fit = child(4081);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(over) == Outcome::INVALID, "4096 segments are over the top class");
  const Outcome fo = node.SubmitBlock(fit);
  BOOST_CHECK_MESSAGE(fo == Outcome::STORED, "4095 segments fit and the body is stored; got " << static_cast<int>(fo));
  BOOST_CHECK_EQUAL(node.Height(), static_cast<int>(specie::consensus::AGG_LAG));

  sfs::remove_all(dir);
}

// The connect-time capacity check adds the coinbase output maturing at this height. A body at 4095
// segments without it passes receipt, then fails here once the matured output is counted; one output
// fewer passes every check (activation is suppressed so the zero-input filler is never applied).
BOOST_AUTO_TEST_CASE(connect_capacity_gate_counts_the_matured_coinbase) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  const sfs::path dir = sfs::temp_directory_path() / "specie-connect-capacity-matured";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int N = params->GetConsensus().nCoinbaseMaturity;
  const uint64_t H = static_cast<uint64_t>(N) + 2;
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(N + 1));
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }
  node.SetSuppressActivationForTest(true);

  const auto tbytes = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tbytes.has_value());
  CBlockHeader th;
  specie::tx::BlockBody tbb;
  SplitBlock(*tbytes, th, tbb);
  BOOST_REQUIRE_EQUAL(tbb.coinbase.size(), 1u);
  BOOST_REQUIRE_MESSAGE(tbb.matured_slots.size() == 1u, "block H-N's single coinbase output matures at H");

  std::vector<specie::tx::Word> matured;
  {
    const std::string src_hex =
        WITH_LOCK(::cs_main,
                  return node.Chainstate().GetBlockAtHeight(static_cast<int>(H) - N)->GetBlockHash().ToString());
    specie::tx::BlockBody src;
    int sh = 0;
    BOOST_REQUIRE(node.GetBlockBody(src_hex, src, sh) && sh == static_cast<int>(H) - N);
    for (uint32_t j = 0; j < src.coinbase.size(); ++j) {
      specie::tx::Word c{};
      BOOST_REQUIRE(specie::tx::CoinbaseCommitment(H - N, j, src.coinbase[j].amount, src.coinbase[j].owner, c));
      matured.push_back(c);
    }
  }
  BOOST_REQUIRE_EQUAL(matured.size(), 1u);
  auto exec_root = [&](const specie::tx::BlockBody& bb) {
    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE(specie::chainstate::BuildBlockOps(matured, bb, H, ops));
    const specie::tx::Word er = specie::chainstate::ComputeExecutionRoot(ops, H);
    uint384 out;
    std::memcpy(out.begin(), er.data(), 48);
    return out;
  };
  BOOST_REQUIRE_MESSAGE(exec_root(tbb) == th.executionRoot, "the test derives the template's executionRoot");

  auto child = [&](uint32_t n_plain_out) {
    specie::tx::BlockBody bb;
    bb.coinbase = tbb.coinbase;
    bb.matured_slots = tbb.matured_slots;
    AddOutputFiller(bb, n_plain_out, 100);
    bb.txs.push_back(ShapeTx(specie::consensus::TX_VERSION_BRIDGE_LOCK, 0, 1, 7));
    bb.txs.push_back(ShapeTx(specie::tx::TX_VERSION_BRIDGE_REGISTER, 0, 1, 8));
    AddShapeReleases(bb, 8);
    CBlockHeader h = th;
    SetPayloadRoot(h, bb);
    h.executionRoot = exec_root(bb);
    return HeaderPlusBody(h, bb);
  };

  // 1 coinbase + 4082 plain + 2 bridge outputs + 1 lock + 1 register + 8 releases = 4095 at receipt, 4096 with matured.
  const auto over = child(4082);
  const auto fit = child(4081);
  const Outcome oo = node.SubmitBlock(over);
  BOOST_CHECK_MESSAGE(oo == Outcome::INVALID,
                      "the matured output pushes the body over the top class; got " << static_cast<int>(oo));
  const Outcome fo = node.SubmitBlock(fit);
  BOOST_CHECK_MESSAGE(fo == Outcome::CONNECTED,
                      "4095 segments with the matured output pass every receipt check; got " << static_cast<int>(fo));
  BOOST_CHECK_EQUAL(node.Height(), N + 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(node_mempool_network_binding) {
  const sfs::path base = sfs::temp_directory_path() / "specie-mempool-netbind";
  sfs::remove_all(base);

  auto check = [&](std::unique_ptr<specie::chainstate::ChainParams> params, uint32_t expect, const char* name) {
    const sfs::path dir = base / name;
    sfs::create_directories(dir);
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE_EQUAL(node.SigningNetworkId(), expect);
    node.BuildMempool();
    BOOST_CHECK_MESSAGE(node.Mempool().NetworkId() == expect,
                        std::string(name) + ": mempool must bind the node's signing network " + std::to_string(expect) +
                            " (got " + std::to_string(node.Mempool().NetworkId()) +
                            ") — a dropped network_id falls back to 3");
  };

  check(specie::chainstate::ChainParams::CreateMainNet(), 1u, "mainnet");
  check(specie::chainstate::ChainParams::CreateTestNet(), 2u, "testnet");
  check(specie::chainstate::ChainParams::CreateRegTest(), 3u, "regtest");
  sfs::remove_all(base);
}

BOOST_AUTO_TEST_CASE(required_base_fee_rejects_corrupted_parent_payload_root) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-req-basefee-payloadroot";
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  const FlatFilePos pos = node.Bodies().WriteBody(body);
  BOOST_REQUIRE(!pos.IsNull());

  uint256 ph{};
  ph.begin()[0] = 0x77;
  ::CBlockIndex p;
  bool io = false;
  {
    LOCK(::cs_main);
    const auto pr = specie::ledger::ComputePayloadRoot(bb);
    std::memcpy(p.payloadRoot.begin(), pr.data(), 32);
    p.payloadRoot.begin()[0] ^= 0xFF;
    p.phashBlock = &ph;
    p.nHeight = 5;
    p.baseFee = static_cast<uint64_t>(specie::consensus::BASE_FEE_GENESIS);
    p.nStatus = BLOCK_HAVE_DATA;
    p.nFile = pos.nFile;
    p.nDataPos = pos.nPos;
    (void)node.RequiredBaseFeeForTest(&p, static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES), &io);
  }
  BOOST_CHECK_MESSAGE(io, "corrupted parent body failing payloadRoot check must report io_err (local fault)");

  sfs::remove_all(dir);
}

#ifdef SPECIE_TEST_SEAMS
BOOST_AUTO_TEST_CASE(template_projection_exception_reverts_live_state_via_raii) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-template-proj-raii";
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  specie::tx::Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE(node.MineTo(1));
  const auto root_after_1 = node.EngineLiveRootForTest();

  node.TestThrowAfterProjectionApplyForTest(true);
  bool caught = false;
  try {
    (void)node.GetBlockTemplate(owner);
  } catch (const std::bad_alloc&) {
    caught = true;
  }
  BOOST_CHECK_MESSAGE(caught, "injected bad_alloc after projection ApplyPlaced must propagate to caller");
  BOOST_CHECK_MESSAGE(node.EngineLiveRootForTest() == root_after_1,
                      "RAII guard must revert live coin state on exception so no unmined value leaks");
  BOOST_CHECK_MESSAGE(node.MineTo(2), "subsequent MineTo after reverted projection exception must succeed cleanly");
  BOOST_CHECK_EQUAL(node.Height(), 2);

  sfs::remove_all(dir);
}
#endif

BOOST_AUTO_TEST_CASE(consensus_invalid_block_stays_rejected_after_reconsider_and_restart) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  const sfs::path dir = sfs::temp_directory_path() / "specie-invalid-reconsider-restart";
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  auto check_indexed_and_failed = [](specie::node::NodeContext& node, const uint256& hash, const char* phase) {
    const ::CBlockIndex* idx = WITH_LOCK(::cs_main, return node.Chainstate().LookupBlockIndex(hash));
    BOOST_REQUIRE_MESSAGE(idx != nullptr, phase << ": invalid block must stay indexed");
    BOOST_CHECK_MESSAGE((idx->nStatus & BLOCK_HAVE_DATA) != 0,
                        phase << ": invalid block body must stay stored so ReconsiderBlock re-evaluates it");
    BOOST_CHECK_MESSAGE((idx->nStatus & BLOCK_FAILED_VALID) != 0,
                        phase << ": invalid block must remain marked BLOCK_FAILED_VALID");
  };

  uint256 tip1_hash;
  uint256 bad_hash;
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    {
      LOCK(::cs_main);
      node.Chainstate().TestSetSkipPoWChecks(true);
    }
    specie::tx::Word owner{};
    owner[0] = 0x22;
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}));
    BOOST_REQUIRE_EQUAL(node.Height(), 1);
    tip1_hash = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

    // Assemble a valid height-2 template (valid baseFee, payloadRoot, ringRoot, executionRoot)
    // and corrupt stateRoot so SubmitBlock stores the body and ConnectTip condemns it with
    // BLOCK_FAILED_VALID.
    const auto tmpl = node.AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE(tmpl.has_value());
    CBlockHeader h;
    BOOST_REQUIRE(h.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
    h.stateRoot.data()[0] ^= 0x01;
    bad_hash = h.GetHash();
    const auto hb = h.Serialize();
    std::vector<uint8_t> wire(hb.begin(), hb.end());
    wire.insert(wire.end(), tmpl->begin() + CBlockHeader::HEADER_SIZE, tmpl->end());

    const Outcome out = node.SubmitBlock(wire);
    BOOST_CHECK_MESSAGE(out == Outcome::INVALID, "corrupted stateRoot block must be rejected");
    BOOST_CHECK_EQUAL(node.Height(), 1);
    check_indexed_and_failed(node, bad_hash, "after SubmitBlock");

    // ReconsiderBlock clears the failure flag and re-runs ConnectTip against the stored body,
    // which must reject and re-mark BLOCK_FAILED_VALID.
    (void)node.ReconsiderBlock(bad_hash);
    BOOST_CHECK_EQUAL(node.Height(), 1);
    const uint256 cur_tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
    BOOST_CHECK(cur_tip == tip1_hash);
    check_indexed_and_failed(node, bad_hash, "after ReconsiderBlock");
  }

  // After restart on the same datadir, the block stays indexed and failed both before and after
  // ReconsiderBlock, and tip remains at height 1.
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    {
      LOCK(::cs_main);
      node.Chainstate().TestSetSkipPoWChecks(true);
    }
    BOOST_CHECK_EQUAL(node.Height(), 1);
    check_indexed_and_failed(node, bad_hash, "after restart before ReconsiderBlock");
    (void)node.ReconsiderBlock(bad_hash);
    BOOST_CHECK_EQUAL(node.Height(), 1);
    const uint256 cur_tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
    BOOST_CHECK(cur_tip == tip1_hash);
    check_indexed_and_failed(node, bad_hash, "after restart and ReconsiderBlock");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submit_block_write_body_failure_returns_system_error_without_bodyless_count) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  const sfs::path dir = sfs::temp_directory_path() / "specie-submit-writebody-fail";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }
  specie::tx::Word owner{};
  owner[0] = 0x33;
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 1);

  const auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl.has_value());
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const uint256 b2_hash = h.GetHash();

  node.Bodies().TestSetFailWrites(true);
  const Outcome out = node.SubmitBlock(*tmpl);
  node.Bodies().TestSetFailWrites(false);

  BOOST_CHECK_MESSAGE(out == Outcome::SYSTEM_ERROR, "WriteBody failure must return SYSTEM_ERROR");
  BOOST_CHECK_MESSAGE(node.HadFatalError(), "WriteBody failure must latch a fatal error");
  BOOST_CHECK_EQUAL(node.Height(), 1);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(*tmpl) == Outcome::SYSTEM_ERROR,
                      "subsequent SubmitBlock after WriteBody fatal error must be refused");
  {
    LOCK(::cs_main);
    const ::CBlockIndex* idx = node.Chainstate().LookupBlockIndex(b2_hash);
    BOOST_REQUIRE(idx != nullptr);
    BOOST_CHECK_MESSAGE(!(idx->nStatus & BLOCK_HAVE_DATA), "failed WriteBody must not set BLOCK_HAVE_DATA");
    BOOST_CHECK_MESSAGE(!idx->HaveNumChainTxs(), "failed WriteBody must not count bodyless block transactions");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_tip_rollback_refuses_to_disconnect_at_or_below_finality_floor) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-failed-tip-below-floor";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  specie::tx::Word owner{};
  owner[0] = 0x44;
  for (int hh = 1; hh <= 3; ++hh)
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(hh)), owner}}));
  BOOST_REQUIRE_EQUAL(node.Height(), 3);

  const auto id3 = node.HeaderIdAtHeight(3);
  BOOST_REQUIRE(id3.has_value());
  BOOST_REQUIRE(node.RaiseFinalityFloor(3, *id3));
  BOOST_REQUIRE_EQUAL(node.FinalityFloor(), 3u);

  const uint256 h3 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE(WITH_LOCK(::cs_main, return node.Chainstate().TestPersistFailedNoDisconnect(h3)));

  {
    LOCK(::cs_main);
    BOOST_CHECK_MESSAGE(!node.Chainstate().ActivateBestChain(nullptr),
                        "ActivateBestChain must refuse rolling back a FAILED tip at/below finality floor");
    BOOST_CHECK_MESSAGE(node.Chainstate().HadFatalError(), "refusal must latch fatal error");
    BOOST_CHECK_EQUAL(node.Chainstate().GetChainHeight(), 3);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(corrupt_ancestor_body_on_disk_does_not_condemn_valid_descendant) {
  using Outcome = specie::chainstate::BlockSubmitOutcome;
  const sfs::path dir = sfs::temp_directory_path() / "specie-corrupt-ancestor-ring";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 0x55;

  std::vector<uint8_t> b3_bytes;
  uint256 b3_hash;
  FlatFilePos b1_pos;
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    WITH_LOCK(::cs_main, node.Chainstate().TestSetSkipPoWChecks(true));
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}));
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(2), owner}}));
    BOOST_REQUIRE_EQUAL(node.Height(), 2);

    const auto tmpl = node.AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE(tmpl.has_value());
    b3_bytes = *tmpl;
    CBlockHeader h3;
    BOOST_REQUIRE(h3.Deserialize(b3_bytes.data(), CBlockHeader::HEADER_SIZE));
    b3_hash = h3.GetHash();

    LOCK(::cs_main);
    const ::CBlockIndex* b1 = node.Chainstate().GetBlockAtHeight(1);
    BOOST_REQUIRE(b1 != nullptr);
    b1_pos = b1->GetBlockPos();
    BOOST_REQUIRE(!b1_pos.IsNull());
  }

  // Forge block 1's stored body in-place while recomputing BodyStore's trailing SHA-256 frame
  // hash so ReadBody and DeserializeBlockBody both succeed, leaving only payloadRoot mismatched.
  {
    const sfs::path blk = dir / "blocks" / "blk00000.dat";
    std::fstream f(blk, std::ios::in | std::ios::out | std::ios::binary);
    BOOST_REQUIRE(f.is_open());
    f.seekg(static_cast<std::streamoff>(b1_pos.nPos));
    uint8_t hdr[8]{};
    f.read(reinterpret_cast<char*>(hdr), 8);
    BOOST_REQUIRE(f.good());
    const uint32_t len = static_cast<uint32_t>(hdr[4]) | (static_cast<uint32_t>(hdr[5]) << 8) |
                         (static_cast<uint32_t>(hdr[6]) << 16) | (static_cast<uint32_t>(hdr[7]) << 24);
    std::vector<uint8_t> payload(len);
    f.read(reinterpret_cast<char*>(payload.data()), static_cast<std::streamsize>(len));
    BOOST_REQUIRE(f.good());
    specie::tx::BlockBody bb;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(payload, bb));
    BOOST_REQUIRE(!bb.coinbase.empty());
    bb.coinbase[0].owner[0] ^= 0x01;
    const std::vector<uint8_t> forged = specie::tx::SerializeBlockBody(bb);
    BOOST_REQUIRE_EQUAL(forged.size(), payload.size());
    std::array<uint8_t, 32> trailing{};
    CSHA256().Write(forged.data(), forged.size()).Finalize(trailing.data());
    f.seekp(static_cast<std::streamoff>(b1_pos.nPos + 8));
    f.write(reinterpret_cast<const char*>(forged.data()), static_cast<std::streamsize>(forged.size()));
    f.write(reinterpret_cast<const char*>(trailing.data()), static_cast<std::streamsize>(trailing.size()));
    f.flush();
    BOOST_REQUIRE(f.good());
  }

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    WITH_LOCK(::cs_main, node.Chainstate().TestSetSkipPoWChecks(true));
    const Outcome out = node.SubmitBlock(b3_bytes);
    BOOST_CHECK_MESSAGE(out == Outcome::SYSTEM_ERROR,
                        "corrupt ancestor body must fail as SYSTEM_ERROR, not INVALID; got " << static_cast<int>(out));
    LOCK(::cs_main);
    BOOST_CHECK_MESSAGE(!node.Chainstate().IsPreIndexRejected(b3_hash),
                        "valid descendant must not be durably rejected due to local ancestor corruption");
    const ::CBlockIndex* b3i = node.Chainstate().LookupBlockIndex(b3_hash);
    BOOST_CHECK_MESSAGE(!b3i || !(b3i->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                        "valid descendant must not be marked FAILED");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(serve_membership_proof_pairs_proof_and_blockhash_atomically) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-atomic-membership-serve";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int MAT = params->GetConsensus().nCoinbaseMaturity;
  const int TIP_H = MAT + LAG + 2;

  specie::node::NodeContext node(*params, dir);
  node.SetServeMembership(true);
  BOOST_REQUIRE(node.Startup());

  std::vector<specie::tx::Word> coinbase_commits;
  for (int h = 1; h <= TIP_H; ++h) {
    specie::tx::Word owner{};
    owner[0] = static_cast<uint8_t>(h);
    const uint64_t amt = specie::tx::Emission(static_cast<uint64_t>(h));
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{amt, owner}}));
    specie::tx::Word c{};
    BOOST_REQUIRE(specie::tx::CoinbaseCommitment(static_cast<uint64_t>(h), 0, amt, owner, c));
    coinbase_commits.push_back(c);
  }
  BOOST_REQUIRE_EQUAL(node.Height(), TIP_H);
  BOOST_REQUIRE(node.Frontier() != nullptr);
  BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), MAT + 2);

  auto fold_proof = [](const specie::ledger::MembershipProof& p) {
    specie_core::W12 cur = specie::ledger::WordFromBytes(p.leaf.data());
    for (size_t l = 0; l < p.siblings.size(); ++l) {
      const specie_core::W12 s = specie::ledger::WordFromBytes(p.siblings[l].data());
      cur = ((p.index >> l) & 1u) ? specie_core::h2(s, cur) : specie_core::h2(cur, s);
    }
    return cur;
  };

  // Single-threaded baseline: height-1 coinbase matures at height 1 + MAT and is live at frontier MAT + 2.
  {
    specie::node::FrontierFollower::ProofOutcome outcome{};
    specie::ledger::MembershipProof proof;
    int64_t height = -1;
    std::string bh;
    BOOST_REQUIRE(node.ServeMembershipProof(coinbase_commits[0].data(), outcome, proof, height, bh));
    BOOST_REQUIRE(outcome == specie::node::FrontierFollower::ProofOutcome::Ok);
    BOOST_REQUIRE_EQUAL(height, MAT + 2);
    BOOST_REQUIRE(proof.present);
    const auto parsed = uint256::FromHex(bh);
    BOOST_REQUIRE(parsed.has_value());
    specie_core::W12 hdr_root{};
    {
      LOCK(::cs_main);
      const ::CBlockIndex* bi = node.Chainstate().LookupBlockIndex(*parsed);
      BOOST_REQUIRE(bi != nullptr);
      BOOST_CHECK_EQUAL(bi->nHeight, height);
      hdr_root = specie::ledger::WordFromBytes(bi->stateRoot.begin());
    }
    BOOST_CHECK(fold_proof(proof) == hdr_root);
  }

  // Concurrent flap: while one thread invalidates and reconsiders tips above the frontier, every
  // served (proof, height, blockhash) must fold to that exact blockhash's stateRoot.
  const auto tip_hex = node.BestBlockHashHex();
  const auto tip_hash = uint256::FromHex(tip_hex);
  BOOST_REQUIRE(tip_hash.has_value());
  std::atomic<bool> stop{false};
  std::atomic<int> mismatches{0};
  std::atomic<int> ok_reads{0};
  std::thread reader([&] {
    while (!stop.load(std::memory_order_relaxed)) {
      specie::node::FrontierFollower::ProofOutcome outcome{};
      specie::ledger::MembershipProof proof;
      int64_t height = -1;
      std::string bh;
      if (!node.ServeMembershipProof(coinbase_commits[0].data(), outcome, proof, height, bh))
        continue;
      if (outcome != specie::node::FrontierFollower::ProofOutcome::Ok)
        continue;
      const auto parsed = uint256::FromHex(bh);
      if (!parsed.has_value()) {
        ++mismatches;
        continue;
      }
      specie_core::W12 hdr_root{};
      bool found = false;
      int bh_height = -1;
      {
        LOCK(::cs_main);
        const ::CBlockIndex* bi = node.Chainstate().LookupBlockIndex(*parsed);
        if (bi) {
          found = true;
          bh_height = bi->nHeight;
          hdr_root = specie::ledger::WordFromBytes(bi->stateRoot.begin());
        }
      }
      if (!found || bh_height != height || (proof.present && !(fold_proof(proof) == hdr_root))) {
        ++mismatches;
      }
      ++ok_reads;
    }
  });
  for (int i = 0; i < 20; ++i) {
    BOOST_REQUIRE(node.InvalidateBlock(*tip_hash));
    BOOST_REQUIRE(node.ReconsiderBlock(*tip_hash));
  }
  stop.store(true, std::memory_order_relaxed);
  reader.join();

  BOOST_CHECK_GT(ok_reads.load(), 0);
  BOOST_CHECK_EQUAL(mismatches.load(), 0);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(detected_coin_state_tear_persists_marker_and_refuses_plain_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-torn-marker-restart";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 0x61;

  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}));
    BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(2), owner}}));
    BOOST_REQUIRE(node.Db().WriteCoinStateTorn("state-root mismatch"));
    BOOST_CHECK(node.Db().HasCoinStateTorn());
  }

  // A plain restart (without -checkstatedb) must refuse once a coin-state tear was recorded.
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_CHECK_MESSAGE(!node.Startup(),
                        "plain restart must refuse to resume when a coin-state tear marker is persisted");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(spv_header_reload_refuses_iterator_error_and_malformed_record) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-spv-reload-errors";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  const uint32_t kEasyBits = 0x2000ffff;
  arith_uint256 t;
  t.SetCompact(kEasyBits);
  const uint256 pl = ArithToUint256(t);
  auto mine_btc = [&](const uint256& prev, uint32_t tm, uint64_t salt) {
    specie::spv::BtcHeader h;
    h.version = 0x20000000;
    h.hashPrev = prev;
    h.merkleRoot = ArithToUint256(arith_uint256{salt});
    h.time = tm;
    h.bits = kEasyBits;
    while (!specie::spv::CheckHeaderPoW(h, pl))
      ++h.nonce;
    return h;
  };
  const auto cp = mine_btc(uint256{}, 1000000, 1);
  const auto b1 = mine_btc(cp.Hash(), 1000600, 2);

  // Subcase 1: iterator read error sets complete=false and makes ConfigureBtcAnchorChain refuse.
  {
    const sfs::path d1 = dir / "iter_err";
    specie::node::NodeContext node(*params, d1);
    BOOST_REQUIRE(node.Startup());
    node.ConfigureBtcAnchorChain(cp, 0, specie::spv::SpvChainParams{pl, 2016});
    BOOST_REQUIRE_EQUAL(node.SubmitBtcHeaders({b1}), 1);

    node.Db().TestSetIteratorReadFail(true);
    std::vector<specie::storage::BlockDB::BtcSpvHeaderRecord> recs;
    bool complete = true;
    node.Db().ReadBtcSpvHeaders(recs, &complete);
    BOOST_CHECK_MESSAGE(!complete, "ReadBtcSpvHeaders must report complete=false on iterator error");
    BOOST_CHECK_THROW(node.ConfigureBtcAnchorChain(cp, 0, specie::spv::SpvChainParams{pl, 2016}), std::runtime_error);
    BOOST_CHECK(!node.BtcAnchorChainConfigured());
    node.Db().TestSetIteratorReadFail(false);
  }

  // Subcase 2: hash-mismatched persisted SPV header causes Startup() with configured chain to fail.
  {
    const sfs::path d2 = dir / "bad_rec";
    {
      specie::node::NodeContext node(*params, d2);
      BOOST_REQUIRE(node.Startup());
      specie::storage::BlockDB::BtcSpvHeaderRecord bad;
      bad.height = 1;
      bad.hash.fill(0xee);  // does not match b1.Hash()
      const auto raw = specie::spv::BtcHeaderToBytes(b1);
      BOOST_REQUIRE_EQUAL(raw.size(), 80u);
      std::memcpy(bad.header.data(), raw.data(), 80);
      BOOST_REQUIRE(node.Db().WriteBtcSpvHeaders({bad}));
    }
    {
      specie::node::NodeContext node(*params, d2);
      node.ConfigureBtcAnchorChain(cp, 0, specie::spv::SpvChainParams{pl, 2016});
      BOOST_CHECK_MESSAGE(!node.Startup(), "Startup must refuse when persisted SPV header fails hash binding");
    }
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(anchor_conflict_persist_retry_and_deterministic_cap) {
  using CR = specie::node::NodeContext::ConflictRecordResult;
  const sfs::path dir = sfs::temp_directory_path() / "specie-conflict-cap-and-persist";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  // 1. Persist failure returns PersistFailed, sets unpersisted flag, and retries on duplicate submit.
  {
    specie::node::NodeContext node(*params, dir / "persist_retry");
    BOOST_REQUIRE(node.Startup());
    specie::node::NodeContext::AnchorConflict c;
    c.height = 12;
    c.our_id.fill(0x11);
    c.anchored_id.fill(0x22);
    c.btc_txid.fill(0x33);

    node.Db().TestSetFailWrites(true);
    BOOST_CHECK(node.RecordAnchorConflict(c) == CR::PersistFailed);
    BOOST_CHECK(node.HasUnpersistedAnchorConflict());
    node.Db().TestSetFailWrites(false);

    BOOST_CHECK(node.RecordAnchorConflict(c) == CR::Duplicate);
    BOOST_CHECK(!node.HasUnpersistedAnchorConflict());
    std::vector<specie::storage::BlockDB::AnchorConflictRecord> stored;
    BOOST_REQUIRE(node.Db().ReadAnchorConflicts(stored));
    BOOST_REQUIRE_EQUAL(stored.size(), 1u);
    BOOST_CHECK_EQUAL(stored[0].height, 12u);
  }

  // 2. Bounded 256-entry set: kept in canonical order, never evicts a latched alert, and reports
  //    CapacityFull for any conflict past the cap.
  {
    specie::node::NodeContext asc(*params, dir / "cap_asc");
    specie::node::NodeContext desc(*params, dir / "cap_desc");
    BOOST_REQUIRE(asc.Startup());
    BOOST_REQUIRE(desc.Startup());

    auto make_c = [](uint64_t h) {
      specie::node::NodeContext::AnchorConflict c;
      c.height = h;
      c.our_id.fill(0x01);
      c.anchored_id.fill(0x02);
      c.btc_txid[0] = static_cast<uint8_t>(h & 0xff);
      c.btc_txid[1] = static_cast<uint8_t>((h >> 8) & 0xff);
      return c;
    };
    for (uint64_t h = 100; h < 360; ++h)
      (void)asc.RecordAnchorConflict(make_c(h));
    for (uint64_t h = 359; h >= 100; --h)
      (void)desc.RecordAnchorConflict(make_c(h));

    const auto va = asc.GetAnchorConflicts();
    const auto vd = desc.GetAnchorConflicts();
    BOOST_REQUIRE_EQUAL(va.size(), 256u);
    BOOST_REQUIRE_EQUAL(vd.size(), 256u);
    for (size_t i = 0; i < 256u; ++i) {
      BOOST_CHECK_EQUAL(va[i].height, 100u + i);  // first 256 arrivals: 100..355
      BOOST_CHECK_EQUAL(vd[i].height, 104u + i);  // first 256 arrivals: 359..104, sorted
    }

    // Higher-height conflict past the cap must report CapacityFull and not enter the set.
    BOOST_CHECK(asc.RecordAnchorConflict(make_c(999)) == CR::CapacityFull);
    BOOST_CHECK_EQUAL(asc.GetAnchorConflicts().back().height, 355u);

    // A lower-height conflict is refused too: no latched alert is dropped without an ack.
    BOOST_CHECK(asc.RecordAnchorConflict(make_c(5)) == CR::CapacityFull);
    BOOST_CHECK_EQUAL(asc.GetAnchorConflicts().front().height, 100u);
    BOOST_CHECK_EQUAL(asc.GetAnchorConflicts().back().height, 355u);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(clear_anchor_conflict_refuses_ambiguity_and_disambiguates_by_txid_and_id) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-clear-disambiguate";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  auto make_c = [](uint64_t h, uint8_t tx_tag, uint8_t id_tag) {
    specie::node::NodeContext::AnchorConflict c;
    c.height = h;
    c.our_id.fill(0x10);
    c.anchored_id.fill(id_tag);
    c.btc_txid.fill(tx_tag);
    return c;
  };
  const auto c1 = make_c(4, 0xaa, 0x21);
  const auto c2a = make_c(4, 0xbb, 0x22);
  const auto c2b = make_c(4, 0xbb, 0x23);
  BOOST_REQUIRE(node.RecordAnchorConflict(c1) == specie::node::NodeContext::ConflictRecordResult::Recorded);
  BOOST_REQUIRE(node.RecordAnchorConflict(c2a) == specie::node::NodeContext::ConflictRecordResult::Recorded);
  BOOST_REQUIRE(node.RecordAnchorConflict(c2b) == specie::node::NodeContext::ConflictRecordResult::Recorded);
  BOOST_REQUIRE_EQUAL(node.GetAnchorConflicts().size(), 3u);

  // Bare clear and height-only clear must refuse atomically while multiple conflicts match.
  {
    const auto oc = node.ClearAnchorConflict();
    BOOST_CHECK(!oc.cleared && oc.multiple_conflicts && oc.remaining == 3u);
  }
  {
    const auto oc = node.ClearAnchorConflict(4);
    BOOST_CHECK(!oc.cleared && oc.multiple_conflicts && oc.remaining == 3u);
  }
  // Height + btc_txid still ambiguous when two outputs in the same tx conflict at height 4.
  {
    const auto oc = node.ClearAnchorConflict(4, c2a.btc_txid);
    BOOST_CHECK(!oc.cleared && oc.multiple_conflicts && oc.remaining == 3u);
  }
  // Unique (height, btc_txid) clears only c1.
  {
    const auto oc = node.ClearAnchorConflict(4, c1.btc_txid);
    BOOST_CHECK(oc.cleared && !oc.multiple_conflicts && oc.remaining == 2u);
  }
  // Unique (height, btc_txid, anchored_id) clears only c2b, leaving c2a latched.
  {
    const auto oc = node.ClearAnchorConflict(4, c2b.btc_txid, c2b.anchored_id);
    BOOST_CHECK(oc.cleared && !oc.multiple_conflicts && oc.remaining == 1u);
    const auto rem = node.GetAnchorConflict();
    BOOST_REQUIRE(rem.has_value());
    BOOST_CHECK(rem->anchored_id == c2a.anchored_id);
  }
  // With exactly one conflict left, bare clear succeeds.
  {
    const auto oc = node.ClearAnchorConflict();
    BOOST_CHECK(oc.cleared && !oc.multiple_conflicts && oc.remaining == 0u);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
