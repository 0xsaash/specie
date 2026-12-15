// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for RebuildBlockTreeFromSubstrate, which rebuilds the in-memory block tree from the database.
// Each test persists block index entries and the committed-tip pointer into BlockDB, then rebuilds
// into a fresh BlockManager from the stored data alone.
// Checks that tip, heights, chainwork, body locations, status and parent links round-trip, that a
// fresh datadir returns false, and that an incomplete index scan, an inconsistent tip pointer or a
// tip missing from the index is refused. Also covers failed-block marks and off-main forks
// across a reopen.

#include <chainstate/chain_persistence_graft.hpp>
#include <chainstate/block_manager.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <chain.h>
#include <storage/block_db.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <span>
#include <vector>

namespace sfs = std::filesystem;
using namespace specie;

namespace {
uint256 FillU256(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 FillU384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}

::CBlockHeader Hdr(const uint256& prev, uint32_t time, int k) {
  ::CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = FillU256(0x20 + k);
  h.nTime = time;
  h.nBits = 0x207fffffu;
  h.nNonce = static_cast<uint32_t>(k);
  h.stateRoot = FillU384(0x30 + k);
  return h;
}

void Persist(specie::storage::BlockDB& db, ::CBlockIndex* node) {
  node->nStatus = BLOCK_VALID_TREE | BLOCK_HAVE_DATA;
  node->nFile = 1;
  node->nDataPos = 100u + static_cast<unsigned>(node->nHeight);
  const auto entry = EncodeDiskIndex(*node);
  const uint256 h = node->GetBlockHash();
  specie::storage::TipPointer tip;
  tip.height = static_cast<uint64_t>(node->nHeight);
  std::memcpy(tip.hash.data(), h.begin(), 32);
  std::memcpy(tip.root.data(), node->stateRoot.begin(), 48);
  db.CommitConnect(std::span<const uint8_t>(h.begin(), 32), entry, tip);
}

void PersistOffMain(specie::storage::BlockDB& db, ::CBlockIndex* node, bool failed) {
  node->nStatus = BLOCK_VALID_TREE | BLOCK_HAVE_DATA | (failed ? BLOCK_FAILED_VALID : 0u);
  node->nFile = 1;
  node->nDataPos = 200u + static_cast<unsigned>(node->nHeight);
  const auto entry = EncodeDiskIndex(*node);
  const uint256 h = node->GetBlockHash();
  if (failed)
    db.MarkFailedAtomic(std::span<const uint8_t>(h.begin(), 32), entry);
  else
    db.WriteIndexSync(std::span<const uint8_t>(h.begin(), 32), entry);
}
}

BOOST_AUTO_TEST_SUITE(chain_persistence_graft)

BOOST_AUTO_TEST_CASE(rebuild_main_chain_from_substrate) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-ab4-persist";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  storage::BlockDB db(tmp / "blockdb", false, true);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE_MESSAGE(bm1.Initialize(g), "source: BlockManager init from genesis");
  const ::CBlockHeader b1 = Hdr(g.GetHash(), t0 + 600, 1);
  const ::CBlockHeader b2 = Hdr(b1.GetHash(), t0 + 1200, 2);
  ::CBlockIndex* p1 = bm1.AddToBlockIndex(b1);
  ::CBlockIndex* p2 = bm1.AddToBlockIndex(b2);
  BOOST_REQUIRE_MESSAGE(p1 && p2, "source: two blocks added");
  bm1.SetActiveTip(*p2);
  const uint256 gen_hash = g.GetHash();
  const uint256 tip_hash = b2.GetHash();
  const arith_uint256 src_tipwork = p2->nChainWork;

  Persist(db, bm1.LookupBlockIndex(gen_hash));
  Persist(db, p1);
  Persist(db, p2);

  chainstate::BlockManager bm2;
  BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm2, gen_hash), "rebuild from substrate -> true");

  ::CBlockIndex* rt = bm2.GetTip();
  BOOST_CHECK_MESSAGE(rt && rt->GetBlockHash() == tip_hash, "rebuilt tip == committed tip hash");
  BOOST_CHECK_MESSAGE(rt && rt->nHeight == 2, "rebuilt tip at height 2");
  BOOST_CHECK_MESSAGE(rt && rt->nChainWork == src_tipwork, "rebuilt chainwork matches source (recomputed)");
  BOOST_CHECK_MESSAGE(bm2.GetBlockCount() == 3, "rebuilt index has 3 nodes (genesis + 2)");

  ::CBlockIndex* r1 = bm2.LookupBlockIndex(b1.GetHash());
  BOOST_CHECK_MESSAGE(r1 && r1->nFile == 1 && r1->nDataPos == 101u, "block 1 body location restored (nFile/nDataPos)");
  BOOST_CHECK_MESSAGE(r1 && (r1->nStatus & BLOCK_HAVE_DATA) && (r1->nStatus & BLOCK_VALID_MASK) >= BLOCK_VALID_TREE,
                      "block 1 status restored (HAVE_DATA + VALID_TREE)");
  ::CBlockIndex* rg = bm2.LookupBlockIndex(gen_hash);
  BOOST_CHECK_MESSAGE(rg && rg->pprev == nullptr && rg->nHeight == 0, "rebuilt genesis: no parent, height 0");
  BOOST_CHECK_MESSAGE(r1 && r1->pprev == rg, "rebuilt block 1 links to genesis");
  BOOST_CHECK_MESSAGE(rt && r1 && rt->pprev == r1, "rebuilt tip links to block 1");
  for (const uint256& hh : {gen_hash, b1.GetHash(), tip_hash}) {
    const ::CBlockIndex* src = bm1.LookupBlockIndex(hh);
    const ::CBlockIndex* dst = bm2.LookupBlockIndex(hh);
    BOOST_REQUIRE(src && dst);
    BOOST_CHECK_EQUAL(dst->nHeight, src->nHeight);
    BOOST_CHECK_EQUAL(dst->nFile, 1);
    BOOST_CHECK_EQUAL(dst->nDataPos, 100u + static_cast<unsigned>(src->nHeight));
    BOOST_CHECK_EQUAL(dst->nStatus, static_cast<uint32_t>(BLOCK_VALID_TREE | BLOCK_HAVE_DATA));
    BOOST_CHECK_MESSAGE(dst->nChainWork == src->nChainWork, "chainwork matches at height " << src->nHeight);
    BOOST_CHECK_MESSAGE(dst->stateRoot == src->stateRoot, "state root matches at height " << src->nHeight);
  }

  sfs::remove_all(tmp / "blockdb2");
  storage::BlockDB empty(tmp / "blockdb2", false, true);
  chainstate::BlockManager bm3;
  BOOST_CHECK_MESSAGE(!chainstate::RebuildBlockTreeFromSubstrate(empty, bm3, gen_hash),
                      "no tip pointer -> false (fresh datadir)");

  {
    db.TestSetIteratorReadFail(true);
    chainstate::BlockManager bm4;
    BOOST_CHECK_MESSAGE(
        !chainstate::RebuildBlockTreeFromSubstrate(db, bm4, gen_hash),
        "an incomplete index enumeration must REFUSE the rebuild (halt), not accept a possibly-partial tree");
    db.TestSetIteratorReadFail(false);
    chainstate::BlockManager bm5;
    BOOST_CHECK_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm5, gen_hash),
                        "with a healthy iterator the same substrate rebuilds");
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(an_uncommitted_orphan_record_is_ignored_by_the_rebuild) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-ab4-orphan";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  storage::BlockDB db(tmp / "blockdb", false, true);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE_MESSAGE(bm1.Initialize(g), "source: BlockManager init from genesis");
  const ::CBlockHeader b1 = Hdr(g.GetHash(), t0 + 600, 1);
  const ::CBlockHeader b2 = Hdr(b1.GetHash(), t0 + 1200, 2);
  ::CBlockIndex* p1 = bm1.AddToBlockIndex(b1);
  ::CBlockIndex* p2 = bm1.AddToBlockIndex(b2);
  BOOST_REQUIRE(p1 && p2);
  bm1.SetActiveTip(*p2);
  const uint256 gen_hash = g.GetHash();
  const uint256 tip_hash = b2.GetHash();

  Persist(db, bm1.LookupBlockIndex(gen_hash));
  Persist(db, p1);
  Persist(db, p2);

  const ::CBlockHeader orphan = Hdr(b2.GetHash(), t0 + 1800, 3);
  const uint256 orphan_hash = orphan.GetHash();
  const std::vector<uint8_t> journal(32, 0xAB);
  db.WriteJournal(3, std::span<const uint8_t>(orphan_hash.begin(), 32), journal);

  std::vector<uint8_t> readback;
  BOOST_REQUIRE_MESSAGE(db.ReadJournal(3, std::span<const uint8_t>(orphan_hash.begin(), 32), readback),
                        "fixture: the orphan journal record must be readable, or this test is vacuous");
  BOOST_REQUIRE_MESSAGE(readback == journal, "fixture: the orphan record round-trips");

  chainstate::BlockManager bm2;
  BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm2, gen_hash),
                        "rebuild from substrate must still succeed with an orphan record present");

  BOOST_CHECK_MESSAGE(bm2.LookupBlockIndex(orphan_hash) == nullptr,
                      "an uncommitted orphan record must NOT produce a block-index node");
  BOOST_CHECK_MESSAGE(bm2.GetBlockCount() == 3,
                      "the rebuilt index still has exactly 3 nodes (genesis + 2); the orphan is inert");
  ::CBlockIndex* rt = bm2.GetTip();
  BOOST_CHECK_MESSAGE(rt && rt->GetBlockHash() == tip_hash && rt->nHeight == 2,
                      "and the rebuilt tip is the committed tip, not the orphan's parent-relative height 3");
}

BOOST_AUTO_TEST_CASE(failed_block_reload_rejects_entry_that_does_not_hash_to_its_key) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-l9-failedbind";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  storage::BlockDB db(tmp / "blockdb", false, true);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const ::CBlockHeader b1 = Hdr(g.GetHash(), t0 + 600, 1);
  ::CBlockIndex* p1 = bm1.AddToBlockIndex(b1);
  BOOST_REQUIRE(p1);
  bm1.SetActiveTip(*p1);
  const uint256 gen_hash = g.GetHash();
  Persist(db, bm1.LookupBlockIndex(gen_hash));
  Persist(db, p1);

  const ::CBlockHeader f = Hdr(g.GetHash(), t0 + 700, 5);
  const ::CBlockHeader y = Hdr(g.GetHash(), t0 + 800, 9);
  ::CBlockIndex* pf = bm1.AddToBlockIndex(f);
  ::CBlockIndex* py = bm1.AddToBlockIndex(y);
  BOOST_REQUIRE(pf && py);
  pf->nStatus = BLOCK_FAILED_VALID | BLOCK_HAVE_DATA;
  py->nStatus = BLOCK_FAILED_VALID | BLOCK_HAVE_DATA;
  py->nFile = 1;
  py->nDataPos = 300u;
  BOOST_REQUIRE_MESSAGE(f.GetHash() != y.GetHash(), "fixture: F and Y are different blocks");

  const uint256 fh = f.GetHash();
  db.AddFailedMark(std::span<const uint8_t>(fh.begin(), 32));
  {
    const auto wrong_entry = EncodeDiskIndex(*py);
    specie::storage::TipPointer tip;
    tip.height = 1;
    const uint256 th = b1.GetHash();
    std::memcpy(tip.hash.data(), th.begin(), 32);
    std::memcpy(tip.root.data(), p1->stateRoot.begin(), 48);
    db.CommitConnect(std::span<const uint8_t>(fh.begin(), 32), wrong_entry, tip);
  }

  chainstate::BlockManager bm2;
  BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm2, gen_hash), "active chain rebuilds");
  chainstate::ReloadFailedBlocks(db, bm2);

  BOOST_CHECK_MESSAGE(
      bm2.LookupBlockIndex(y.GetHash()) == nullptr,
      "a record that does not hash to its key must NOT be loaded: doing so stamps BLOCK_FAILED_VALID on an "
      "unrelated block (permanently unconnectable) while the block that actually failed goes unmarked");
  BOOST_CHECK_MESSAGE(bm2.LookupBlockIndex(f.GetHash()) == nullptr,
                      "and the mismatched entry must not be loaded under the failed block's identity either");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(an_off_main_failed_fork_and_its_clean_descendant_reload_failed_across_a_reopen) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-h3-offmain-failed";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  const sfs::path dbdir = tmp / "blockdb";

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();

  const ::CBlockHeader a1 = Hdr(gen_hash, t0 + 600, 1);
  const ::CBlockHeader b1 = Hdr(gen_hash, t0 + 600, 5);
  const ::CBlockHeader b2 = Hdr(b1.GetHash(), t0 + 1200, 6);
  const ::CBlockHeader b3 = Hdr(b2.GetHash(), t0 + 1800, 7);
  ::CBlockIndex* pa1 = bm1.AddToBlockIndex(a1);
  ::CBlockIndex* pb1 = bm1.AddToBlockIndex(b1);
  ::CBlockIndex* pb2 = bm1.AddToBlockIndex(b2);
  ::CBlockIndex* pb3 = bm1.AddToBlockIndex(b3);
  BOOST_REQUIRE(pa1 && pb1 && pb2 && pb3);

  {
    storage::BlockDB db(dbdir, false, true);
    Persist(db, bm1.LookupBlockIndex(gen_hash));
    Persist(db, pa1);
    PersistOffMain(db, pb1, false);
    PersistOffMain(db, pb2, true);
    PersistOffMain(db, pb3, false);
  }

  storage::BlockDB db2(dbdir, false, false);
  chainstate::BlockManager bm2;
  BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db2, bm2, gen_hash), "full-tree rebuild -> true");

  ::CBlockIndex* rt = bm2.GetTip();
  BOOST_CHECK_MESSAGE(rt && rt->GetBlockHash() == a1.GetHash(), "committed tip is still A1");

  ::CBlockIndex* rb1 = bm2.LookupBlockIndex(b1.GetHash());
  ::CBlockIndex* rb2 = bm2.LookupBlockIndex(b2.GetHash());
  ::CBlockIndex* rb3 = bm2.LookupBlockIndex(b3.GetHash());
  BOOST_REQUIRE_MESSAGE(rb1 && rb2 && rb3, "the whole off-main fork materialized (old tip-walk dropped it)");
  BOOST_CHECK_MESSAGE(!(rb1->nStatus & BLOCK_FAILED_VALID), "is NOT failed");
  BOOST_CHECK_MESSAGE(
      rb2->nStatus & BLOCK_FAILED_VALID,
      "the FAILED root whose parent is off the committed walk reloads FAILED (old code dropped its mark)");
  BOOST_CHECK_MESSAGE(
      rb3->nStatus & BLOCK_FAILED_VALID,
      "#6: the clean descendant is re-failed by propagation from its failed ancestor (subtree FAILED_VALID)");
  BOOST_CHECK_MESSAGE(rb2->pprev == rb1 && rb3->pprev == rb2, "off-main parent links reconstructed");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(a_valid_heavier_off_main_branch_is_materialized_on_restart) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-h1-offmain-valid";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  const sfs::path dbdir = tmp / "blockdb";

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();

  const ::CBlockHeader a1 = Hdr(gen_hash, t0 + 600, 1);
  const ::CBlockHeader b1 = Hdr(gen_hash, t0 + 700, 11);
  const ::CBlockHeader b2 = Hdr(b1.GetHash(), t0 + 1300, 12);
  const ::CBlockHeader b3 = Hdr(b2.GetHash(), t0 + 1900, 13);
  ::CBlockIndex* pa1 = bm1.AddToBlockIndex(a1);
  ::CBlockIndex* pb1 = bm1.AddToBlockIndex(b1);
  ::CBlockIndex* pb2 = bm1.AddToBlockIndex(b2);
  ::CBlockIndex* pb3 = bm1.AddToBlockIndex(b3);
  BOOST_REQUIRE(pa1 && pb1 && pb2 && pb3);
  const arith_uint256 b3_work = pb3->nChainWork;
  BOOST_REQUIRE_MESSAGE(b3_work > pa1->nChainWork, "fixture: the off-main B branch is genuinely heavier than A1");

  {
    storage::BlockDB db(dbdir, false, true);
    Persist(db, bm1.LookupBlockIndex(gen_hash));
    Persist(db, pa1);
    PersistOffMain(db, pb1, false);
    PersistOffMain(db, pb2, false);
    PersistOffMain(db, pb3, false);
  }

  storage::BlockDB db2(dbdir, false, false);
  chainstate::BlockManager bm2;
  BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db2, bm2, gen_hash), "full-tree rebuild -> true");

  BOOST_CHECK_MESSAGE(
      bm2.GetTip() && bm2.GetTip()->GetBlockHash() == a1.GetHash(),
      "active tip stays the committed A1 (re-adoption is the caller's ActivateBestChain, not this function)");
  ::CBlockIndex* rb3 = bm2.LookupBlockIndex(b3.GetHash());
  BOOST_REQUIRE_MESSAGE(rb3, "the heavier valid off-main tip is materialized (old tip-walk dropped it)");
  BOOST_CHECK_MESSAGE(rb3->nChainWork == b3_work, "off-main chainwork recomputed correctly");
  BOOST_CHECK_MESSAGE(!(rb3->nStatus & BLOCK_FAILED_VALID), "the off-main branch is valid → candidate-eligible");
  BOOST_CHECK_MESSAGE(
      rb3->nChainWork > bm2.GetTip()->nChainWork,
      "the materialized off-main leaf outweighs the committed tip → ActivateBestChain will re-adopt it");
  BOOST_CHECK_MESSAGE(rb3->pprev && rb3->pprev->GetBlockHash() == b2.GetHash(), "off-main parent links intact");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(inconsistent_tip_pointer_is_refused) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-s7-tipbind";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  const sfs::path dbdir = tmp / "blockdb";

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();
  const ::CBlockHeader a1 = Hdr(gen_hash, t0 + 600, 1);
  ::CBlockIndex* pa1 = bm1.AddToBlockIndex(a1);
  BOOST_REQUIRE(pa1);

  {
    storage::BlockDB db(dbdir, false, true);
    Persist(db, bm1.LookupBlockIndex(gen_hash));
    pa1->nStatus = BLOCK_VALID_TREE | BLOCK_HAVE_DATA;
    pa1->nFile = 1;
    pa1->nDataPos = 101;
    const auto entry = EncodeDiskIndex(*pa1);
    const uint256 h = pa1->GetBlockHash();
    storage::TipPointer tip;
    tip.height = static_cast<uint64_t>(pa1->nHeight);
    std::memcpy(tip.hash.data(), h.begin(), 32);
    const uint384 wrong = FillU384(0xEE);
    std::memcpy(tip.root.data(), wrong.begin(), 48);
    db.CommitConnect(std::span<const uint8_t>(h.begin(), 32), entry, tip);
  }

  storage::BlockDB db2(dbdir, false, false);
  chainstate::BlockManager bm2;
  BOOST_CHECK_MESSAGE(
      !chainstate::RebuildBlockTreeFromSubstrate(db2, bm2, gen_hash),
      "a tip pointer whose root != block.stateRoot is REFUSED (caller demands -reindex, not a silent adopt)");
  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(tip_naming_a_block_absent_from_the_index_is_refused) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-d6b1-tip-no-index";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();
  const ::CBlockHeader a1 = Hdr(gen_hash, t0 + 600, 1);
  ::CBlockIndex* pa1 = bm1.AddToBlockIndex(a1);
  BOOST_REQUIRE(pa1);

  storage::BlockDB db(tmp / "blockdb", false, true);
  Persist(db, bm1.LookupBlockIndex(gen_hash));

  storage::TipPointer tipB;
  tipB.height = 1;
  std::memcpy(tipB.hash.data(), a1.GetHash().begin(), 32);
  std::memcpy(tipB.root.data(), a1.stateRoot.begin(), 48);
  db.CommitTip(tipB);

  {
    chainstate::BlockManager bm2;
    BOOST_CHECK_MESSAGE(
        !chainstate::RebuildBlockTreeFromSubstrate(db, bm2, gen_hash),
        "a committed tip naming a block with NO index entry (tip-first-split crash residue) must REFUSE startup");
  }

  pa1->nStatus = BLOCK_VALID_TREE | BLOCK_HAVE_DATA;
  pa1->nFile = 1;
  pa1->nDataPos = 101u;
  db.WriteIndexSync(std::span<const uint8_t>(a1.GetHash().begin(), 32), EncodeDiskIndex(*pa1));
  {
    chainstate::BlockManager bm3;
    BOOST_CHECK_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm3, gen_hash),
                        "with A1's index entry present the committed tip is reachable and the rebuild succeeds");
  }
  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(reconsider_window_stale_failed_mark_does_not_refail_a_cleared_block) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-d6-reconsider-window";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  storage::BlockDB db(tmp / "blockdb", false, true);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();
  Persist(db, bm1.LookupBlockIndex(gen_hash));

  const ::CBlockHeader a = Hdr(gen_hash, t0 + 600, 5);
  ::CBlockIndex* pa = bm1.AddToBlockIndex(a);
  BOOST_REQUIRE(pa);
  pa->nStatus = BLOCK_VALID_TREE | BLOCK_HAVE_DATA | BLOCK_FAILED_VALID;
  pa->nFile = 1;
  pa->nDataPos = 205u;
  const uint256 ah = a.GetHash();
  db.MarkFailedAtomic(std::span<const uint8_t>(ah.begin(), 32), EncodeDiskIndex(*pa));

  pa->nStatus &= ~static_cast<uint32_t>(BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD);
  db.WriteIndexSync(std::span<const uint8_t>(ah.begin(), 32), EncodeDiskIndex(*pa));
  {
    std::vector<std::array<uint8_t, 32>> marks;
    bool complete = true;
    db.ReadFailedMarks(marks, &complete);
    BOOST_REQUIRE_MESSAGE(complete && marks.size() == 1, "fixture: the stale 'F' mark is present in the window");
  }

  chainstate::BlockManager bm2;
  BOOST_REQUIRE(chainstate::RebuildBlockTreeFromSubstrate(db, bm2, gen_hash));
  chainstate::ReloadFailedBlocks(db, bm2);

  ::CBlockIndex* ra = bm2.LookupBlockIndex(a.GetHash());
  BOOST_REQUIRE_MESSAGE(ra, "the reconsidered fork block is materialized (reachable from genesis)");
  BOOST_CHECK_MESSAGE(
      !(ra->nStatus & BLOCK_FAILED_VALID),
      "a stale 'F' mark left by a crash in OnReconsiderBlock's two-write window must NOT re-fail a block whose "
      "index entry was already cleared — recovery derives failed-ness from the persisted status, not the mark");
  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(tip_pointer_with_wrong_height_or_last_root_byte_is_refused) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-tipbind-height-root";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  chainstate::BlockManager bm1;
  const uint32_t t0 = 1700000000u;
  const ::CBlockHeader g = Hdr(uint256(), t0, 0);
  BOOST_REQUIRE(bm1.Initialize(g));
  const uint256 gen_hash = g.GetHash();
  const ::CBlockHeader a1 = Hdr(gen_hash, t0 + 600, 1);
  ::CBlockIndex* pa1 = bm1.AddToBlockIndex(a1);
  BOOST_REQUIRE(pa1);

  storage::BlockDB db(tmp / "blockdb", false, true);
  Persist(db, bm1.LookupBlockIndex(gen_hash));
  Persist(db, pa1);
  {
    chainstate::BlockManager ok;
    BOOST_REQUIRE_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, ok, gen_hash),
                          "control: the consistent tip pointer rebuilds");
  }

  storage::TipPointer good;
  BOOST_REQUIRE(db.ReadTip(good));
  BOOST_REQUIRE_EQUAL(good.height, 1u);

  storage::TipPointer bad_height = good;
  bad_height.height = 2;
  db.CommitTip(bad_height);
  {
    chainstate::BlockManager bm;
    BOOST_CHECK_MESSAGE(!chainstate::RebuildBlockTreeFromSubstrate(db, bm, gen_hash),
                        "a tip pointer whose height disagrees with the named block is refused");
  }

  storage::TipPointer bad_root = good;
  bad_root.root[47] ^= 0x01;
  db.CommitTip(bad_root);
  {
    chainstate::BlockManager bm;
    BOOST_CHECK_MESSAGE(!chainstate::RebuildBlockTreeFromSubstrate(db, bm, gen_hash),
                        "a tip pointer whose root differs only in its last byte is refused");
  }

  db.CommitTip(good);
  {
    chainstate::BlockManager bm;
    BOOST_CHECK_MESSAGE(chainstate::RebuildBlockTreeFromSubstrate(db, bm, gen_hash),
                        "restoring the consistent tip pointer rebuilds again");
  }
  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
