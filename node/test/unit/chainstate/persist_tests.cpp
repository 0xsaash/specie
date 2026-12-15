// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a block index entry (header, roots, file position, validity status) persists losslessly
// through the block database.
// Covers full field survival of one encoded entry, durable reopen of a multi-entry chain, rejection
// of truncated or garbage input, in-place update, a failed subtree surviving reload, and the rule
// that the body location (file and data position) is stored only when the entry has its data.
// Each case uses its own temporary directory, so cases are independent of order and working directory.

#include <chain.h>
#include "chainstate/disk_index_codec.hpp"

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
uint256 FillU256(uint8_t seed) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(seed + i);
  return w;
}
uint384 FillU384(uint8_t seed) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(seed + i);
  return w;
}

struct Entry {
  std::vector<uint8_t> bytes;
  uint256 hash;
};

Entry MakeEntry(uint8_t seed, int height, uint32_t status, int nFile, unsigned nDataPos) {
  CBlockHeader h;
  h.nVersion = 7;
  h.hashPrevBlock = FillU256(seed);
  h.payloadRoot = FillU256(seed + 1);
  h.nTime = 1700001234u + seed;
  h.nBits = 0x1d00ffffu;
  h.nNonce = 0xdeadbeefu;
  h.stateRoot = FillU384(seed + 2);
  h.rulesVersion = 1;
  h.extraNonce = 0x0102030405060708ull;
  h.ringRoot = FillU384(seed + 5);
  h.executionRoot = FillU384(seed + 6);

  CBlockIndex parent;
  uint256 ph = h.hashPrevBlock;
  parent.phashBlock = &ph;
  CBlockIndex idx(h);
  idx.pprev = &parent;
  uint256 bh = h.GetHash();
  idx.phashBlock = &bh;
  idx.nHeight = height;
  idx.nStatus = status;
  idx.nFile = nFile;
  idx.nDataPos = nDataPos;
  idx.nChainWork = arith_uint256(0x9abc + seed);
  return {EncodeDiskIndex(idx), bh};
}
auto KeySpan(const uint256& h) {
  return std::span<const uint8_t>(h.begin(), 32);
}
}

BOOST_AUTO_TEST_SUITE(persist)

BOOST_AUTO_TEST_CASE(full_field_survival) {
  CBlockHeader h;
  h.nVersion = 7;
  h.hashPrevBlock = FillU256(0x11);
  h.payloadRoot = FillU256(0x22);
  h.nTime = 1700001234u;
  h.nBits = 0x1d00ffffu;
  h.nNonce = 0xdeadbeefu;
  h.stateRoot = FillU384(0x33);
  h.rulesVersion = 1;
  h.extraNonce = 0x0102030405060708ull;
  h.ringRoot = FillU384(0x38);
  h.executionRoot = FillU384(0x3d);
  h.bridgeRoot = FillU384(0x42);
  h.baseFee = 0x1234567890abcdefull;
  CBlockIndex parent;
  uint256 ph = h.hashPrevBlock;
  parent.phashBlock = &ph;
  CBlockIndex idx(h);
  idx.pprev = &parent;
  const uint256 bh = h.GetHash();
  idx.phashBlock = &bh;
  idx.nHeight = 5;
  idx.nStatus = BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA;
  idx.nFile = 3;
  idx.nDataPos = 1234567u;
  idx.nChainWork = arith_uint256(0x9abc);

  const auto entry = EncodeDiskIndex(idx);
  BOOST_CHECK_MESSAGE(!entry.empty(), "EncodeDiskIndex -> non-empty entry");
  CDiskBlockIndex back;
  BOOST_REQUIRE_MESSAGE(DecodeDiskIndex(entry, back), "DecodeDiskIndex succeeds");
  BOOST_CHECK_MESSAGE(back.payloadRoot == idx.payloadRoot && back.stateRoot == idx.stateRoot &&
                          back.rulesVersion == idx.rulesVersion && back.extraNonce == idx.extraNonce &&
                          back.nVersion == idx.nVersion && back.nTime == idx.nTime && back.nBits == idx.nBits &&
                          back.nNonce == idx.nNonce,
                      "292-header view + roots + rules/extra survive");
  BOOST_CHECK_MESSAGE(back.ringRoot == idx.ringRoot && back.executionRoot == idx.executionRoot,
                      "v9 ringRoot + executionRoot survive the disk round-trip");
  BOOST_CHECK_MESSAGE(back.bridgeRoot == idx.bridgeRoot && back.baseFee == idx.baseFee,
                      "v1.1 bridgeRoot + baseFee survive the disk round-trip");
  BOOST_CHECK_MESSAGE(back.nHeight == idx.nHeight && back.nStatus == idx.nStatus && back.nFile == idx.nFile &&
                          back.nDataPos == idx.nDataPos,
                      "height + validity ladder + body location survive");
  BOOST_CHECK_MESSAGE(back.hashPrev == ph, "parent linkage (hashPrev) survives");
  BOOST_CHECK_MESSAGE(back.ConstructBlockHash() == bh, "reloaded entry ConstructBlockHash() == proven hash");
}

BOOST_AUTO_TEST_CASE(durable_reopen) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-persist-durable";
  sfs::remove_all(dir);
  const Entry e1 = MakeEntry(0x10, 5, BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA, 3, 1234567u);
  const Entry e2 = MakeEntry(0x20, 6, BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA, 3, 2222222u);
  const Entry e3 = MakeEntry(0x30, 7, BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA, 4, 7u);
  {
    storage::BlockDB db(dir, false, true);
    storage::TipPointer tip;
    tip.height = 7;
    std::memcpy(tip.hash.data(), e3.hash.begin(), 32);
    std::memcpy(tip.root.data(), FillU256(0x30 + 2).begin(), 32);
    db.CommitConnect(KeySpan(e1.hash), e1.bytes, storage::TipPointer{5});
    db.CommitConnect(KeySpan(e2.hash), e2.bytes, storage::TipPointer{6});
    db.CommitConnect(KeySpan(e3.hash), e3.bytes, tip);
  }
  {
    storage::BlockDB db(dir, false, false);
    std::vector<uint8_t> rb;
    BOOST_CHECK_MESSAGE(db.ReadIndex(KeySpan(e1.hash), rb) && rb == e1.bytes, "entry 1 survives reopen");
    BOOST_CHECK_MESSAGE(db.ReadIndex(KeySpan(e2.hash), rb) && rb == e2.bytes, "entry 2 survives reopen");
    BOOST_CHECK_MESSAGE(db.ReadIndex(KeySpan(e3.hash), rb) && rb == e3.bytes, "entry 3 survives reopen");
    storage::TipPointer rt;
    BOOST_CHECK_MESSAGE(db.ReadTip(rt) && rt.height == 7 && std::memcmp(rt.hash.data(), e3.hash.begin(), 32) == 0,
                        "tip pointer (height 7, e3) survives reopen");
    BOOST_CHECK_MESSAGE(std::memcmp(rt.root.data(), FillU256(0x30 + 2).begin(), 32) == 0,
                        "tip pointer state root survives reopen");
    CDiskBlockIndex back;
    BOOST_CHECK_MESSAGE(db.ReadIndex(KeySpan(e2.hash), rb) && DecodeDiskIndex(rb, back) &&
                            back.ConstructBlockHash() == e2.hash,
                        "reloaded entry 2 reconstructs its block hash (the rebuild path)");
    std::vector<uint8_t> miss;
    BOOST_CHECK_MESSAGE(!db.ReadIndex(KeySpan(FillU256(0xee)), miss), "unknown hash -> ReadIndex false");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(decode_robustness) {
  const Entry e1 = MakeEntry(0x10, 5, BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA, 3, 1234567u);
  CDiskBlockIndex back;
  std::vector<uint8_t> truncated(e1.bytes.begin(), e1.bytes.begin() + e1.bytes.size() / 2);
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(truncated, back), "truncated entry -> decode fails (no crash)");
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(std::vector<uint8_t>{}, back), "empty entry -> decode fails");
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(std::vector<uint8_t>(8, 0xff), back), "garbage bytes -> decode fails");

  BOOST_CHECK_MESSAGE(DecodeDiskIndex(e1.bytes, back), "the clean entry still decodes");
  std::vector<uint8_t> with_tail = e1.bytes;
  with_tail.push_back(0x00);
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(with_tail, back),
                      "entry + one trailing byte -> decode fails (no silent accept)");
  with_tail = e1.bytes;
  with_tail.insert(with_tail.end(), 16, 0xab);
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(with_tail, back), "entry + 16 trailing bytes -> decode fails");

  with_tail = e1.bytes;
  with_tail.insert(with_tail.end(), 32, 0xcd);
  BOOST_CHECK_MESSAGE(!DecodeDiskIndex(with_tail, back),
                      "entry + 32 trailing bytes (legacy mmrRoot width) -> decode fails");
}

BOOST_AUTO_TEST_CASE(in_place_update) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-persist-update";
  sfs::remove_all(dir);
  const Entry e1 = MakeEntry(0x10, 5, BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA, 3, 1234567u);
  const Entry e1_fail = MakeEntry(0x10, 5, BLOCK_FAILED_VALID | BLOCK_HAVE_DATA, 3, 1234567u);
  BOOST_CHECK_MESSAGE(e1_fail.hash == e1.hash, "same block, different status -> same key");
  storage::BlockDB db(dir, false, true);
  db.CommitConnect(KeySpan(e1.hash), e1.bytes, storage::TipPointer{5});
  db.CommitConnect(KeySpan(e1_fail.hash), e1_fail.bytes, storage::TipPointer{5});
  std::vector<uint8_t> rb;
  CDiskBlockIndex back;
  BOOST_CHECK_MESSAGE(db.ReadIndex(KeySpan(e1.hash), rb) && DecodeDiskIndex(rb, back) &&
                          back.nStatus == (BLOCK_FAILED_VALID | BLOCK_HAVE_DATA),
                      "the updated status (BLOCK_FAILED_VALID) is read back");
  BOOST_CHECK_MESSAGE(rb == e1_fail.bytes, "the stored entry is exactly the second write");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_subtree_survives_reload) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-persist-failsub";
  sfs::remove_all(dir);
  const Entry gp = MakeEntry(0x47, 5, BLOCK_FAILED_VALID | BLOCK_HAVE_DATA, 3, 10u);
  const Entry p = MakeEntry(0x48, 6, BLOCK_FAILED_VALID | BLOCK_HAVE_DATA, 3, 20u);
  const Entry c = MakeEntry(0x49, 7, BLOCK_FAILED_VALID | BLOCK_HAVE_DATA, 3, 30u);
  {
    storage::BlockDB db(dir, false, true);
    db.CommitConnect(KeySpan(gp.hash), gp.bytes, storage::TipPointer{5});
    db.CommitConnect(KeySpan(p.hash), p.bytes, storage::TipPointer{6});
    db.CommitConnect(KeySpan(c.hash), c.bytes, storage::TipPointer{7});
  }
  storage::BlockDB db(dir, false, false);
  bool all_failed = true;
  for (const Entry* e : {&gp, &p, &c}) {
    std::vector<uint8_t> rb;
    CDiskBlockIndex back;
    if (!(db.ReadIndex(KeySpan(e->hash), rb) && DecodeDiskIndex(rb, back) && (back.nStatus & BLOCK_FAILED_VALID)))
      all_failed = false;
  }
  BOOST_CHECK_MESSAGE(all_failed, "every block of the failed subtree reads back BLOCK_FAILED_VALID after reload");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(conditional_serialize_contract) {
  const Entry hdr_only = MakeEntry(0x40, 9, BLOCK_VALID_TREE, 5, 99u);
  CDiskBlockIndex back;
  BOOST_REQUIRE_MESSAGE(DecodeDiskIndex(hdr_only.bytes, back), "header-only entry decodes");
  BOOST_CHECK_MESSAGE(!(back.nStatus & BLOCK_HAVE_DATA) && back.nHeight == 9,
                      "status + height round-trip (no HAVE_DATA)");
  BOOST_CHECK_MESSAGE(back.nFile != 5, "nFile NOT persisted without HAVE_DATA (conditional-serialize contract)");
  BOOST_CHECK_MESSAGE(back.nDataPos != 99u, "nDataPos NOT persisted without HAVE_DATA");
  const Entry with_data = MakeEntry(0x40, 9, BLOCK_VALID_TREE | BLOCK_HAVE_DATA, 5, 99u);
  BOOST_CHECK_MESSAGE(with_data.bytes.size() > hdr_only.bytes.size(),
                      "the HAVE_DATA entry carries the extra location fields");
  CDiskBlockIndex back2;
  BOOST_REQUIRE(DecodeDiskIndex(with_data.bytes, back2));
  BOOST_CHECK_EQUAL(back2.nFile, 5);
  BOOST_CHECK_EQUAL(back2.nDataPos, 99u);
}

BOOST_AUTO_TEST_SUITE_END()
