// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for BodyStore: block bodies persist in rotating blk?????.dat files and are read back by
// FlatFilePos (file number, data position), the position-addressable at-rest body store.
// Covers the file-rotation boundary, durable read-back across reopen, rejection of corrupt bodies
// (trailing hash), oversize frames, torn-tail recovery, refusal to truncate committed bodies, and
// failure reporting on sync or stat faults. Each case uses its own temp directory.

#include "chainstate/body_store.hpp"
#include "chainstate/recovery.hpp"
#include "chainstate/disk_index_codec.hpp"
#include <chain.h>
#include <storage/block_db.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <span>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

using specie::chainstate::BodyStore;
namespace sfs = std::filesystem;

namespace {
std::vector<uint8_t> Body(uint8_t fill, size_t n) {
  std::vector<uint8_t> b(n);
  for (size_t i = 0; i < n; ++i)
    b[i] = static_cast<uint8_t>(fill + (i & 0x1f));
  return b;
}

void InjectTornFrame(const sfs::path& file, uint64_t off, uint32_t claimed, size_t present) {
  uint8_t hdr[8];
  for (int i = 0; i < 4; ++i)
    hdr[i] = static_cast<uint8_t>((BodyStore::MAGIC >> (8 * i)) & 0xff);
  for (int i = 0; i < 4; ++i)
    hdr[4 + i] = static_cast<uint8_t>((claimed >> (8 * i)) & 0xff);
  std::vector<uint8_t> frag(present, 0xCC);
  int fd = ::open(file.c_str(), O_WRONLY);
  ::pwrite(fd, hdr, sizeof hdr, static_cast<off_t>(off));
  if (present)
    ::pwrite(fd, frag.data(), frag.size(), static_cast<off_t>(off + sizeof hdr));
  ::fsync(fd);
  ::close(fd);
}

void InjectSubHeaderTail(const sfs::path& file, uint64_t off, size_t present) {
  int fd = ::open(file.c_str(), O_WRONLY);
  (void)!::ftruncate(fd, static_cast<off_t>(off));
  uint8_t frag[8] = {0};
  for (int i = 0; i < 4; ++i)
    frag[i] = static_cast<uint8_t>((BodyStore::MAGIC >> (8 * i)) & 0xff);
  ::pwrite(fd, frag, present, static_cast<off_t>(off));
  ::fsync(fd);
  ::close(fd);
}

std::vector<uint8_t> ReadFileBytes(const sfs::path& p) {
  std::vector<uint8_t> b;
  std::error_code ec;
  const auto n = sfs::file_size(p, ec);
  if (ec)
    return b;
  b.resize(static_cast<size_t>(n));
  int fd = ::open(p.c_str(), O_RDONLY);
  if (fd < 0) {
    b.clear();
    return b;
  }
  const ssize_t r = ::pread(fd, b.data(), b.size(), 0);
  ::close(fd);
  if (r != static_cast<ssize_t>(b.size()))
    b.clear();
  return b;
}

uint256 FillU256b(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 FillU384b(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}

void CommitHaveData(specie::storage::BlockDB& db, uint8_t seed, int height, int nFile, unsigned nDataPos) {
  CBlockHeader h;
  h.nVersion = 7;
  h.hashPrevBlock = FillU256b(seed);
  h.payloadRoot = FillU256b(seed + 1);
  h.nTime = 1700000000u + seed;
  h.nBits = 0x1d00ffffu;
  h.nNonce = 0x1234u + seed;
  h.stateRoot = FillU384b(seed + 2);
  h.rulesVersion = 1;
  h.extraNonce = 0x0102030405060708ull;
  h.ringRoot = FillU384b(seed + 5);
  h.executionRoot = FillU384b(seed + 6);
  h.bridgeRoot = FillU384b(seed + 7);
  h.baseFee = 0x100u + seed;
  CBlockIndex parent;
  uint256 ph = h.hashPrevBlock;
  parent.phashBlock = &ph;
  CBlockIndex idx(h);
  idx.pprev = &parent;
  const uint256 bh = h.GetHash();
  idx.phashBlock = &bh;
  idx.nHeight = height;
  idx.nStatus = BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA;
  idx.nFile = nFile;
  idx.nDataPos = nDataPos;
  idx.nChainWork = arith_uint256(0x100 + seed);
  const auto entry = EncodeDiskIndex(idx);
  db.CommitConnect(std::span<const uint8_t>(bh.begin(), 32),
                   entry,
                   specie::storage::TipPointer{static_cast<uint64_t>(height)});
}
}

BOOST_AUTO_TEST_SUITE(body_store)

BOOST_AUTO_TEST_CASE(rotation_and_positions) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-rot";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  const std::vector<std::vector<uint8_t>> bodies = {Body(0xA0, 3000), Body(0xB0, 3000), Body(0xC0, 3000)};
  std::vector<FlatFilePos> pos;
  {
    BodyStore store(blocks, 8192, 4096);
    for (const auto& b : bodies)
      pos.push_back(store.WriteBody(b));
  }
  BOOST_CHECK_MESSAGE(!pos[0].IsNull() && !pos[1].IsNull() && !pos[2].IsNull(), "3 bodies -> non-null FlatFilePos");
  BOOST_CHECK_MESSAGE(pos[0].nFile == 0 && pos[0].nPos == 0, "body0 at (file 0, pos 0)");
  BOOST_CHECK_MESSAGE(pos[1].nFile == 0 && pos[1].nPos == 3040, "body1 at (file 0, pos 3040) — packed");
  BOOST_CHECK_MESSAGE(pos[2].nFile == 1 && pos[2].nPos == 0, "body2 rolled to (file 1, pos 0) at the boundary");
  BOOST_CHECK_MESSAGE(sfs::exists(blocks / "blk00000.dat") && sfs::exists(blocks / "blk00001.dat"), "two blk files");

  bool all = true;
  {
    BodyStore reopened(blocks, 8192, 4096);
    for (size_t k = 0; k < bodies.size(); ++k) {
      std::vector<uint8_t> rb;
      if (!reopened.ReadBody(pos[k], rb) || rb != bodies[k])
        all = false;
    }
  }
  BOOST_CHECK_MESSAGE(all, "every body reads back by (nFile, nDataPos) across reopen, bit-identical");

  {
    BodyStore s(blocks, 8192, 4096);
    std::vector<uint8_t> rb;
    BOOST_CHECK_MESSAGE(!s.ReadBody(FlatFilePos(0, 100000), rb), "read past end -> rejected");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(rotation_exact_fit_and_oversize_first_frame) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-rot-edge";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";
  const size_t frame_overhead = BodyStore::HEADER_BYTES + BodyStore::HASH_BYTES;
  BOOST_REQUIRE_EQUAL(frame_overhead, 40u);

  const auto half = Body(0xD0, 4096 - frame_overhead);
  const auto big = Body(0xE0, 9000);
  const auto small = Body(0xF0, 100);
  std::vector<FlatFilePos> pos;
  {
    BodyStore store(blocks, 8192, 4096);
    pos.push_back(store.WriteBody(half));
    pos.push_back(store.WriteBody(half));
    pos.push_back(store.WriteBody(half));
  }
  BOOST_CHECK_MESSAGE(pos[0].nFile == 0 && pos[0].nPos == 0, "first frame at (0, 0)");
  BOOST_CHECK_MESSAGE(pos[1].nFile == 0 && pos[1].nPos == 4096,
                      "a frame that ends exactly at the file size limit stays in file 0");
  BOOST_CHECK_MESSAGE(pos[2].nFile == 1 && pos[2].nPos == 0, "the next frame rolls to (1, 0)");

  sfs::remove_all(dir);
  {
    BodyStore store(blocks, 8192, 4096);
    const FlatFilePos pb = store.WriteBody(big);
    BOOST_CHECK_MESSAGE(pb.nFile == 0 && pb.nPos == 0,
                        "a frame larger than the limit goes into the empty current file, not a new one");
    const FlatFilePos ps = store.WriteBody(small);
    BOOST_CHECK_MESSAGE(ps.nFile == 1 && ps.nPos == 0, "the frame after an oversize one rolls to (1, 0)");
    std::vector<uint8_t> rb;
    BOOST_CHECK(store.ReadBody(pb, rb) && rb == big);
    BOOST_CHECK(store.ReadBody(ps, rb) && rb == small);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(corrupt_body_rejected) {
  const sfs::path cdir = sfs::temp_directory_path() / "specie-bodystore-corrupt";
  sfs::remove_all(cdir);
  const sfs::path cblocks = cdir / "blocks";
  FlatFilePos cp;
  {
    BodyStore s(cblocks, 1u << 20, 4096);
    cp = s.WriteBody(Body(0x11, 128));
  }
  int fd = ::open((cblocks / "blk00000.dat").c_str(), O_WRONLY);
  uint8_t b = 0;
  ::pread(fd, &b, 1, static_cast<off_t>(cp.nPos + BodyStore::HEADER_BYTES));
  b ^= 0xff;
  ::pwrite(fd, &b, 1, static_cast<off_t>(cp.nPos + BodyStore::HEADER_BYTES));
  ::fsync(fd);
  ::close(fd);
  BodyStore s(cblocks, 1u << 20, 4096);
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(!s.ReadBody(cp, rb), "tampered body (length intact, content flipped) -> trailing-hash rejects");
  sfs::remove_all(cdir);
}

BOOST_AUTO_TEST_CASE(complete_valid_frame_of_a_different_body_is_accepted_not_bound) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-swap";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  const std::vector<uint8_t> committed = Body(0x11, 256);
  const std::vector<uint8_t> other = Body(0x22, 256);
  BOOST_REQUIRE(committed != other);

  FlatFilePos pos;
  {
    BodyStore s(blocks, 1u << 20, 4096);
    pos = s.WriteBody(committed);
  }
  {
    BodyStore s(blocks, 1u << 20, 4096);
    std::vector<uint8_t> rb;
    BOOST_REQUIRE_MESSAGE(s.ReadBody(pos, rb) && rb == committed, "the committed body reads back first");
  }

  {
    BodyStore s(blocks, 1u << 20, 4096);
    BOOST_REQUIRE_MESSAGE(s.TestOverwriteBody(pos, other),
                          "overwrote the slot with a full, self-consistent frame of a DIFFERENT body");
  }

  BodyStore s(blocks, 1u << 20, 4096);
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(s.ReadBody(pos, rb),
                      "a complete valid frame of a DIFFERENT body PASSES ReadBody (self-integrity, not a binding)");
  BOOST_CHECK_MESSAGE(rb == other && rb != committed,
                      "ReadBody hands back the planted (wrong) body, not the committed one");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(oversize_frame_rejected) {
  const sfs::path odir = sfs::temp_directory_path() / "specie-bodystore-oversize";
  sfs::remove_all(odir);
  const sfs::path oblocks = odir / "blocks";
  FlatFilePos op;
  {
    BodyStore s(oblocks, 1u << 20, 4096);
    op = s.WriteBody(Body(0x22, 64));
  }
  const uint32_t absurd = 0xFFFFFFFFu;
  uint8_t sz[4];
  for (int i = 0; i < 4; ++i)
    sz[i] = static_cast<uint8_t>((absurd >> (8 * i)) & 0xff);
  int fd = ::open((oblocks / "blk00000.dat").c_str(), O_WRONLY);
  ::pwrite(fd, sz, sizeof sz, static_cast<off_t>(op.nPos + 4));
  ::fsync(fd);
  ::close(fd);
  BodyStore s(oblocks, 1u << 20, 4096);
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(!s.ReadBody(op, rb), "oversize frame length (> MAX_PAYLOAD) -> clean false, no giant alloc");
  BOOST_CHECK_MESSAGE(rb.empty(), "output cleared on rejection");
  sfs::remove_all(odir);
}

BOOST_AUTO_TEST_CASE(torn_tail_recovery) {
  const sfs::path rdir = sfs::temp_directory_path() / "specie-bodystore-recover";
  sfs::remove_all(rdir);
  const sfs::path rblocks = rdir / "blocks";
  const auto b0 = Body(0x10, 100), b1 = Body(0x20, 100), b2 = Body(0x30, 100);
  FlatFilePos p0, p1;
  uint64_t logical = 0;
  sfs::path active;
  {
    BodyStore s(rblocks, 1u << 20, 4096);
    p0 = s.WriteBody(b0);
    p1 = s.WriteBody(b1);
    logical = s.CurrentOffset();
    active = s.ActiveFilePath();
  }
  BOOST_CHECK_MESSAGE(!p0.IsNull() && !p1.IsNull(), "two clean bodies written");
  BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == logical,
                      "ScanValidLength == logical end of the intact run");

  {
    BodyStore s(rblocks, 1u << 20, 4096);
    BOOST_CHECK_MESSAGE(s.CurrentOffset() == logical, "clean reopen resumes at the intact run");
    BOOST_CHECK_MESSAGE(s.RepairTail() == 0, "clean store: RepairTail removes 0 bytes");
  }

  InjectTornFrame(active, logical, 4000, 40);
  BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == logical, "torn frame: scan still stops at the intact run");

  BodyStore s(rblocks, 1u << 20, 4096);
  BOOST_CHECK_MESSAGE(s.CurrentOffset() == logical, "reopen ignores the torn record");
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(s.ReadBody(p0, rb) && rb == b0, "body0 still reads back after the torn write");
  BOOST_CHECK_MESSAGE(s.ReadBody(p1, rb) && rb == b1, "body1 still reads back after the torn write");

  const uint64_t removed = s.RepairTail();
  BOOST_CHECK_MESSAGE(removed > 0, "RepairTail dropped the torn fragment (+ trailing pre-alloc)");
  BOOST_CHECK_MESSAGE(sfs::file_size(active) == logical, "active file truncated to the intact run");
  BOOST_CHECK_MESSAGE(s.RepairTail() == 0, "second RepairTail is a no-op (idempotent)");

  const FlatFilePos p2 = s.WriteBody(b2);
  BOOST_CHECK_MESSAGE(p2.nFile == 0 && p2.nPos == logical, "post-repair append lands at the recovered offset");
  BOOST_CHECK_MESSAGE(s.ReadBody(p2, rb) && rb == b2, "post-repair body reads back");
  BOOST_CHECK_MESSAGE(s.ReadBody(p0, rb) && rb == b0, "earlier bodies intact after the recovery append");
  sfs::remove_all(rdir);
}

BOOST_AUTO_TEST_CASE(sub_header_torn_tail_is_truncated_not_refused) {
  const sfs::path rdir = sfs::temp_directory_path() / "specie-bodystore-subhdr";
  sfs::remove_all(rdir);
  const sfs::path rblocks = rdir / "blocks";
  const auto b0 = Body(0x10, 100), b1 = Body(0x20, 100);
  FlatFilePos p0, p1;
  uint64_t logical = 0;
  sfs::path active;
  {
    BodyStore s(rblocks, 1u << 20, 4096);
    p0 = s.WriteBody(b0);
    p1 = s.WriteBody(b1);
    logical = s.CurrentOffset();
    active = s.ActiveFilePath();
  }

  for (size_t present : {size_t{1}, size_t{4}, size_t{7}}) {
    InjectSubHeaderTail(active, logical, present);
    BOOST_REQUIRE_MESSAGE(sfs::file_size(active) == logical + present, "the tail is a sub-header partial write");
    BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == logical, "scan stops at the intact run");

    BodyStore s(rblocks, 1u << 20, 4096);
    bool ok = false;
    const uint64_t removed = s.RepairTail({}, &ok);
    BOOST_CHECK_MESSAGE(ok, "RepairTail must NOT refuse a sub-header torn tail (present=" << present << ")");
    BOOST_CHECK_MESSAGE(removed == present, "it truncated exactly the partial fragment (present=" << present << ")");
    BOOST_CHECK_MESSAGE(sfs::file_size(active) == logical, "file truncated back to the intact run");
    BOOST_CHECK_MESSAGE(s.RepairTail({}, &ok) == 0 && ok, "second pass is a clean no-op");
    std::vector<uint8_t> rb;
    BOOST_CHECK_MESSAGE(s.ReadBody(p0, rb) && rb == b0, "committed body0 survives the sub-header repair");
    BOOST_CHECK_MESSAGE(s.ReadBody(p1, rb) && rb == b1, "committed body1 survives the sub-header repair");
  }
  sfs::remove_all(rdir);
}

BOOST_AUTO_TEST_CASE(repair_refuses_to_truncate_committed_bodies) {
  const sfs::path rdir = sfs::temp_directory_path() / "specie-bodystore-committed";
  sfs::remove_all(rdir);
  const sfs::path rblocks = rdir / "blocks";
  const auto b0 = Body(0x10, 200), b1 = Body(0x20, 200), b2 = Body(0x30, 200);
  FlatFilePos p0, p1, p2;
  sfs::path active;
  {
    BodyStore s(rblocks, 1u << 20, 4096);
    p0 = s.WriteBody(b0);
    p1 = s.WriteBody(b1);
    p2 = s.WriteBody(b2);
    active = s.ActiveFilePath();
  }
  BOOST_REQUIRE(!p0.IsNull() && !p1.IsNull() && !p2.IsNull());
  const uint64_t size_before = sfs::file_size(active);
  const std::vector<uint32_t> committed = {(uint32_t)p0.nPos, (uint32_t)p1.nPos, (uint32_t)p2.nPos};

  auto flip_payload_byte = [&](uint64_t at) {
    int fd = ::open(active.c_str(), O_RDWR);
    BOOST_REQUIRE(fd >= 0);
    uint8_t x = 0;
    BOOST_REQUIRE(::pread(fd, &x, 1, (off_t)at) == 1);
    x ^= 0xff;
    ::pwrite(fd, &x, 1, (off_t)at);
    ::fsync(fd);
    ::close(fd);
  };

  flip_payload_byte(p1.nPos + BodyStore::HEADER_BYTES);
  BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == p1.nPos, "scan stops at the corrupt interior record");
  {
    BodyStore s(rblocks, 1u << 20, 4096);
    bool ok = true;
    const uint64_t removed = s.RepairTail(committed, &ok);
    BOOST_CHECK_MESSAGE(!ok, "(A) interior corruption with committed bodies beyond → REFUSE (ok=false)");
    BOOST_CHECK_MESSAGE(removed == 0 && sfs::file_size(active) == size_before, "(A) nothing truncated");
    std::vector<uint8_t> rb;
    BOOST_CHECK_MESSAGE(s.ReadBody(p2, rb) && rb == b2, "(A) committed body beyond the corruption survives");
  }
  flip_payload_byte(p1.nPos + BodyStore::HEADER_BYTES);

  flip_payload_byte(p2.nPos + BodyStore::HEADER_BYTES);
  BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == p2.nPos, "scan stops at the corrupt LAST committed record");
  {
    BodyStore s(rblocks, 1u << 20, 4096);
    bool ok = true;
    const uint64_t removed = s.RepairTail(committed, &ok);
    BOOST_CHECK_MESSAGE(!ok, "(B) a corrupt LAST COMMITTED record must REFUSE (ok=false) — it is not surplus");
    BOOST_CHECK_MESSAGE(
        removed == 0 && sfs::file_size(active) == size_before,
        "(B) the corrupt last committed record was NOT truncated — its bytes are preserved for re-fetch/resync");
  }
  sfs::remove_all(rdir);
}

BOOST_AUTO_TEST_CASE(complete_unreferenced_record_is_retained_and_inert) {
  const sfs::path udir = sfs::temp_directory_path() / "bodystore_unref";
  sfs::remove_all(udir);
  const std::vector<uint8_t> b0 = Body(0x40, 512), surplus = Body(0x50, 768), b2 = Body(0x60, 256);
  FlatFilePos p0, psurplus;
  uint32_t logical;
  {
    BodyStore s(udir, 1u << 20, 4096);
    p0 = s.WriteBody(b0);
    psurplus = s.WriteBody(surplus);
    logical = s.CurrentOffset();
  }
  const sfs::path active = udir / "blk00000.dat";
  BOOST_CHECK_MESSAGE(BodyStore::ScanValidLength(active) == logical,
                      "the complete surplus frame is counted in the valid run (not treated as torn)");
  BodyStore s(udir, 1u << 20, 4096);
  BOOST_CHECK_MESSAGE(s.CurrentOffset() == logical, "reopen resumes past the complete surplus, not over it");
  BOOST_CHECK_MESSAGE(s.RepairTail() == 0, "RepairTail does not drop a complete unreferenced record");
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(s.ReadBody(psurplus, rb) && rb == surplus,
                      "the complete surplus body is still retained + readable");
  const FlatFilePos p2 = s.WriteBody(b2);
  BOOST_CHECK_MESSAGE(p2.nPos >= psurplus.nPos + 1, "a new body appends past the surplus — its pos is not reused");
  BOOST_CHECK_MESSAGE(s.ReadBody(p0, rb) && rb == b0, "a live (referenced) FlatFilePos is never reused or GC'd");
  sfs::remove_all(udir);
}

BOOST_AUTO_TEST_CASE(write_reports_failure_on_close_sync_fault) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-syncfault";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  BodyStore s(blocks, 1u << 20, 4096);
  const auto body = Body(0x77, 200);

  s.TestSetFailSync(true);
  const auto off_before = s.CurrentOffset();
  const FlatFilePos failed = s.WriteBody(body);
  BOOST_CHECK_MESSAGE(failed.IsNull(),
                      "a close-boundary sync fault -> null pos (write reported as failed, not false-durable)");
  BOOST_CHECK_MESSAGE(s.CurrentOffset() == off_before, "the append offset does NOT advance on a failed sync");

  s.TestSetFailSync(false);
  const FlatFilePos ok_pos = s.WriteBody(body);
  BOOST_CHECK_MESSAGE(!ok_pos.IsNull() && ok_pos.nPos == off_before,
                      "post-fault clean write lands at the un-advanced offset");
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(s.ReadBody(ok_pos, rb) && rb == body, "and the durably-synced body reads back bit-identical");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(close_sync_fault_restart_preserves_the_committed_body) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-syncfault-restart";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  const auto committed = Body(0x5a, 256);
  FlatFilePos cpos;
  uint32_t off_after_committed = 0;
  {
    BodyStore s(blocks, 1u << 20, 4096);
    cpos = s.WriteBody(committed);
    BOOST_REQUIRE(!cpos.IsNull());
    off_after_committed = s.CurrentOffset();

    s.TestSetFailSync(true);
    const FlatFilePos failed = s.WriteBody(Body(0xC3, 256));
    BOOST_REQUIRE_MESSAGE(failed.IsNull(), "a close-sync fault returns a null pos (reported non-durable)");
    BOOST_REQUIRE_MESSAGE(s.CurrentOffset() == off_after_committed,
                          "the live cursor does not advance on a failed sync");
  }

  BodyStore re(blocks, 1u << 20, 4096);
  BOOST_CHECK_MESSAGE(
      re.CurrentOffset() >= off_after_committed,
      "the reopened cursor never rewinds below the committed body (committed data is never truncated/overwritten)");
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(re.ReadBody(cpos, rb) && rb == committed,
                      "the committed body is intact + readable after a close-sync-fault restart");

  const auto next = Body(0x7e, 256);
  const FlatFilePos npos = re.WriteBody(next);
  BOOST_CHECK(!npos.IsNull());
  std::vector<uint8_t> rb2;
  BOOST_CHECK(re.ReadBody(npos, rb2) && rb2 == next);
  BOOST_CHECK_MESSAGE(re.ReadBody(cpos, rb) && rb == committed,
                      "the committed body is still intact after the next append (no slot reuse over committed data)");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(recovery_refuses_on_a_missing_middle_file) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-gap-recover";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";
  const sfs::path dbdir = dir / "blockdb";

  std::vector<FlatFilePos> pos;
  {
    BodyStore store(blocks, 8192, 4096);
    for (int i = 0; i < 5; ++i)
      pos.push_back(store.WriteBody(Body(static_cast<uint8_t>(0x10 * (i + 1)), 3000)));
  }
  BOOST_REQUIRE_MESSAGE(pos[4].nFile == 2, "the 5th body must land in file 2 (three-file store)");
  BOOST_REQUIRE(sfs::exists(blocks / "blk00000.dat") && sfs::exists(blocks / "blk00001.dat") &&
                sfs::exists(blocks / "blk00002.dat"));

  {
    specie::storage::BlockDB db(dbdir, false, true);
    for (int i = 0; i < 5; ++i)
      CommitHaveData(db, static_cast<uint8_t>(0x40 + i), i + 1, pos[i].nFile, static_cast<unsigned>(pos[i].nPos));
  }

  sfs::remove(blocks / "blk00001.dat");
  const std::vector<uint8_t> f0_before = ReadFileBytes(blocks / "blk00000.dat");
  const std::vector<uint8_t> f2_before = ReadFileBytes(blocks / "blk00002.dat");
  BOOST_REQUIRE(!f0_before.empty() && !f2_before.empty());

  bool refused_without_writing = false;
  {
    specie::storage::BlockDB db(dbdir, false, false);
    BodyStore reopened(blocks, 8192, 4096);
    BOOST_CHECK_MESSAGE(
        reopened.CurrentFile() == 0,
        "the contiguous resume scan stops at the gap -> append cursor at file 0, below committed file 2");
    refused_without_writing = (specie::chainstate::RepairBodyStore(reopened, db) == false);
  }
  BOOST_CHECK_MESSAGE(
      refused_without_writing,
      "RepairBodyStore must refuse writable operation when a committed body lives past the append cursor");

  BOOST_CHECK_MESSAGE(ReadFileBytes(blocks / "blk00000.dat") == f0_before, "surviving file 0 unchanged");
  BOOST_CHECK_MESSAGE(ReadFileBytes(blocks / "blk00002.dat") == f2_before, "surviving committed file 2 unchanged");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(rotation_refuses_to_reuse_a_populated_file_at_offset_zero) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-gap-rotate";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  std::vector<FlatFilePos> pos;
  {
    BodyStore store(blocks, 8192, 4096);
    for (int i = 0; i < 5; ++i)
      pos.push_back(store.WriteBody(Body(static_cast<uint8_t>(0x10 * (i + 1)), 3000)));
  }
  BOOST_REQUIRE(pos[4].nFile == 2 && pos[4].nPos == 0);
  sfs::remove(blocks / "blk00001.dat");
  const std::vector<uint8_t> f2_before = ReadFileBytes(blocks / "blk00002.dat");

  BodyStore reopened(blocks, 8192, 4096);
  BOOST_REQUIRE_EQUAL(reopened.CurrentFile(), 0);
  bool hit_refusal = false;
  for (int i = 0; i < 4 && !hit_refusal; ++i) {
    const FlatFilePos p = reopened.WriteBody(Body(0xEE, 3000));
    if (p.IsNull())
      hit_refusal = true;
  }
  BOOST_CHECK_MESSAGE(
      hit_refusal,
      "an append rotating onto the surviving populated file 2 must be REFUSED (null pos), not overwrite it");
  BOOST_CHECK_MESSAGE(ReadFileBytes(blocks / "blk00002.dat") == f2_before,
                      "the surviving committed file 2 must be byte-for-byte unchanged (never reused at offset 0)");
  std::vector<uint8_t> rb;
  BOOST_CHECK_MESSAGE(reopened.ReadBody(pos[4], rb) && rb == Body(0x50, 3000),
                      "the committed body in file 2 is still readable after the refused rotation");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(repair_tail_rejects_a_transient_stat_error_without_resetting_the_cursor) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-stat-fault";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  {
    BodyStore store(blocks, 1u << 20, 4096);
    store.WriteBody(Body(0xA0, 300));
    store.WriteBody(Body(0xB0, 300));
  }
  BodyStore s(blocks, 1u << 20, 4096);
  const uint32_t off_before = s.CurrentOffset();
  BOOST_REQUIRE_MESSAGE(off_before > 0, "the resumed append cursor sits after the committed bodies");
  const std::vector<uint8_t> f0_before = ReadFileBytes(blocks / "blk00000.dat");
  BOOST_REQUIRE(!f0_before.empty());

  s.TestSetFailExists(true);
  bool ok = true;
  const uint64_t removed = s.RepairTail({}, &ok);
  s.TestSetFailExists(false);

  BOOST_CHECK_MESSAGE(!ok, "a transient stat error must HALT (ok=false), not be read as an absent file");
  BOOST_CHECK_MESSAGE(
      s.CurrentOffset() == off_before,
      "the append cursor must NOT reset to 0 on a stat error (else the next append overwrites committed bodies)");
  BOOST_CHECK_EQUAL(removed, 0u);
  BOOST_CHECK_MESSAGE(ReadFileBytes(blocks / "blk00000.dat") == f0_before, "the active file is untouched");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(ctor_refuses_on_a_transient_discovery_stat_error) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-ctor-stat-fault";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";

  {
    BodyStore store(blocks, 1u << 20, 4096);
    BOOST_REQUIRE(!store.WriteBody(Body(0xA0, 300)).IsNull());
  }
  BOOST_REQUIRE(sfs::exists(blocks / "blk00000.dat"));

  const sfs::path loop = blocks / "blk00001.dat";
  BOOST_REQUIRE_EQUAL(::symlink("blk00001.dat", loop.c_str()), 0);
  std::error_code pc;
  BOOST_REQUIRE_MESSAGE(!sfs::exists(loop, pc) && pc,
                        "precondition: the ELOOP symlink must make exists() fail with a set ec");

  BodyStore reopened(blocks, 1u << 20, 4096);
  BOOST_CHECK_MESSAGE(
      reopened.FailedOpen(),
      "a discovery stat error (ELOOP) must set FailedOpen() — an immediate refusal, not a silent lower-file resume");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(ctor_clean_end_of_sequence_is_not_a_failed_open) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodystore-ctor-clean-eos";
  sfs::remove_all(dir);
  const sfs::path blocks = dir / "blocks";
  {
    BodyStore store(blocks, 1u << 20, 4096);
    BOOST_REQUIRE(!store.WriteBody(Body(0xA0, 300)).IsNull());
  }

  BodyStore reopened(blocks, 1u << 20, 4096);
  BOOST_CHECK_MESSAGE(!reopened.FailedOpen(), "a clean ENOENT end-of-sequence must NOT be a failed open");
  BOOST_CHECK_EQUAL(reopened.CurrentFile(), 0);
  BOOST_CHECK_MESSAGE(reopened.CurrentOffset() > 0, "the resumed cursor sits after the one committed body");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
