// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of BlockDB, the node's block index, committed-tip pointer and mutation journal.
//
// Everything lives in one LevelDB through the vendored CDBWrapper, with one key band per record
// kind (tip, pending connect, block index, journal, tx location, failed marks, finality floor,
// anchor conflict). Connect and disconnect commits are single synced write batches, so the tip
// pointer is the one linearization point. See block_db.hpp for the contract of each operation.

#include <storage/block_db.hpp>

#include <storage/crash_inject.hpp>

#include <dbwrapper.h>

#include <algorithm>
#include <array>
#include <cstring>
#include <memory>
#include <span>

namespace specie::storage {

namespace {
using Bytes = std::vector<unsigned char>;

std::string TipKey() {
  return std::string("P");
}
std::string PendingKey() {
  return std::string("PC");
}
std::string FailedMarkKey(std::span<const uint8_t> h) {
  std::string k(1, 'F');
  k.append(reinterpret_cast<const char*>(h.data()), h.size());
  return k;
}
std::string FinalityFloorKey() {
  return std::string("AF");
}
std::string AnchorConflictKey() {
  return std::string("AC");
}
std::string BtcSpvHeaderKey(uint64_t height, std::span<const uint8_t> hash32) {
  std::string k(1, 'S');
  for (int i = 7; i >= 0; --i)
    k.push_back(static_cast<char>((height >> (8 * i)) & 0xff));
  k.append(reinterpret_cast<const char*>(hash32.data()), hash32.size());
  return k;
}

std::string IndexKey(std::span<const uint8_t> h) {
  std::string k(1, 'b');
  k.append(reinterpret_cast<const char*>(h.data()), h.size());
  return k;
}

std::string TxLocKey(std::span<const uint8_t> txid) {
  std::string k(1, 't');
  k.append(reinterpret_cast<const char*>(txid.data()), txid.size());
  return k;
}

static_assert(1 + 8 + 32 < 253 && 1 + 48 < 253 && 22 < 253,
              "a BlockDB key band reached >= 253 bytes: the format gate's single-byte-CompactSize ordering no "
              "longer holds (see CheckFormatVersion) — revisit its marker early-STOP before raising this bound");

Bytes ToBytes(std::span<const uint8_t> s) {
  return Bytes(s.begin(), s.end());
}

Bytes SerializeTip(const TipPointer& t) {
  Bytes v(8 + 32 + 48);
  for (int i = 0; i < 8; ++i)
    v[i] = (t.height >> (8 * i)) & 0xff;
  std::memcpy(v.data() + 8, t.hash.data(), 32);
  std::memcpy(v.data() + 40, t.root.data(), 48);
  return v;
}

bool DeserializeTip(const Bytes& v, TipPointer& t) {
  if (v.size() != 88)
    return false;
  t.height = 0;
  for (int i = 0; i < 8; ++i)
    t.height |= uint64_t(v[i]) << (8 * i);
  std::memcpy(t.hash.data(), v.data() + 8, 32);
  std::memcpy(t.root.data(), v.data() + 40, 48);
  return true;
}
}

struct BlockDB::Impl {
  CDBWrapper db;
  explicit Impl(const DBParams& p) : db(p) {}
};

BlockDB::BlockDB(const std::filesystem::path& dir, bool memory_only, bool wipe, leveldb::Env* testing_env) {
  DBParams p{
      .path = dir,
      .cache_bytes = size_t{4} << 20,
      .memory_only = memory_only,
      .wipe_data = wipe,
      .obfuscate = false,
  };
  p.testing_env = testing_env;
  if (testing_env && !memory_only)
    std::filesystem::create_directories(dir);
  m_impl = std::make_unique<Impl>(p);
}

BlockDB::~BlockDB() = default;

std::string BlockDB::JournalKey(uint64_t height, std::span<const uint8_t> hash32) {
  std::string k(1, 'j');
  for (int i = 7; i >= 0; --i)
    k.push_back(static_cast<char>((height >> (8 * i)) & 0xff));
  k.append(reinterpret_cast<const char*>(hash32.data()), hash32.size());
  return k;
}

const std::string& BlockDB::FormatVersionKey() {
  static const std::string k = std::string(1, '\0') + "specie.blockdb.format";
  return k;
}

BlockDB::FormatStatus BlockDB::CheckFormatVersion() {
  const std::string& marker = FormatVersionKey();

  bool marker_present = false, marker_ok = false, app_record = false;
  bool scan_error = m_test_iter_read_fail;
  uint32_t ver = 0;
  {
    std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
    it->SeekToFirst();
    for (; it->Valid(); it->Next()) {
      std::string k;
      if (!it->GetKey(k)) {
        scan_error = true;
        break;
      }
      if (k == marker) {
        marker_present = true;
        if (it->GetKeySize() != ::GetSerializeSize(marker))
          break;
        Bytes v;
        if (!it->GetValue(v)) {
          scan_error = true;
          break;
        }
        if (v.size() == 4 && it->GetValueSize() == ::GetSerializeSize(v)) {
          marker_ok = true;
          ver = uint32_t(v[0]) | (uint32_t(v[1]) << 8) | (uint32_t(v[2]) << 16) | (uint32_t(v[3]) << 24);
        }
        break;
      }
      app_record = true;
      if (k.size() > marker.size() || (k.size() == marker.size() && k > marker))
        break;
    }
    if (it->HasError())
      scan_error = true;
  }

  if (scan_error)
    return FormatStatus::StorageError;

  if (marker_present) {
    if (!marker_ok)
      return FormatStatus::MalformedMarker;
    if (ver != kFormatVersion)
      return FormatStatus::UnsupportedVersion;
    return FormatStatus::Ok;
  }
  if (app_record)
    return FormatStatus::UnversionedData;

  try {
    if (m_test_fail_writes)
      throw dbwrapper_error("BlockDB: injected durable-write failure (test)");
    Bytes v(4);
    v[0] = kFormatVersion & 0xff;
    v[1] = (kFormatVersion >> 8) & 0xff;
    v[2] = (kFormatVersion >> 16) & 0xff;
    v[3] = (kFormatVersion >> 24) & 0xff;
    m_impl->db.Write(marker, v, true);
  } catch (const std::exception&) {
    return FormatStatus::StampFailed;
  }
  return FormatStatus::Stamped;
}

void BlockDB::WriteJournal(uint64_t height, std::span<const uint8_t> hash32, std::span<const uint8_t> journal) {
  if (m_test_fail_writes)
    throw dbwrapper_error("BlockDB: injected durable-write failure (test)");
  m_impl->db.Write(JournalKey(height, hash32), ToBytes(journal), true);
  MaybeKill("c2_journal");
}

bool BlockDB::ReadJournal(uint64_t height, std::span<const uint8_t> hash32, std::vector<uint8_t>& out) const {
  if (m_test_fail_journal_reads)
    throw dbwrapper_error("BlockDB: injected journal-read failure (test)");
  Bytes v;
  if (!m_impl->db.Read(JournalKey(height, hash32), v))
    return false;
  out.assign(v.begin(), v.end());
  return true;
}

void BlockDB::WriteIndexSync(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry) {
  m_impl->db.Write(IndexKey(block_hash32), ToBytes(index_entry), true);
}

void BlockDB::CommitConnect(std::span<const uint8_t> block_hash32,
                            std::span<const uint8_t> index_entry,
                            const TipPointer& new_tip) {
  if (m_test_fail_writes)
    throw dbwrapper_error("BlockDB: injected durable-write failure (test)");
  CDBBatch batch(m_impl->db);
  batch.Write(IndexKey(block_hash32), ToBytes(index_entry));
  batch.Write(TipKey(), SerializeTip(new_tip));
  batch.Erase(PendingKey());
  MaybeKill("c5_pre");
  m_impl->db.WriteBatch(batch, true);
  MaybeKill("c5_post");
}

void BlockDB::WriteTxLocations(const std::vector<std::array<uint8_t, 48>>& txids,
                               std::span<const uint8_t> block_hash32) {
  if (txids.empty())
    return;
  if (m_test_fail_txloc)
    throw dbwrapper_error("BlockDB: injected tx-location write failure (test)");
  CDBBatch batch(m_impl->db);
  const Bytes bh(block_hash32.begin(), block_hash32.end());
  for (const auto& id : txids) {
    const auto key = TxLocKey(id);
    if (!m_impl->db.Exists(key))
      batch.Write(key, bh);
  }
  m_impl->db.WriteBatch(batch, false);
}

bool BlockDB::ReadTxLocation(std::span<const uint8_t> txid48, std::array<uint8_t, 32>& block_hash_out) const {
  Bytes v;
  if (!m_impl->db.Read(TxLocKey(txid48), v) || v.size() != 32)
    return false;
  std::memcpy(block_hash_out.data(), v.data(), 32);
  return true;
}

void BlockDB::EraseTxLocations(const std::vector<std::array<uint8_t, 48>>& txids,
                               std::span<const uint8_t> block_hash32) {
  if (txids.empty())
    return;
  if (m_test_fail_txloc)
    throw dbwrapper_error("BlockDB: injected tx-location erase failure (test)");
  CDBBatch batch(m_impl->db);
  for (const auto& id : txids) {
    std::array<uint8_t, 32> indexed{};
    if (ReadTxLocation(id, indexed) && std::ranges::equal(indexed, block_hash32))
      batch.Erase(TxLocKey(id));
  }
  m_impl->db.WriteBatch(batch, false);
}

void BlockDB::CommitTip(const TipPointer& new_tip) {
  CDBBatch batch(m_impl->db);
  batch.Write(TipKey(), SerializeTip(new_tip));
  MaybeKill("d4_pre");
  m_impl->db.WriteBatch(batch, true);
  MaybeKill("d4_post");
}

bool BlockDB::ReadTip(TipPointer& out) const {
  Bytes v;
  if (!m_impl->db.Read(TipKey(), v))
    return false;
  return DeserializeTip(v, out);
}

bool BlockDB::ReadIndex(std::span<const uint8_t> block_hash32, std::vector<uint8_t>& out) const {
  if (m_test_fail_index_reads)
    throw dbwrapper_error("BlockDB: injected index-read failure (test)");
  Bytes v;
  if (!m_impl->db.Read(IndexKey(block_hash32), v))
    return false;
  out.assign(v.begin(), v.end());
  return true;
}

void BlockDB::ReadAllIndexEntries(std::vector<std::pair<std::array<uint8_t, 32>, std::vector<uint8_t>>>& out,
                                  bool* complete) const {
  out.clear();
  if (complete)
    *complete = true;
  std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
  std::string start(1, 'b');
  start.append(32, '\0');
  it->Seek(start);
  for (; it->Valid(); it->Next()) {
    std::string k;
    if (!it->GetKey(k)) {
      if (complete)
        *complete = false;
      continue;
    }
    if (k.size() != 33 || k[0] != 'b')
      break;
    Bytes v;
    if (!it->GetValue(v)) {
      if (complete)
        *complete = false;
      continue;
    }
    std::array<uint8_t, 32> h{};
    std::memcpy(h.data(), k.data() + 1, 32);
    out.emplace_back(h, std::vector<uint8_t>(v.begin(), v.end()));
  }
  if (m_test_iter_read_fail || it->HasError()) {
    if (complete)
      *complete = false;
  }
}

bool BlockDB::HasTipKey() const {
  return m_impl->db.Exists(TipKey());
}

bool BlockDB::AnyIndexEntry() const {
  std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
  std::string start(1, 'b');
  start.append(32, '\0');
  it->Seek(start);
  for (; it->Valid(); it->Next()) {
    std::string k;
    if (!it->GetKey(k))
      return true;
    if (k.size() != 33 || k[0] != 'b')
      break;
    return true;
  }
  return m_test_iter_read_fail || it->HasError();
}

void BlockDB::TestPlantMalformedIndexKey() {
  const std::array<uint8_t, 3> k{0x21, 'b', 0x01};
  const std::array<uint8_t, 1> v{0x00};
  m_impl->db.Write(k, v, true);
}

void BlockDB::WritePendingConnect(uint64_t height, std::span<const uint8_t> hash32) {
  if (m_test_fail_writes)
    throw dbwrapper_error("BlockDB: injected durable-write failure (test)");
  Bytes v(8 + 32);
  for (int i = 0; i < 8; ++i)
    v[i] = (height >> (8 * i)) & 0xff;
  std::memcpy(v.data() + 8, hash32.data(), 32);
  m_impl->db.Write(PendingKey(), v, true);
  MaybeKill("c2_done");
}

bool BlockDB::ReadPendingConnect(uint64_t& height, std::array<uint8_t, 32>& hash) const {
  Bytes v;
  if (!m_impl->db.Read(PendingKey(), v) || v.size() != 40)
    return false;
  height = 0;
  for (int i = 0; i < 8; ++i)
    height |= uint64_t(v[i]) << (8 * i);
  std::memcpy(hash.data(), v.data() + 8, 32);
  return true;
}

void BlockDB::ClearPendingConnect() {
  m_impl->db.Erase(PendingKey(), true);
}

bool BlockDB::WriteFinalityFloor(uint64_t height) {
  Bytes v(8);
  for (int i = 0; i < 8; ++i)
    v[i] = (height >> (8 * i)) & 0xff;
  try {
    if (m_test_fail_writes)
      throw dbwrapper_error("BlockDB: injected finality-floor write failure (test)");
    m_impl->db.Write(FinalityFloorKey(), v, true);
  } catch (const dbwrapper_error&) {
    return false;
  }
  return true;
}

bool BlockDB::ReadFinalityFloor(uint64_t& height) const {
  Bytes v;
  if (!m_impl->db.Read(FinalityFloorKey(), v) || v.size() != 8)
    return false;
  height = 0;
  for (int i = 0; i < 8; ++i)
    height |= uint64_t(v[i]) << (8 * i);
  return true;
}

bool BlockDB::HasFinalityFloorKey() const {
  return m_impl->db.Exists(FinalityFloorKey());
}

bool BlockDB::WriteAnchorConflict(uint64_t height,
                                  std::span<const uint8_t> our_id32,
                                  std::span<const uint8_t> anchored_id32,
                                  std::span<const uint8_t> btc_txid32) {
  if (our_id32.size() != 32 || anchored_id32.size() != 32 || btc_txid32.size() != 32)
    return false;
  Bytes v(8);
  for (int i = 0; i < 8; ++i)
    v[i] = (height >> (8 * i)) & 0xff;
  v.insert(v.end(), our_id32.begin(), our_id32.end());
  v.insert(v.end(), anchored_id32.begin(), anchored_id32.end());
  v.insert(v.end(), btc_txid32.begin(), btc_txid32.end());
  try {
    if (m_test_fail_writes)
      throw dbwrapper_error("BlockDB: injected anchor-conflict write failure (test)");
    if (m_test_anchor_write_hook)
      m_test_anchor_write_hook();
    m_impl->db.Write(AnchorConflictKey(), v, true);
  } catch (const dbwrapper_error&) {
    return false;
  }
  return true;
}

bool BlockDB::ReadAnchorConflict(uint64_t& height,
                                 std::array<uint8_t, 32>& our_id,
                                 std::array<uint8_t, 32>& anchored_id,
                                 std::array<uint8_t, 32>& btc_txid) const {
  Bytes v;
  if (!m_impl->db.Read(AnchorConflictKey(), v) || v.size() != 104)
    return false;
  height = 0;
  for (int i = 0; i < 8; ++i)
    height |= uint64_t(v[i]) << (8 * i);
  std::copy_n(v.begin() + 8, 32, our_id.begin());
  std::copy_n(v.begin() + 40, 32, anchored_id.begin());
  std::copy_n(v.begin() + 72, 32, btc_txid.begin());
  return true;
}

bool BlockDB::EraseAnchorConflict() {
  try {
    if (m_test_fail_writes)
      throw dbwrapper_error("BlockDB: injected anchor-conflict erase failure (test)");
    m_impl->db.Erase(AnchorConflictKey(), true);
  } catch (const dbwrapper_error&) {
    return false;
  }
  return true;
}

bool BlockDB::WriteBtcSpvHeaders(const std::vector<BtcSpvHeaderRecord>& headers) {
  if (headers.empty())
    return true;
  try {
    if (m_test_fail_writes)
      throw dbwrapper_error("BlockDB: injected SPV header write failure (test)");
    CDBBatch batch(m_impl->db);
    for (const auto& rec : headers) {
      if (rec.height < 0)
        continue;
      batch.Write(BtcSpvHeaderKey(static_cast<uint64_t>(rec.height), rec.hash), ToBytes(rec.header));
    }
    m_impl->db.WriteBatch(batch, true);
  } catch (const dbwrapper_error&) {
    return false;
  }
  return true;
}

void BlockDB::ReadBtcSpvHeaders(std::vector<BtcSpvHeaderRecord>& out) const {
  out.clear();
  std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
  std::string start(1, 'S');
  start.append(8 + 32, '\0');
  it->Seek(start);
  for (; it->Valid(); it->Next()) {
    std::string k;
    if (!it->GetKey(k))
      continue;
    if (k.size() != 1 + 8 + 32 || k[0] != 'S')
      break;
    Bytes v;
    if (!it->GetValue(v) || v.size() != 80)
      continue;
    BtcSpvHeaderRecord rec;
    uint64_t h = 0;
    for (int i = 0; i < 8; ++i)
      h = (h << 8) | static_cast<uint8_t>(k[1 + i]);
    rec.height = static_cast<int64_t>(h);
    std::memcpy(rec.hash.data(), k.data() + 9, 32);
    std::memcpy(rec.header.data(), v.data(), 80);
    out.push_back(rec);
  }
}

void BlockDB::MarkFailedAtomic(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry) {
  if (m_test_fail_writes)
    throw dbwrapper_error("BlockDB: injected durable-write failure (test)");
  CDBBatch batch(m_impl->db);
  batch.Write(IndexKey(block_hash32), ToBytes(index_entry));
  batch.Write(FailedMarkKey(block_hash32), Bytes(1, 0x01));
  MaybeKill("markfailed_pre");
  m_impl->db.WriteBatch(batch, true);
  MaybeKill("markfailed_post");
}

void BlockDB::AddFailedMark(std::span<const uint8_t> block_hash32) {
  m_impl->db.Write(FailedMarkKey(block_hash32), Bytes(1, 0x01), true);
}

void BlockDB::RemoveFailedMark(std::span<const uint8_t> block_hash32) {
  m_impl->db.Erase(FailedMarkKey(block_hash32), true);
}

void BlockDB::ReadFailedMarks(std::vector<std::array<uint8_t, 32>>& out, bool* complete) const {
  out.clear();
  if (complete)
    *complete = true;
  std::unique_ptr<CDBIterator> it(m_impl->db.NewIterator());
  std::string start(1, 'F');
  start.append(32, '\0');
  it->Seek(start);
  for (; it->Valid(); it->Next()) {
    std::string k;
    if (!it->GetKey(k)) {
      if (complete)
        *complete = false;
      continue;
    }
    if (k.size() != 33 || k[0] != 'F')
      break;
    std::array<uint8_t, 32> a{};
    std::memcpy(a.data(), k.data() + 1, 32);
    out.push_back(a);
  }
  if (m_test_iter_read_fail || it->HasError()) {
    if (complete)
      *complete = false;
  }
}

}
