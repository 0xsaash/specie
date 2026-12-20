// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "specie/wallet/recovery_journal.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"
#include <algorithm>
#include <stdexcept>
#include <cerrno>
#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>

namespace specie::wallet {
namespace fs = std::filesystem;
namespace {
using Bytes = std::vector<uint8_t>;
// The journal and its head are replaced by rename. Serialize their compare-and-commit on a stable inode.
class JournalLock {
public:
  explicit JournalLock(const fs::path& head)
      : fd_(::open((head.string() + ".lock").c_str(), O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_RDWR, 0600)) {
    if (fd_ >= 0) {
      int rc;
      do {
        rc = ::flock(fd_, LOCK_EX);
      } while (rc < 0 && errno == EINTR);
      if (rc == 0)
        return;
      ::close(fd_);
    }
    throw std::runtime_error("RECOVERY_JOURNAL_UNVERIFIED: cannot lock the recovery journal");
  }
  ~JournalLock() { ::close(fd_); }
  JournalLock(const JournalLock&) = delete;

private:
  int fd_;
};
void unverified() {
  throw std::runtime_error("RECOVERY_JOURNAL_UNVERIFIED: the installation cannot verify its last durable reservation");
}
Bytes prefix(const fs::path& head, const OwnerRoot& destination) {
  const auto id = head.filename().string();
  Bytes bytes{'S', 'P', 'C', 'R', 'E', 'C', 'H', 'D'};
  bytes.insert(bytes.end(), destination.begin(), destination.end());
  bytes.insert(bytes.end(), id.begin(), id.end());
  bytes.push_back(0);
  return bytes;
}
std::optional<RecoveryHash> file_hash(const fs::path& path) {
  Bytes data;
  const auto status = read_file_status(path.string(), data);
  if (status == ReadStatus::Absent)
    return std::nullopt;
  if (status != ReadStatus::Ok)
    unverified();
  return sha256(data);
}
void publish_candidate(const std::string& store) {
  fs::rename(store + ".next", store);
  sync_directory(fs::absolute(store).parent_path().string());
}
}

RecoveryJournal::RecoveryJournal(fs::path head, OwnerRoot destination, JournalSeed seed_for)
    : head_(fs::absolute(head)), destination_(destination), seed_for_(std::move(seed_for)), state_(read()) {}

void RecoveryJournal::initialize(const fs::path& head, const OwnerRoot& destination, const JournalSeed& seed_for) {
  // Initialization is called with the seed-wide installation lock before granting the new account.
  if (fs::symlink_status(head).type() == fs::file_type::not_found) {
    auto bytes = prefix(head, destination);
    bytes.push_back(0);
    wallet_mac_append(bytes, seed_for);
    atomic_write(head.string(), bytes);
  } else {
    (void)RecoveryJournal(head, destination, seed_for);
    sync_directory(fs::absolute(head).parent_path().string());
  }
}

RecoveryJournal::Head RecoveryJournal::read() const {
  Bytes bytes;
  const auto header = prefix(head_, destination_);
  if (read_file_status(head_.string(), bytes) != ReadStatus::Ok || !wallet_mac_verify_strip(bytes, seed_for_) ||
      bytes.size() <= header.size() || !std::equal(header.begin(), header.end(), bytes.begin()))
    unverified();
  const auto fields = bytes[header.size()];
  if (fields > 2 || bytes.size() != header.size() + 1 + fields * RecoveryHash{}.size())
    unverified();
  Head h;
  auto it = bytes.begin() + header.size() + 1;
  if (fields) {
    h.file.emplace();
    std::copy_n(it, h.file->size(), h.file->begin());
    it += h.file->size();
  }
  if (fields == 2) {
    h.coverage.emplace();
    std::copy_n(it, h.coverage->size(), h.coverage->begin());
  }
  return h;
}

void RecoveryJournal::write(const Head& h) const {
  auto bytes = prefix(head_, destination_);
  bytes.push_back(h.coverage ? 2 : h.file ? 1 : 0);
  if (h.file)
    bytes.insert(bytes.end(), h.file->begin(), h.file->end());
  if (h.coverage)
    bytes.insert(bytes.end(), h.coverage->begin(), h.coverage->end());
  wallet_mac_append(bytes, seed_for_);
  atomic_write(head_.string(), bytes);
}

void RecoveryJournal::reconcile(const std::string& store) {
  if (store.empty())
    unverified();
  JournalLock lock(head_);
  state_ = read();
  // Complete an interrupted anchor rename before consulting or releasing its reservation.
  sync_directory(head_.parent_path().string());
  if (file_hash(store) != state_.file) {
    if (!state_.file || file_hash(store + ".next") != state_.file)
      unverified();
    publish_candidate(store);
  }
  sync_directory(fs::absolute(store).parent_path().string());
}

void RecoveryJournal::verify(const std::string& store) const {
  if (store.empty() || read() != state_ || file_hash(store) != state_.file)
    unverified();
}

void RecoveryJournal::commit(const std::string& store,
                             const Bytes& bytes,
                             std::optional<RecoveryHash> coverage,
                             bool clear_coverage) {
  JournalLock lock(head_);
  verify(store);
  Head next{sha256(bytes), clear_coverage ? std::nullopt : (coverage ? coverage : state_.coverage)};
  atomic_write(store + ".next", bytes);
  write(next);
  publish_candidate(store);
  state_ = next;
}
}
