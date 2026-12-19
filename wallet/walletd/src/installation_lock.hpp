// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include "installation.hpp"
#include "installation_record.hpp"
#include "specie/wallet/sha256.h"
#include <cerrno>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace specie::walletd {
namespace fs = std::filesystem;
class DirectoryLock {
public:
  explicit DirectoryLock(const fs::path& dir) {
    if (::mkdir(dir.c_str(), 0700) != 0 && errno != EEXIST)
      throw std::runtime_error("cannot create wallet installation directory");
    fd = ::open(dir.c_str(), O_RDONLY | O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC);
    struct stat st{};
    if (fd < 0 || fstat(fd, &st) || st.st_uid != geteuid() || (st.st_mode & 077) || flock(fd, LOCK_EX) != 0) {
      if (fd >= 0)
        close(fd);
      throw std::runtime_error("cannot lock private wallet installation directory");
    }
  }
  ~DirectoryLock() { close(fd); }
  DirectoryLock(const DirectoryLock&) = delete;
  DirectoryLock& operator=(const DirectoryLock&) = delete;

private:
  int fd;
};

// This stable file stays locked while a signer is open. The authenticated seed
// record itself is atomically replaced, so locking its inode would race a reclaim.
class SigningLease {
public:
  SigningLease(const fs::path& record, bool exclusive) : directory(record.parent_path()), record_path(record) {
    fd = ::open((record.string() + ".lock").c_str(), O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_RDWR, 0600);
    if (fd < 0)
      throw std::runtime_error("cannot open wallet signing lock");
    if (flock(fd, (exclusive ? LOCK_EX : LOCK_SH) | LOCK_NB) != 0) {
      close(fd);
      throw std::runtime_error("SIGNER_BUSY: lock the other wallets using this seed before reclaiming it");
    }
  }
  ~SigningLease() { close(fd); }
  SigningLease(const SigningLease&) = delete;
  SigningLease& operator=(const SigningLease&) = delete;
  void share() {
    if (flock(fd, LOCK_SH) != 0)
      throw std::runtime_error("cannot retain wallet signing lock");
  }
  void exclusive(const std::function<void()>& inspect);
  // Prepare the authenticated update while the seed is available. Signer setup can
  // then erase the seed and check grants before committing the account under the lock.
  void prepare_account(InstallationRecord& record, const SigningAccount& scope, const InstallationSeedFor& seed_for) {
    selected = scope.first;
    expected = wallet::sha256(record.authenticated);
    record.accounts.insert(scope);
    proposed = record.encode(seed_for);
    fully_covered = record.known_history && record.accounts.size() == 1;
  }
  void observe_recovery_account(const InstallationRecord& record, uint32_t account) {
    selected = account;
    expected = wallet::sha256(record.authenticated);
    fully_covered = record.known_history && record.accounts.size() == 1 && record.accounts.begin()->first == account;
  }
  void admit_account();
  void require_account(uint32_t account) const;
  void saved_reclaim(const InstallationRecord& record) { expected = wallet::sha256(record.authenticated); }
  const fs::path directory;

private:
  const fs::path record_path;
  uint32_t selected{};
  bool fully_covered = false;
  std::array<uint8_t, 32> expected{};
  std::vector<uint8_t> proposed;
  int fd;
};
// Caller authenticates the retirement and snapshot before entering this transaction.
bool install_retired_handoff(const fs::path& directory,
                             const fs::path& keys,
                             const wallet::Bip39Seed& seed,
                             wallet::Network network,
                             uint32_t account,
                             const std::string& source,
                             const std::string& destination,
                             const std::string& transfer_id,
                             const std::optional<wallet::OwnerRoot>& recovery_destination,
                             const std::function<void()>& check_empty,
                             const std::function<void()>& install);
}
