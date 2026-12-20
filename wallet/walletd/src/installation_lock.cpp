// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation_lock.hpp"
#include "specie/wallet/atomic_file.h"

namespace specie::walletd {
using namespace specie::wallet;
using Bytes = std::vector<uint8_t>;
void SigningLease::exclusive(const std::function<void()>& inspect) {
  // flock conversion may release our shared lock even when the upgrade fails.
  // All other opens and conversions take this directory lock first.
  DirectoryLock control(directory);
  auto change = [&](int type) {
    int rc;
    do {
      rc = ::flock(fd, type | LOCK_NB);
    } while (rc < 0 && errno == EINTR);
    return rc == 0;
  };
  if (!change(LOCK_EX)) {
    if (!change(LOCK_SH))
      throw SigningLeaseLost();
    throw std::runtime_error("SIGNER_BUSY: close other wallets using this seed before the handoff");
  }
  std::exception_ptr failure;
  try {
    inspect();
  } catch (...) {
    failure = std::current_exception();
  }
  if (!change(LOCK_SH))
    throw SigningLeaseLost();
  if (failure)
    std::rethrow_exception(failure);
}

void SigningLease::admit_account() {
  DirectoryLock control(directory);
  Bytes current;
  if (proposed.empty() || fs::symlink_status(record_path).type() != fs::file_type::regular ||
      !read_file(record_path.string(), current))
    throw std::runtime_error("missing wallet signing-account registration");
  if (current != proposed) {
    if (sha256(current) != expected)
      throw std::runtime_error("SIGNER_BUSY: signing accounts changed during unlock; retry unlock");
    atomic_write(record_path.string(), proposed);
  } else {
    // An earlier admission may have renamed the record without syncing its directory.
    sync_directory(directory.string());
  }
  expected = sha256(proposed);
  proposed.clear();
}

void SigningLease::require_account(uint32_t account) const {
  Bytes current;
  if (!proposed.empty() || !fully_covered || selected != account)
    throw std::runtime_error("HANDOFF_ACCOUNT_COVERAGE: the account snapshot cannot cover this seed's signing history");
  if (fs::symlink_status(record_path).type() != fs::file_type::regular || !read_file(record_path.string(), current) ||
      sha256(current) != expected)
    throw std::runtime_error("HANDOFF_ACCOUNT_COVERAGE: the installation record changed; reopen the source wallet");
}

void admit_signing_account(const SigningIdentity& identity) {
  identity.lease->admit_account();
}

void with_exclusive_source(const SigningIdentity& identity,
                           uint32_t account,
                           const std::function<void(const ExclusiveSource&)>& inspect) {
  if ((!identity.primary && !identity.recovery_destination) || identity.reclaiming || !identity.lease)
    throw std::runtime_error("HANDOFF_SOURCE_REQUIRED: no primary signing lease");
  identity.lease->exclusive([&] {
    identity.lease->require_account(account);
    inspect(ExclusiveSource(identity, account));
  });
}

}
