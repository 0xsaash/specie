// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation.hpp"

#include <pwd.h>
#include <unistd.h>

namespace specie::walletd {
std::filesystem::path installation_directory() {
  const auto* pw = getpwuid(geteuid());
  if (!pw || !pw->pw_dir || !std::filesystem::path(pw->pw_dir).is_absolute())
    throw std::runtime_error("cannot locate the wallet installation for this OS account");
  return std::filesystem::path(pw->pw_dir) / ".specie-wallet-installation";
}

}
