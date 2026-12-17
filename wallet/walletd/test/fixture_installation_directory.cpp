// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The boot fixture runs the daemon entry point with a private test installation.
#include "installation.hpp"
#include <cstdlib>

namespace specie::walletd {
std::filesystem::path installation_directory() {
  const char* dir = std::getenv("SPECIE_FIXTURE_INSTALLATION");
  if (!dir)
    return {};  // In-process models supply their device identity directly.
  if (!std::filesystem::path(dir).is_absolute())
    throw std::runtime_error("boot test needs an isolated installation directory");
  return dir;
}
}
