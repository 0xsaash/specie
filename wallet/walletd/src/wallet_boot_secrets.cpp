// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Parse the raw seed and read the private startup passphrase file.
#include "wallet_boot_secrets.hpp"
#include <sodium.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace specie::walletd {
bool parse_hex_seed(const std::string& h, specie::wallet::Bip39Seed& out) {
  if (h.size() != 128)
    return false;
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    if (c >= 'A' && c <= 'F')
      return c - 'A' + 10;
    return -1;
  };
  for (int i = 0; i < 64; i++) {
    int hi = nib(h[2 * i]), lo = nib(h[2 * i + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out[i] = uint8_t((hi << 4) | lo);
  }
  return true;
}

std::string read_passphrase_file(const std::string& path) {
  const int fd = ::open(path.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
  if (fd < 0)
    return {};
  struct stat st{};
  if (::fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_uid != ::geteuid() || (st.st_mode & (S_IRWXG | S_IRWXO))) {
    ::close(fd);
    return {};
  }
  std::string s;
  char buf[1024];
  ssize_t n;
  while ((n = ::read(fd, buf, sizeof(buf))) > 0)
    s.append(buf, size_t(n));
  sodium_memzero(buf, sizeof(buf));
  ::close(fd);
  if (n < 0) {
    sodium_memzero(s.data(), s.size());
    return {};
  }
  while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' '))
    s.pop_back();
  return s;
}
}
