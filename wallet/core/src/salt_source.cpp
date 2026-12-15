// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Random salt source backed by /dev/urandom.
// Reads 48 random bytes and reduces each 4-byte little-endian limb modulo the KoalaBear prime,
// so the result is a canonical field-element Word sequence usable as a commitment salt.

#include "specie/wallet/salt_source.h"

#include <fcntl.h>
#include <unistd.h>

#include <cstdint>
#include <stdexcept>

namespace specie::wallet {

namespace {
constexpr uint32_t P = 0x7F00'0001;
}

Salt UrandomSalt::next() {
  uint8_t raw[48];
  int fd = ::open("/dev/urandom", O_RDONLY);
  if (fd < 0)
    throw std::runtime_error("UrandomSalt: open /dev/urandom");
  size_t off = 0;
  while (off < sizeof(raw)) {
    ssize_t n = ::read(fd, raw + off, sizeof(raw) - off);
    if (n <= 0) {
      ::close(fd);
      throw std::runtime_error("UrandomSalt: read");
    }
    off += size_t(n);
  }
  ::close(fd);

  Salt s{};
  for (int i = 0; i < 12; i++) {
    uint32_t v = uint32_t(raw[i * 4]) | (uint32_t(raw[i * 4 + 1]) << 8) | (uint32_t(raw[i * 4 + 2]) << 16) |
                 (uint32_t(raw[i * 4 + 3]) << 24);
    v %= P;
    for (int b = 0; b < 4; b++)
      s[i * 4 + b] = uint8_t(v >> (8 * b));
  }
  return s;
}

}
