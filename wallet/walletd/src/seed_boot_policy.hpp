// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Boot policy for specie-walletd: when a signing wallet may be built from the demo seed.
//
// main.cpp uses a public compiled-in demo seed (byte 0 = 0x42, rest zero) as a regtest convenience.
// A signing wallet unlocked from it on a real network hands out addresses anyone can derive and
// sweep, so boot is refused there. Also holds the loopback checks that decide whether plaintext
// node RPC, which carries the node's cookie, is acceptable. All are pure predicates, unit-tested
// independently of main().
#ifndef SPECIE_WALLETD_SEED_BOOT_POLICY_HPP
#define SPECIE_WALLETD_SEED_BOOT_POLICY_HPP

#include <cstddef>
#include <string>

namespace specie::walletd {

// True if boot must be refused for building a signing wallet from the demo seed on a real network.
inline bool demo_seed_boot_forbidden(bool seed_from_cli,
                                     bool is_regtest,
                                     bool allow_insecure,
                                     bool seed_enc_exists,
                                     bool await_setup) {
  // An existing seed.enc is not proof of a real seed: a regtest run can seal the demo seed into it.
  // The decrypted seed is checked again at unlock with is_demo_seed.
  const bool using_demo_seed = !seed_from_cli && !seed_enc_exists && !await_setup;
  return using_demo_seed && !is_regtest && !allow_insecure;
}

// Writes the public demo seed: byte 0 is 0x42, all others zero.
inline void fill_demo_seed(unsigned char* seed, std::size_t len) {
  for (std::size_t i = 0; i < len; ++i)
    seed[i] = 0;
  if (len)
    seed[0] = 0x42;
}
// True iff the seed equals the public demo seed.
inline bool is_demo_seed(const unsigned char* seed, std::size_t len) {
  if (len == 0 || seed[0] != 0x42)
    return false;
  for (std::size_t i = 1; i < len; ++i)
    if (seed[i] != 0)
      return false;
  return true;
}

// Error tag that wallet_unlock puts at the start of a demo-seed refusal.
inline constexpr const char* DEMO_SEED_REFUSED_PREFIX = "DEMO_SEED_REFUSED";

// True if an unlock failure is the demo-seed refusal rather than a wrong passphrase.
inline bool unlock_failure_is_demo_refusal(const std::string& err) {
  return err.rfind(DEMO_SEED_REFUSED_PREFIX, 0) == 0;
}

// True only for a strict numeric IPv4 address in 127.0.0.0/8 with no trailing text.
inline bool is_ipv4_loopback(const std::string& host) {
  std::size_t pos = 0;
  int octet0 = -1;
  for (int i = 0; i < 4; ++i) {
    const std::size_t start = pos;
    int v = 0;
    while (pos < host.size() && host[pos] >= '0' && host[pos] <= '9') {
      v = v * 10 + (host[pos] - '0');
      if (v > 255)
        return false;
      ++pos;
    }
    if (pos == start || pos - start > 3)
      return false;
    if (i == 0)
      octet0 = v;
    if (i < 3) {
      if (pos >= host.size() || host[pos] != '.')
        return false;
      ++pos;
    }
  }
  return pos == host.size() && octet0 == 127;
}

// True for localhost, ::1 or [::1], or a strict 127.0.0.0/8 address; unusual forms fail closed.
inline bool is_loopback_host(const std::string& host) {
  return host == "localhost" || host == "::1" || host == "[::1]" || is_ipv4_loopback(host);
}

// True if boot must be refused: non-loopback node RPC over plaintext HTTP without opt-in.
inline bool node_rpc_insecure_forbidden(const std::string& host, bool allow_insecure) {
  return !is_loopback_host(host) && !allow_insecure;
}

}

#endif
