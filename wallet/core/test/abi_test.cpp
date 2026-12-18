// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the mock wallet ABI and the stateless signer surface.
// Pins the ABI contract (sizing probes, return codes, determinism), not the mock's hash output.
// The raw sign primitive is a pure function of (seed, message); the stateful leaf cursor lives
// above it in KeyManager. Also checks seed derivation and the commitment identity.
// Real cryptography is exercised separately by the WOTS+ known-answer tests.

#include <array>
#include <cstring>
#include <vector>

#include "specie/wallet/testutil/tx_sign_rawleaf.h"
#include "test_util.h"
#include "mock_abi.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/signer.h"

using namespace specie::wallet;

int main() {
  std::array<uint8_t, 48> seed{};
  seed[0] = 0xAB;
  auto keygen_owner = [&](const std::array<uint8_t, 48>& s) {
    std::array<uint8_t, 48> owner{};
    CHECK(specie_sig_keygen(s.data(), owner.data()) == SPECIE_SIG_VALID);
    return owner;
  };
  auto r1 = keygen_owner(seed);
  auto r2 = keygen_owner(seed);
  CHECK_MSG(r1 == r2, "keygen deterministic from seed");
  std::array<uint8_t, 48> seed2{};
  seed2[0] = 0xCD;
  CHECK_MSG(keygen_owner(seed2) != r1, "different seed -> different owner");

  std::array<uint8_t, 48> msg{};
  msg[0] = 7;
  size_t need = 0;
  CHECK(specie_sig_sign(seed.data(), msg.data(), nullptr, &need) == SPECIE_SIG_VALID);
  CHECK(need == SPECIE_SIG_BYTES);
  std::vector<uint8_t> sig(need), sig_again(need);
  size_t n = need;
  CHECK(specie_sig_sign(seed.data(), msg.data(), sig.data(), &n) == SPECIE_SIG_VALID);
  CHECK(n == SPECIE_SIG_BYTES);
  n = need;
  CHECK(specie_sig_sign(seed.data(), msg.data(), sig_again.data(), &n) == SPECIE_SIG_VALID);
  CHECK_MSG(sig == sig_again, "sign_seed deterministic");
  std::vector<uint8_t> sig2(need);
  n = need;
  specie_sig_sign(seed2.data(), msg.data(), sig2.data(), &n);
  CHECK_MSG(sig != sig2, "different seed -> different sig");
  size_t tiny = 10;
  std::vector<uint8_t> smallbuf(10);
  CHECK(specie_sig_sign(seed.data(), msg.data(), smallbuf.data(), &tiny) < 0);

  std::array<uint8_t, 64> bip39{};
  bip39[0] = 1;
  std::array<uint8_t, 48> d0a{}, d0b{}, d1{};
  specie_derive_seed(bip39.data(), 0, 0, 0, d0a.data());
  specie_derive_seed(bip39.data(), 0, 0, 0, d0b.data());
  specie_derive_seed(bip39.data(), 0, 0, 1, d1.data());
  CHECK(d0a == d0b);
  CHECK(d0a != d1);

  std::array<uint8_t, 48> owner{}, salt{}, C{};
  owner[0] = 9;
  salt[0] = 3;
  uint64_t amount = 1234567;
  CHECK(specie_commit(amount, owner.data(), salt.data(), C.data()) == SPECIE_SIG_VALID);
  std::array<uint8_t, 48> aw{};
  uint32_t lo = uint32_t(amount & 0xFFFF), hi = uint32_t((amount >> 16) & 0xFFFF);
  for (int i = 0; i < 4; i++)
    aw[i] = uint8_t(lo >> (8 * i));
  for (int i = 0; i < 4; i++)
    aw[4 + i] = uint8_t(hi >> (8 * i));
  std::array<uint8_t, 48> inner{}, expect{};
  specie_hash_h2(aw.data(), owner.data(), inner.data());
  specie_hash_h2(inner.data(), salt.data(), expect.data());
  CHECK_MSG(C == expect, "commit mirrors h2(h2(amount_word,owner),salt)");

  mock::engine_clear();
  CHECK(specie_engine_lookup(C.data()) == 0);
  mock::engine_insert(C.data());
  CHECK(specie_engine_lookup(C.data()) == 1);

  std::array<uint8_t, 48> owner_of_seed = keygen_owner(seed);
  CHECK(specie_wots_verify(owner_of_seed.data(), msg.data(), sig.data(), SPECIE_SIG_BYTES) == SPECIE_SIG_VALID);
  CHECK(specie_wots_verify(owner_of_seed.data(), msg.data(), sig.data(), 10) == SPECIE_SIG_INVALID);
  auto bad_owner = owner_of_seed;
  bad_owner[0] ^= 1;
  CHECK(specie_wots_verify(bad_owner.data(), msg.data(), sig.data(), SPECIE_SIG_BYTES) == SPECIE_SIG_INVALID);

  auto a = wots_sign(seed, msg);
  auto b = wots_sign(seed, msg);
  CHECK(a.size() == SPECIE_SIG_BYTES);
  CHECK_MSG(a == b, "stateless: same (seed,msg) -> same sig");
  CHECK_MSG(wots_sign(seed2, msg) != a, "different seed -> different sig");

  TU_DONE();
}
