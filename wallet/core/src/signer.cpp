// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// One-time-key signing through the signature ABI.
// wots_sign makes a single call to specie_sig_sign that maps (seed, message) to the 7192-byte
// wire signature. The call is stateless and signs leaf 0 of the seed's tree.

#include "specie/wallet/signer.h"

#include <stdexcept>
#include <string>

#include "specie/wallet/abi.h"

namespace specie::wallet {

void verify_signed_leaf(const OwnerRoot& owner,
                        const Msg& msg,
                        uint64_t leaf,
                        const std::vector<uint8_t>& sig,
                        size_t reported_size) {
  if (reported_size != SPECIE_SIG_BYTES || sig.size() != SPECIE_SIG_BYTES)
    throw std::runtime_error("SIGNATURE_VERIFICATION_FAILED: invalid XMSS signature length");
  uint32_t signed_leaf = 0;
  for (int i = 0; i < 4; ++i)
    signed_leaf |= uint32_t(sig[SPECIE_SIG_LEAF_OFFSET + i]) << (8 * i);
  if (signed_leaf != leaf || specie_sig_verify(owner.data(), msg.data(), sig.data(), sig.size()) != SPECIE_SIG_VALID)
    throw std::runtime_error("SIGNATURE_VERIFICATION_FAILED: XMSS signature does not match the owner, digest and leaf");
}

std::vector<uint8_t> wots_sign(const Seed& seed, const Msg& msg) {
  // The key is one-time: callers must use a fresh address/seed per signature,
  // since signing two messages under one key discloses it.
  std::vector<uint8_t> sig(SPECIE_SIG_BYTES);
  size_t sig_len = sig.size();
  int32_t rc = specie_sig_sign(seed.data(), msg.data(), sig.data(), &sig_len);
  if (rc != SPECIE_SIG_VALID)
    throw std::runtime_error("wots_sign: ABI sign failed (rc=" + std::to_string(rc) + ")");
  OwnerRoot owner{};
  if (specie_sig_keygen(seed.data(), owner.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("wots_sign: cannot derive verification root");
  verify_signed_leaf(owner, msg, 0, sig, sig_len);
  return sig;
}

}
