// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Verify the address, digest and leaf before a wallet signature leaves the signer.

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

}
