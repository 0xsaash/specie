// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie_tx_digest: a C ABI over the node's canonical tx wire codec and digest.
// A pure passthrough: parse the wire bytes (specie::tx::Deserialize), then fold dig(tx)
// (specie::tx::Txid) bound to (network_id, height). It holds no crypto or format logic.
// It is separate from wallet_abi_shim.cpp so the lean signing-only specie_signer stays free of the tx
// layer; only consumers that reference specie_tx_digest (the Python functional shared lib) pull it in.

#include <tx/transaction.hpp>

#include <cstdint>
#include <cstring>
#include <vector>

// Writes the 48-byte dig(tx) of canonical tx bytes; returns 1 on success, -1 on any error.
extern "C" __attribute__((weak)) int32_t
specie_tx_digest(const uint8_t* tx_bytes, size_t len, uint32_t network_id, uint64_t height, uint8_t out_dig[48]) {
  if (out_dig == nullptr || (tx_bytes == nullptr && len != 0))
    return -1;
  std::vector<uint8_t> bytes(tx_bytes, tx_bytes + len);
  specie::tx::SpecieTransaction tx;
  if (!specie::tx::Deserialize(bytes, tx))
    return -1;
  specie::tx::Word d{};
  if (!specie::tx::Txid(tx, network_id, height, d))
    return -1;
  std::memcpy(out_dig, d.data(), 48);
  return 1;
}
