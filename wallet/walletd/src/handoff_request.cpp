// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Authenticate the destination, network and account with the existing wallet record MAC.
#include "handoff_request.hpp"
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/wallet_mac.h"
#include <crypto/hex_base.h>
#include <util/strencodings.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
constexpr char REQUEST_MAGIC[8] = {'S', 'P', 'C', 'H', 'N', 'D', 'R', 'Q'};
constexpr size_t ID_HEX_LENGTH = 32;

std::vector<uint8_t> request_body(Network network, uint32_t account, const std::string& destination) {
  std::vector<uint8_t> body{static_cast<uint8_t>(network)};
  for (int shift = 0; shift < 32; shift += 8)
    body.push_back(static_cast<uint8_t>(account >> shift));
  body.insert(body.end(), destination.begin(), destination.end());
  return body;
}
}

bool valid_destination_id(const std::string& id) {
  return id.size() == ID_HEX_LENGTH && id.find_first_not_of("0123456789abcdef") == std::string::npos;
}

std::string make_handoff_request(const Bip39Seed& seed,
                                 Network network,
                                 uint32_t account,
                                 const std::string& destination) {
  if (!valid_destination_id(destination))
    throw std::invalid_argument("invalid receiver identity");
  auto body = request_body(network, account, destination);
  std::vector<uint8_t> record(std::begin(REQUEST_MAGIC), std::end(REQUEST_MAGIC));
  record.insert(record.end(), body.begin(), body.end());
  wallet_mac_append(record, [&](const Path& path) -> Seed {
    SecretSeed derived;
    if (specie_derive_seed(seed.data(), account, path.change, path.index, derived.data()) != 1)
      throw std::runtime_error("cannot derive receiver request key");
    return derived.array();
  });
  return HexStr(record);
}

bool verify_handoff_request(const WalletContext& source, const std::string& destination, const std::string& request) {
  if (!source.km || !valid_destination_id(destination))
    return false;
  const auto expected = request_body(source.net, source.account, destination);
  const size_t size = sizeof(REQUEST_MAGIC) + expected.size() + WALLET_MAC_LEN;
  if (request.size() != 2 * size)
    return false;
  auto bytes = TryParseHex<uint8_t>(request);
  if (!bytes || bytes->size() != size)
    return false;
  return marker_frame_read(std::move(*bytes), REQUEST_MAGIC, marker_seed_for(source)) == expected;
}
}
