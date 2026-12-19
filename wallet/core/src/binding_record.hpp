// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Binding records shared by the local signing journal and encrypted backup.
#ifndef SPECIE_WALLET_BINDING_RECORD_HPP
#define SPECIE_WALLET_BINDING_RECORD_HPP

#include "specie/wallet/binding.h"

namespace specie::wallet {
void append_binding_record(std::vector<uint8_t>& out, const Binding& binding);
std::optional<Binding> read_binding_record(const uint8_t*& cursor, const uint8_t* end);
}

#endif
