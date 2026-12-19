// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include "specie/wallet/recovery_approval.h"

namespace specie::wallet {
std::vector<uint8_t> native_recovery_signature(const ReservedRecoveryLeaf& reservation);
}
