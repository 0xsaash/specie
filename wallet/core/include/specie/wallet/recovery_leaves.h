// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Observed or reserved recovery-band indices for one wallet account.
#ifndef SPECIE_WALLET_RECOVERY_LEAVES_H
#define SPECIE_WALLET_RECOVERY_LEAVES_H
#include "specie/wallet/leaf_cursor.h"
#include <bitset>
#include <map>
#include <utility>
namespace specie::wallet {
// An index into the 16,384-leaf recovery band. A clear bit only means no use was observed.
using RecoveryLeafSet = std::bitset<LEAF_CAPACITY - DISASTER_LEAF_BEGIN>;

using RecoveryLeafMap = std::map<std::pair<uint32_t, uint32_t>, RecoveryLeafSet>;
// Select a uniformly random unset index in the disaster band; fail when none remain.
uint32_t sample_recovery_leaf(const RecoveryLeafSet& used);
// Merge without clearing previously observed leaves. Return whether the destination grew.
bool merge_recovery_leaves(RecoveryLeafMap& into, const RecoveryLeafMap& incoming);
}
#endif
