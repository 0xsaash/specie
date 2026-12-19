// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Binding records shared by the local signing journal and encrypted backup.
#ifndef SPECIE_WALLET_BINDING_RECORD_HPP
#define SPECIE_WALLET_BINDING_RECORD_HPP

#include "specie/wallet/binding.h"

namespace specie::wallet {
struct BindingMerge {
  size_t added = 0;
  size_t completed = 0;
  std::vector<MergeConflict> conflicts;
  std::map<Path, Binding> updates;
  void apply_to(std::map<Path, Binding>& local);
};
BindingMerge stage_binding_records(const std::map<Path, Binding>& local, const std::map<Path, Binding>& incoming);
void append_signing_freezes(std::vector<uint8_t>& out, const SigningFreezes& freezes);
std::optional<SigningFreezes> read_signing_freezes(const uint8_t*& cursor, const uint8_t* end);
void record_recovery_path(RecoveryLeafMap& into, const Path& path);
void append_recovery_leaves(std::vector<uint8_t>& out, const RecoveryLeafMap& leaves);
std::optional<RecoveryLeafMap> read_recovery_leaves(const uint8_t* p, const uint8_t* end);
void validate_replay(const ReplayBlob& replay);
void validate_input_slots(const Binding& binding);
DelegatedCharge check_delegated_budget(const std::map<Path, Binding>& records,
                                       const DelegatedLimits& limits,
                                       uint64_t units,
                                       uint64_t now);
void append_binding_record(std::vector<uint8_t>& out, const Binding& binding);
std::optional<Binding> read_binding_record(const uint8_t*& cursor, const uint8_t* end);
}

#endif
