// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include "specie/wallet/recovery_journal.h"
#include "specie/wallet/tx.h"
#include <utility>

namespace specie::wallet {
class BindOnceSigner;
enum class RecoveryUse { First, Resume, BlindRepeat, Unverified };

// Only the bind-once signer can construct this after checking a durable recovery binding.
// A native backend can build the authentication path directly for this exact digest and leaf.
class ReservedRecoveryLeaf {
  friend class BindOnceSigner;
  friend std::vector<uint8_t> native_recovery_signature(const ReservedRecoveryLeaf&);
  ReservedRecoveryLeaf(const Seed& seed, const Msg& digest, uint32_t leaf)
      : seed_(seed), digest_(digest), leaf_(leaf) {}
  const Seed& seed_;
  const Msg& digest_;
  const uint32_t leaf_;

public:
  ReservedRecoveryLeaf(const ReservedRecoveryLeaf&) = delete;
};
using RecoveryBackend = std::vector<uint8_t> (*)(const ReservedRecoveryLeaf&);

// Operator frontends issue a single-use approval after displaying the transaction.
// The transaction digest, placed inputs and quoted height bind it to one signer and one review.
class RecoveryApproval {
  friend class RecoveryOperator;
  friend class BindOnceSigner;
  RecoveryApproval(const BindOnceSigner* signer, RecoveryUse use, RecoveryHash terms, RecoveryHash request)
      : signer_(signer), use_(use), terms_(terms), request_(request) {}
  const BindOnceSigner* signer_;
  RecoveryUse use_;
  RecoveryHash terms_;
  RecoveryHash request_;

public:
  RecoveryApproval(RecoveryApproval&& other) noexcept
      : signer_(std::exchange(other.signer_, nullptr)), use_(other.use_), terms_(other.terms_),
        request_(other.request_) {}
  RecoveryApproval(const RecoveryApproval&) = delete;
  RecoveryApproval& operator=(const RecoveryApproval&) = delete;
};

class RecoveryOperator {
protected:
  static RecoveryApproval confirmed(const BindOnceSigner* signer,
                                    RecoveryUse use,
                                    const Tx& tx,
                                    const Hash& digest,
                                    uint64_t tip,
                                    const RecoveryHash& request);
};
}
