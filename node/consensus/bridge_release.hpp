// Bridge-in release core (spec rule:bridgein, rule:transition): the C++ state-mutation layer for a
// block's op-type-4 releases, composing the registry (balance) and nullifier components.
// A release is validated against the running registry per chain: the chain is registered and its
// balance covers the gross debit (in block order, so a same-block lock can fund it). Each nullifier
// is spliced against the carried nullifier root; application is atomic. Mirrors bridge_release.rs.
// The proof, the dust floor and the per-release cap are checked by the Rust stateless accept C-ABI,
// and at connect by the aggregate proof (rule:aggproof); none of that is repeated here.
// Ramp guard (rule:releaseheight): at height <= AGG_LAG there is no covering aggregate, so
// releases are rejected at admission/parsing and by the fold; this state-mutation helper applies
// nothing and returns Ok as a defensive no-op if ever called at a ramp height.
#pragma once
#include <cstdint>
#include <map>
#include <vector>
#include "registry_tree.hpp"
#include "nullifier_tree.hpp"
#include "ledger.hpp"

namespace specie_core {

struct Release {
  W12 chain_id;
  uint64_t amount;
  W12 nf;
};

// Reject reasons; InactivePool is a reserved ordinal that is never raised.
enum class ReleaseError { Ok, NotRegistered, InactivePool, ReserveUnderflow, ReplayedNullifier };

// spec: rule:releaseheight
// Applies a block's releases in canonical order, atomically; defensive no-op at height <= AGG_LAG
// (ramp releases are rejected upstream at admission/parsing and by the fold).
inline ReleaseError apply_releases(RegistryTree& registry,
                                   NullifierTree& nullifier,
                                   const std::vector<Release>& releases,
                                   uint64_t height) {
  if (height <= AGG_LAG)
    return ReleaseError::Ok;

  for (const auto& r : releases) {
    SPECIE_ENSURE(is_canonical(r.chain_id),
                  "apply_releases: non-canonical chain_id limb (>= p) -- consensus input violation");
    SPECIE_ENSURE(is_canonical(r.nf), "apply_releases: non-canonical nf limb (>= p) -- consensus input violation");
  }

  size_t r_cp = registry.checkpoint();
  size_t n_cp = nullifier.checkpoint();

  ReleaseError err = ReleaseError::Ok;
  std::map<W12, uint64_t> per_chain;
  for (auto& r : releases) {
    uint64_t& s = per_chain[r.chain_id];
    SPECIE_ENSURE(s <= UINT64_MAX - r.amount, "apply_releases: per-chain release sum overflows u64");
    s += r.amount;
  }
  for (auto& kv : per_chain) {
    if (!registry.contains(kv.first)) {
      err = ReleaseError::NotRegistered;
      break;
    }
    uint64_t bal = registry.balance(kv.first);
    if (bal < kv.second) {
      err = ReleaseError::ReserveUnderflow;
      break;
    }
  }
  if (err == ReleaseError::Ok)
    for (auto& r : releases) {
      if (nullifier.insert(r.chain_id, r.nf) == UINT64_MAX) {
        err = ReleaseError::ReplayedNullifier;
        break;
      }
      if (registry.debit(r.chain_id, r.amount) != RegistryTree::Err::Ok) {
        err = ReleaseError::ReserveUnderflow;
        break;
      }
    }

  if (err != ReleaseError::Ok) {
    nullifier.revert_to(n_cp);
    registry.revert_to(r_cp);
  }
  return err;
}

}
