// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//
// VENDOR phase 3/4 — VendoredChainstate. The skeleton the KEEP-verbatim Bitcoin orchestration drops into,
// holding the members those functions name (m_chain, the work-sorted setBlockIndexCandidates), plus refs
// to the seam (VendorBlockManager §2, and a minimal chainman for m_best_invalid). The fork-choice cluster
// (FindMostWorkChain / TryAddBlockIndexCandidate / PruneBlockIndexCandidates) is forked VERBATIM from
// validation.cpp (3112–3174, 3723–3753) with ONLY the seam member-access adapted — this is where Bitcoin's
// work-sorted candidate set replaces Specie's leaf FindMostWorkCandidate.
//
// The cutover this was built toward was CLOSED as not needed (banked on branch `vendor-validation-cpp`),
// so the live CSM owns activation and always will unless that decision is revisited. This class is NOT
// dead code: it is the oracle in test/unit/chainstate/csm_vendor_differential_tests.cpp, which asserts
// Specie's fork choice picks the same tip as Bitcoin's verbatim code over a shared block index. Keep the
// bodies byte-faithful — that fidelity is the entire value of the test.

#ifndef SPECIE_CHAINSTATE_VENDOR_VENDORED_CHAINSTATE_HPP
#define SPECIE_CHAINSTATE_VENDOR_VENDORED_CHAINSTATE_HPP

#include <chain.h>                                   // grafted ::CBlockIndex / ::CChain / ::CBlockIndexWorkComparator
#include <sync.h>                                    // EXCLUSIVE_LOCKS_REQUIRED
#include <kernel/cs_main.h>                           // ::cs_main
#include <chainstate/vendor/block_manager_adapter.hpp>

#include <set>

namespace specie::chainstate::vendor {

// Minimal chainman seam — the fork-choice cluster touches only m_best_invalid (the highest-work block
// known to descend from an invalid one). Grows as later clusters are pasted (params/signals/notifications).
struct VendoredChainstateManager {
    ::CBlockIndex* m_best_invalid{nullptr};
};

// Specie has no assumeutxo; state is always VALID. Kept so TryAddBlockIndexCandidate's belt-and-suspenders
// `if (m_assumeutxo == Assumeutxo::INVALID) return;` compiles verbatim (the branch is never taken here).
enum class Assumeutxo { VALID, INVALID };

class VendoredChainstate {
public:
    VendoredChainstate(VendorBlockManager& blockman, VendoredChainstateManager& chainman)
        : m_blockman(blockman), m_chainman(chainman) {}

    // === KEEP-verbatim from validation.cpp (member-access shimmed only) ===
    ::CBlockIndex* FindMostWorkChain() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
    void TryAddBlockIndexCandidate(::CBlockIndex* pindex) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
    void PruneBlockIndexCandidates() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

    // Members the verbatim code names. m_chain is the vendored active chain (own, like Bitcoin Core Chainstate);
    // setBlockIndexCandidates is Bitcoin's work-sorted set (replaces Specie's leaf ActiveTipCandidates).
    ::CChain m_chain;
    std::set<::CBlockIndex*, ::CBlockIndexWorkComparator> setBlockIndexCandidates;
    VendorBlockManager& m_blockman;
    VendoredChainstateManager& m_chainman;
    Assumeutxo m_assumeutxo{Assumeutxo::VALID};

    // Assumeutxo background-sync target — Specie has none, so the verbatim TryAddBlockIndexCandidate's
    // `TargetBlock()` always yields nullptr (the "no target → add all heavier-than-tip" path).
    const ::CBlockIndex* TargetBlock() const { return nullptr; }
};

}  // namespace specie::chainstate::vendor

#endif  // SPECIE_CHAINSTATE_VENDOR_VENDORED_CHAINSTATE_HPP
