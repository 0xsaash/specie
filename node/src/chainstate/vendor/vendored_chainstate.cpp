// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//
// FORKED VERBATIM from Bitcoin Core src/validation.cpp @ 27472a542c:
//   FindMostWorkChain          (3112–3162)
//   PruneBlockIndexCandidates  (3165–3174)
//   TryAddBlockIndexCandidate  (3723–3753)
// The ONLY edits vs Bitcoin Core: `Chainstate::` → `VendoredChainstate::`, `cs_main` → `::cs_main` (in
// TryAddBlockIndexCandidate only — Bitcoin Core already writes `::cs_main` in FindMostWorkChain), the
// namespace wrapper, and the PruneBlockIndexCandidates doc comment lifted from Bitcoin Core's validation.h.
// Every member-access path (m_chain, setBlockIndexCandidates, m_blockman.m_blocks_unlinked,
// m_chainman.m_best_invalid, m_assumeutxo, TargetBlock()) is supplied verbatim by VendoredChainstate (the
// seam). Do NOT "improve" these bodies — byte-fidelity to Bitcoin Core is the point (vendor, not re-derive).
//
// NOTHING ENFORCES THAT. ci/vendor_pin.manifest covers src/ledger/vendor/ + conformance/ only; no entry
// under src/chainstate/ exists, so a drift from Bitcoin Core here is caught by nobody. Verify by hand against
// a checkout at the pin — `git -C <bitcoin> show 27472a542c:src/validation.cpp | sed -n '3112,3162p'` and
// the two ranges above — and diff modulo the edits listed. Doing so confirms all three are exact today.

#include <chainstate/vendor/vendored_chainstate.hpp>

#include <cassert>
#include <set>
#include <utility>

namespace specie::chainstate::vendor {

CBlockIndex* VendoredChainstate::FindMostWorkChain()
{
    AssertLockHeld(::cs_main);
    do {
        CBlockIndex *pindexNew = nullptr;

        // Find the best candidate header.
        {
            std::set<CBlockIndex*, CBlockIndexWorkComparator>::reverse_iterator it = setBlockIndexCandidates.rbegin();
            if (it == setBlockIndexCandidates.rend())
                return nullptr;
            pindexNew = *it;
        }

        // Check whether all blocks on the path between the currently active chain and the candidate are valid.
        // Just going until the active chain is an optimization, as we know all blocks in it are valid already.
        bool fInvalidAncestor = false;
        for (CBlockIndex *pindexTest = pindexNew; pindexTest && !m_chain.Contains(*pindexTest); pindexTest = pindexTest->pprev) {
            assert(pindexTest->HaveNumChainTxs() || pindexTest->nHeight == 0);

            // Pruned nodes may have entries in setBlockIndexCandidates for
            // which block files have been deleted.  Remove those as candidates
            // for the most work chain if we come across them; we can't switch
            // to a chain unless we have all the non-active-chain parent blocks.
            bool fFailedChain = pindexTest->nStatus & BLOCK_FAILED_VALID;
            bool fMissingData = !(pindexTest->nStatus & BLOCK_HAVE_DATA);
            if (fFailedChain || fMissingData) {
                // Candidate chain is not usable (either invalid or missing data)
                if (fFailedChain && (m_chainman.m_best_invalid == nullptr || pindexNew->nChainWork > m_chainman.m_best_invalid->nChainWork)) {
                    m_chainman.m_best_invalid = pindexNew;
                }
                // Remove the entire chain from the set.
                for (CBlockIndex *pindexFailed = pindexNew; pindexFailed != pindexTest; pindexFailed = pindexFailed->pprev) {
                    if (fMissingData && !fFailedChain) {
                        // If we're missing data and not a descendant of an invalid block,
                        // then add back to m_blocks_unlinked, so that if the block arrives in the future
                        // we can try adding to setBlockIndexCandidates again.
                        m_blockman.m_blocks_unlinked.insert(
                            std::make_pair(pindexFailed->pprev, pindexFailed));
                    }
                    setBlockIndexCandidates.erase(pindexFailed);
                }
                setBlockIndexCandidates.erase(pindexTest);
                fInvalidAncestor = true;
                break;
            }
        }
        if (!fInvalidAncestor)
            return pindexNew;
    } while(true);
}

/** Delete all entries in setBlockIndexCandidates that are worse than the current tip. */
void VendoredChainstate::PruneBlockIndexCandidates() {
    // Note that we can't delete the current block itself, as we may need to return to it later in case a
    // reorganization to a better block fails.
    std::set<CBlockIndex*, CBlockIndexWorkComparator>::iterator it = setBlockIndexCandidates.begin();
    while (it != setBlockIndexCandidates.end() && setBlockIndexCandidates.value_comp()(*it, m_chain.Tip())) {
        setBlockIndexCandidates.erase(it++);
    }
    // Either the current tip or a successor of it we're working towards is left in setBlockIndexCandidates.
    assert(!setBlockIndexCandidates.empty());
}

void VendoredChainstate::TryAddBlockIndexCandidate(CBlockIndex* pindex)
{
    AssertLockHeld(::cs_main);

    // Do not continue building a chainstate that is based on an invalid
    // snapshot. This is a belt-and-suspenders type of check because if an
    // invalid snapshot is loaded, the node will shut down to force a manual
    // intervention. But it is good to handle this case correctly regardless.
    if (m_assumeutxo == Assumeutxo::INVALID) {
        return;
    }

    // The block only is a candidate for the most-work-chain if it has the same
    // or more work than our current tip.
    if (m_chain.Tip() != nullptr && setBlockIndexCandidates.value_comp()(pindex, m_chain.Tip())) {
        return;
    }

    const CBlockIndex* target_block{TargetBlock()};
    if (!target_block) {
        // If no specific target block, add all entries that have more
        // work than the tip.
        setBlockIndexCandidates.insert(pindex);
    } else {
        // If there is a target block, only consider connecting blocks
        // towards the target block.
        if (target_block->GetAncestor(pindex->nHeight) == pindex) {
            setBlockIndexCandidates.insert(pindex);
        }
    }
}

}  // namespace specie::chainstate::vendor
