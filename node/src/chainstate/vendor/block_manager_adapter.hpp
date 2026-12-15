// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//
// VENDOR SEAM §2 — VendorBlockManager. Bitcoin Core's chain orchestration (validation.cpp) is written
// against node::BlockManager; Specie's chainstate::BlockManager supplies the index half but NOT the block
// bodies (those live in BodyStore) nor the index-maintenance members the orchestration touches. This
// adapter supplies the missing surface by WRAPPING chainstate::BlockManager (the index) + BodyStore (the
// bodies), leaving the live CSM's BlockManager untouched.
//
// WHAT THIS IS FOR, TODAY. The validation.cpp cutover this seam was built toward was CLOSED as not needed
// (banked on branch `vendor-validation-cpp`), so nothing in production constructs a VendorBlockManager.
// The seam is not dead code, though: it is the DIFFERENTIAL ORACLE. test/unit/chainstate/
// csm_vendor_differential_tests.cpp drives Specie's real ChainstateManager, then rebuilds the candidate set
// from the SHARED index using Bitcoin's VERBATIM TryAddBlockIndexCandidate/FindMostWorkChain and asserts
// both pick the same tip. That is the whole value — the oracle is Bitcoin's own fork-choice rather than a
// model of it — and it is why the vendored bodies must stay byte-faithful. Read the phase numbering below
// as the historical plan it is, not as pending work.
//
// HARNESS, not wrapper: the body↔index bridge ASSERTS Specie's glue:
//   ReadBody  → I5: the body on disk at the index's FlatFilePos deserializes to a block whose
//               ComputePayloadRoot equals the index entry's payloadRoot (the header commits to the body
//               it actually stores). A mismatch = a BodyStore/index glue bug → trip.
//   WriteBody → I6: read-after-write returns the exact bytes (debug round-trip).
//
// Layering note: the chainindex layer works on the grafted ::CBlockIndex + body BYTES, never the net-layer
// shim CBlock (292-byte header + m_specie_body). So this adapter is body-level. Bitcoin Core's
// ReadBlock(CBlock&, const CBlockIndex&) — which just assembles a CBlock from the header + these bytes —
// was to be added with the verbatim ConnectTip; that paste never happened, so it does not exist here.

#ifndef SPECIE_CHAINSTATE_VENDOR_BLOCK_MANAGER_ADAPTER_HPP
#define SPECIE_CHAINSTATE_VENDOR_BLOCK_MANAGER_ADAPTER_HPP

#include <chain.h>                       // grafted ::CBlockIndex / ::CBlockHeader
#include <flatfile.h>                    // FlatFilePos
#include <sync.h>                        // EXCLUSIVE_LOCKS_REQUIRED
#include <kernel/cs_main.h>              // ::cs_main (the ::CBlockIndex accessors assert it)
#include <chainstate/block_manager.hpp>  // specie::chainstate::BlockManager (the index)
#include <chainstate/body_store.hpp>     // specie::chainstate::BodyStore (the bodies)

#include <cstdint>
#include <map>
#include <set>
#include <span>
#include <vector>

namespace specie::chainstate::vendor {

class VendorBlockManager {
public:
    VendorBlockManager(specie::chainstate::BlockManager& index, specie::chainstate::BodyStore& bodies)
        : m_index(index), m_bodies(bodies) {}

    // --- index half: delegate to chainstate::BlockManager ---
    ::CBlockIndex* LookupBlockIndex(const uint256& hash) { return m_index.LookupBlockIndex(hash); }
    const ::CBlockIndex* LookupBlockIndex(const uint256& hash) const { return m_index.LookupBlockIndex(hash); }
    ::CBlockIndex* AddToBlockIndex(const ::CBlockHeader& header) { return m_index.AddToBlockIndex(header); }
    std::map<uint256, ::CBlockIndex>& BlockIndexMap() { return m_index.GetMutableBlockIndex(); }
    const std::map<uint256, ::CBlockIndex>& BlockIndexMap() const { return m_index.GetBlockIndex(); }

    // --- body half: BodyStore, with the I5/I6 harness asserts ---
    // Read the block body for `index` from disk; returns false if the index has no durable body
    // (BLOCK_HAVE_DATA unset / null pos / read fail). On success asserts I5 (payloadRoot match).
    bool ReadBody(const ::CBlockIndex& index, std::vector<uint8_t>& body_out) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
    // Append a body to blk*.dat; returns its position. Debug-asserts I6 (read-back equals input).
    FlatFilePos WriteBody(std::span<const uint8_t> body);

    // --- index-maintenance members the verbatim orchestration references by name (node::BlockManager
    //     has these public; the verbatim code touches them directly). ---
    // Body-first descendants awaiting a data-less parent (Bitcoin Core m_blocks_unlinked). LIVE: the vendored
    // FindMostWorkChain inserts into THIS one, and the differential test clears it between rounds. Specie's
    // realign added an equivalent to the CSM; the two are separate instances, deliberately.
    std::multimap<::CBlockIndex*, ::CBlockIndex*> m_blocks_unlinked;

    // The two below have NO references — not from the vendored bodies, not from the differential test.
    // They were declared for a validation.cpp paste that was closed as not needed, so "kept so the verbatim
    // code compiles" is no longer why they are here. Leave them only as the seam's shape for a future
    // re-attempt; do not read a declaration here as evidence that anything maintains the field.
    //
    // Bitcoin Core: index entries whose on-disk record is stale, flushed in batch by FlushStateToDisk. Specie
    // persists each entry through the commit sink at C5/§5.3, so Bitcoin Core's batching has no analogue here.
    std::set<::CBlockIndex*> m_dirty_blockindex;
    // Bitcoin Core m_blockman.m_best_header — highest-work valid header. Specie keeps the real one on the CSM.
    ::CBlockIndex* m_best_header{nullptr};

    // m_prune_locks / m_blockfiles_indexed (Bitcoin Core pruning/reindex state) are absent by design — Specie has
    // no pruning, and nothing vendored here needs them.

private:
    specie::chainstate::BlockManager& m_index;
    specie::chainstate::BodyStore& m_bodies;
};

}  // namespace specie::chainstate::vendor

#endif  // SPECIE_CHAINSTATE_VENDOR_BLOCK_MANAGER_ADAPTER_HPP
