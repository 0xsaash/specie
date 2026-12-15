// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.

#include <chainstate/vendor/block_manager_adapter.hpp>

#include <ledger/payload_root.hpp>   // specie::ledger::ComputePayloadRoot
#include <tx/transaction.hpp>           // specie::tx::BlockBody / DeserializeBlockBody

#include <cassert>
#include <cstring>

namespace specie::chainstate::vendor {

bool VendorBlockManager::ReadBody(const ::CBlockIndex& index, std::vector<uint8_t>& body_out) const
{
    AssertLockHeld(::cs_main);
    if (!(index.nStatus & BLOCK_HAVE_DATA)) return false;       // no durable body for this block
    const FlatFilePos pos = index.GetBlockPos();
    if (pos.IsNull()) return false;
    if (!m_bodies.ReadBody(pos, body_out)) return false;        // torn/missing record

    // I5 (harness): the body on disk must be the one the header commits to. Deserialize + recompute the
    // payloadRoot and assert it equals the index entry's. A mismatch means BodyStore handed back a body
    // that doesn't belong to this index entry (a position/index glue bug) — surface it, don't connect it.
    specie::tx::BlockBody bb;
    const bool parsed = specie::tx::DeserializeBlockBody(body_out, bb);
    assert(parsed && "VendorBlockManager::ReadBody — durable body failed to deserialize (glue bug)");
    if (parsed) {
        const auto pr = specie::ledger::ComputePayloadRoot(bb);
        const bool match = (std::memcmp(pr.data(), index.payloadRoot.begin(), 32) == 0);
        assert(match && "VendorBlockManager::ReadBody — on-disk body payloadRoot != index entry (glue bug)");
        if (!match) return false;
    }
    return parsed;
}

FlatFilePos VendorBlockManager::WriteBody(std::span<const uint8_t> body)
{
    const FlatFilePos pos = m_bodies.WriteBody(body);
#ifndef NDEBUG
    // I6 (harness): read-after-write returns the exact bytes.
    if (!pos.IsNull()) {
        std::vector<uint8_t> back;
        const bool ok = m_bodies.ReadBody(pos, back);
        assert(ok && "VendorBlockManager::WriteBody — read-after-write failed");
        assert(back.size() == body.size() &&
               std::memcmp(back.data(), body.data(), back.size()) == 0 &&
               "VendorBlockManager::WriteBody — read-after-write bytes differ (glue bug)");
    }
#endif
    return pos;
}

}  // namespace specie::chainstate::vendor
