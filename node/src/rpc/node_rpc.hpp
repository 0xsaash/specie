// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Registers the Specie node's JSON-RPC methods on a CRPCTable.
// Specie defines its own method set rather than Bitcoin's RegisterAllCoreRPCCommands, which would
// pull in the whole node, validation and wallet RPC surface. Methods reach the live node through
// JSONRPCRequest.context (a std::any holding a specie::node::NodeContext*), set per request by
// the HTTP RPC layer. A few reply builders are exposed so tests can check complete responses.

#ifndef SPECIE_RPC_NODE_RPC_HPP
#define SPECIE_RPC_NODE_RPC_HPP

#include <node/frontier_follower.hpp>
#include <chainstate/block_submit_outcome.h>
#include <consensus/history_w24.hpp>
#include <univalue.h>

#include <cstdint>
#include <string>

class CRPCTable;

namespace node {
class Warnings;
}

namespace specie::node {
class NodeContext;
}

namespace specie::rpc {

// Appends the Specie node RPC methods to the table; call once at startup.
void RegisterNodeRpc(CRPCTable& t);

// Registers the vendored net RPC methods and wraps getnetworkinfo so its warnings field uses
// BuildWarnings, keeping getblockchaininfo, getmininginfo, getnetworkinfo and specie-cli -getinfo
// on one warning surface. -deprecatedrpc=warnings affects only getnetworkinfo (returning a single
// string there); getblockchaininfo and getmininginfo always return arrays.
void RegisterNetRpc(CRPCTable& t);

// Unified warning builder shared by getblockchaininfo, getmininginfo and getnetworkinfo.
// Combines the node::Warnings store with Specie's anchor-conflict and proof-starvation conditions.
// When use_deprecated is true (used only by getnetworkinfo under -deprecatedrpc=warnings), returns
// the latest warning as a single string (or "" if none).
UniValue BuildWarnings(specie::node::NodeContext* unode, const ::node::Warnings* warnings, bool use_deprecated = false);

// Corrupt is an RPC error, never present:false: a torn tree state means status unknown,
// not absence.
// Builds the getmembershipproof reply, or throws a JSON-RPC error for a non-Ok outcome.
UniValue BuildMembershipResponse(specie::node::FrontierFollower::ProofOutcome outcome,
                                 const specie::ledger::MembershipProof& proof,
                                 int64_t height,
                                 const std::string& blockhash = {});

// Maps a block-submit outcome to submitblock's result string, throwing only for node-side faults.
UniValue SubmitBlockReply(specie::chainstate::BlockSubmitOutcome outcome);

// Not the fold ABI wire, which packs limbs little-endian. To convert, reverse bytes within
// each 4-byte limb and keep limb order.
// Renders a history word as 96 hex chars, 12 big-endian limbs (display form, not the fold ABI wire).
std::string HistWordToHex(const specie_core::W12& w);

}

#endif
