// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coverage-guided fuzzer that drives peer-supplied block bodies through consensus validation.
// Bytes that parse via DeserializeBlockBody go through PrescreenBody, the structural checks
// BlockCommit::Connect runs before the ledger (bridge-op ceiling, bridge position, expiry, release
// height, registration envelope), and then to specie_ledger_check_block_view with the view built by
// BuildLedgerBlockView, the node's own body-to-ledger mapping. Signatures are not verified here.
// Input: a 5-byte prefix, then the block body. Bytes 0-1 (u16 LE) give the height minus one, bytes
// 2-3 (u16 LE) the base fee, byte 4 the prior bridge state (bit 0: the node has one, so the ledger
// gets its registry and the bridge apply runs; bit 1: every chain the body's locks and releases name
// is registered; bit 2: each such chain's reserve holds exactly its releases' gross; bit 3: one unit
// less).
// Oracles, for every input: (1) no crash or UB; (2) a parseable body never yields a negative
// (local-fault) return, since a caller would halt instead of rejecting; (3) validating the same view
// twice gives the same verdict and sub-code, so honest nodes cannot disagree on a block; (4) for a
// block the ledger accepts, the bridge apply is deterministic and reverting it restores the bridge
// state root.
// Built and run by ci/block_validate_fuzz.sh with a libFuzzer-capable clang.
#include <chainstate/block_prescreen.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/ledger_block_view.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>
#include <util/fs_helpers.h>

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <span>
#include <vector>

namespace {

struct Oracle {
  std::set<std::vector<uint8_t>> live;
};

int32_t IsLive(const uint8_t* commitment48, void* ctx) {
  auto* o = static_cast<Oracle*>(ctx);
  return o->live.count(std::vector<uint8_t>(commitment48, commitment48 + 48)) ? 1 : 0;
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  uint64_t height = 1, base_fee = 0;
  uint8_t reg_flags = 0;
  if (size >= 5) {
    height = 1u + (static_cast<uint64_t>(data[0]) | (static_cast<uint64_t>(data[1]) << 8));
    base_fee = static_cast<uint64_t>(data[2]) | (static_cast<uint64_t>(data[3]) << 8);
    reg_flags = data[4];
    data += 5;
    size -= 5;
  }

  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(std::span<const uint8_t>(data, size), bb))
    return 0;
  if (specie::chainstate::PrescreenBody(bb, height) != specie::chainstate::Prescreen::Ok)
    return 0;

  Oracle oracle;
  for (const auto& tx : bb.txs) {
    for (const auto& in : tx.inputs) {
      specie::tx::Word c{};
      if (!specie::tx::Commitment(in.amount, in.owner, in.salt, c))
        continue;
      oracle.live.insert(std::vector<uint8_t>(c.begin(), c.end()));
    }
  }

  // Prior bridge state, steered by byte 4 of the prefix. A node without bridge state passes no
  // registry to the ledger and skips the bridge apply.
  std::map<specie::tx::Word, uint64_t> chains;
  for (const auto& t : bb.txs)
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK && specie::tx::IsCanonicalWord(t.chain_id))
      chains.emplace(t.chain_id, 0);
  for (const auto& r : bb.releases)
    if (specie::tx::IsCanonicalWord(r.chain_id))
      chains[r.chain_id] += r.gross;
  auto seed_bridge = [&](specie::chainstate::BridgeState& b) {
    for (const auto& [cid, need] : chains) {
      if (reg_flags & 2u)
        b.RegisterChain(cid, specie::tx::Word{});
      if ((reg_flags & 4u) && need > 0)
        b.CreditReserve(cid, (reg_flags & 8u) ? need - 1 : need);
    }
  };
  specie::chainstate::BridgeState bridge;
  seed_bridge(bridge);
  const bool with_bridge = (reg_flags & 1u) != 0;
  const void* reg = with_bridge ? &bridge.Registry() : nullptr;

  const uint64_t total_release_fees = specie::chainstate::TotalReleaseFees(bb, height);

  specie::chainstate::LedgerBlockView lview;
  specie::chainstate::BuildLedgerBlockView(bb, height, lview);
  const SpecieBlockView view = lview.view();

  int32_t sub_a = 0;
  const int32_t rc_a =
      specie_ledger_check_block_view(&view, height, base_fee, IsLive, &oracle, &sub_a, reg, total_release_fees);
  assert(rc_a >= 0 && "the ABI returned a LOCAL FAULT for a parseable body: a peer could halt a node");

  int32_t sub_b = 0;
  const int32_t rc_b =
      specie_ledger_check_block_view(&view, height, base_fee, IsLive, &oracle, &sub_b, reg, total_release_fees);
  assert(rc_a == rc_b && sub_a == sub_b && "validation is not deterministic on one view");
  if (rc_a != 0 || !with_bridge)
    return 0;

  // The bridge apply that BlockCommit::Connect runs after the ledger accepts, on regtest terms (no
  // release-proof verifier). Applying the block to two identical states must agree, and reverting to
  // the checkpoint must restore the state root.
  const specie::tx::Word root0 = bridge.BridgeStateRoot();
  specie::chainstate::BridgeState twin;
  seed_bridge(twin);
  assert(twin.BridgeStateRoot() == root0 && "the same bridge setup gave two different roots");

  const auto fee_burned = specie::chainstate::BridgeState::BurnedFeeAt(base_fee, height);
  const auto mark = bridge.Checkpoint();
  const auto e1 = bridge.ApplyBlock(bb, fee_burned, height);
  const auto e2 = twin.ApplyBlock(bb, fee_burned, height);
  assert(e1 == e2 && "bridge apply is not deterministic");
  assert(bridge.BridgeStateRoot() == twin.BridgeStateRoot() && "bridge apply left two copies with different roots");
  bridge.RevertTo(mark);
  assert(bridge.BridgeStateRoot() == root0 && "reverting a bridge apply did not restore the state root");

  return 0;
}

// BridgeState links the durable-state helpers; the fuzzer runs it in memory only, so reaching them is a bug.
bool FileCommit(FILE*) {
  std::abort();
}
void DirectoryCommit(const fs::path&) {
  std::abort();
}
