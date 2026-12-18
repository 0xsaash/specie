// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the block state-transition derivation: canonical op list, state-tree effects,
// executionRoot fold and bridge-op digest. def:execroot rule:releaseheight
// It reuses the vendored op_leaf and execution_digest so the node and the prover share one
// authority for each leaf. Tx-sourced bridge ops interleave in transaction order; payload-sourced
// releases trail; the order affects only executionRoot, not the state set.

#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/exec_root.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/ledger.hpp>

#include <cstdint>
#include <set>

namespace specie::chainstate {

using specie::tx::Word;

namespace {
// An explicit predicate, not op_type < 3: op-4 release inserts the released coin into the
// state tree. A threshold would drop it from effects while executionRoot still folds it.
constexpr bool TouchesStateTree(uint32_t op_type) {
  return op_type == specie::consensus::OP_INPUT_DELETE || op_type == specie::consensus::OP_OUTPUT_INSERT ||
         op_type == specie::consensus::OP_COINBASE_INSERT || op_type == specie::consensus::OP_BRIDGE_RELEASE;
}

static_assert(specie::consensus::OP_INPUT_DELETE == 0 && specie::consensus::OP_OUTPUT_INSERT == 1 &&
                  specie::consensus::OP_COINBASE_INSERT == 2,
              "the ordinary op-types are consensus-numbered; the effects encoding and the op-digest share them");
static_assert(!TouchesStateTree(specie::consensus::OP_BRIDGE_LOCK_RESERVE) &&
                  !TouchesStateTree(specie::consensus::OP_BRIDGE_REGISTER),
              "lock and register are registry-only — folding them into the effects batch would insert a coin "
              "that does not exist");
static_assert(TouchesStateTree(specie::consensus::OP_BRIDGE_RELEASE),
              "op-4 MUST reach the effects batch: it materialises the released coin in S, and omitting it "
              "makes executionRoot and stateRoot describe different blocks");
bool AppendBodyOps(const specie::tx::BlockBody& bb,
                   uint64_t height,
                   bool include_coin_ops,
                   std::vector<TransitionOp>& out) {
  Word c{};
  uint32_t txi = 0;
  for (const auto& t : bb.txs) {
    ++txi;
    if (include_coin_ops) {
      for (const auto& in : t.inputs) {
        if (!specie::tx::Commitment(in.amount, in.owner, in.salt, c))
          return false;
        out.push_back({specie::consensus::OP_INPUT_DELETE, c, {}, txi, in.index});
      }
      for (const auto& o : t.outputs) {
        if (!specie::tx::Commitment(o.amount, o.owner, o.salt, c))
          return false;
        out.push_back({specie::consensus::OP_OUTPUT_INSERT, c, {}, txi, o.index});
      }
    }
    // spec: def:execroot
    // Fold each bridge op at its own tx_index, not in a trailing loop; a suffix of several bridge
    // txs would otherwise share one index and the fold would disagree with this builder.
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) {
      out.push_back({specie::consensus::OP_BRIDGE_LOCK_RESERVE,
                     specie::tx::LockWord(t.a_lock),
                     t.derived_mint_commitment(),
                     txi,
                     0,
                     t.a_lock});
    } else if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER) {
      const specie::tx::Word cid = specie::tx::RegParamsChainId(t.reg_params);
      out.push_back({specie::consensus::OP_BRIDGE_REGISTER, cid, cid, txi});
    }
  }
  // spec: def:execroot, rule:releaseheight
  if (height > static_cast<uint64_t>(specie::consensus::AGG_LAG)) {
    for (const auto& r : bb.releases) {
      specie::consensus::ReleaseEffect eff;
      if (specie::consensus::CheckRelease(r, height, eff) != specie::consensus::ReleaseGateError::Ok)
        return false;
      out.push_back({specie::consensus::OP_BRIDGE_RELEASE, eff.coin, r.nf, txi, r.index, r.gross});
    }
  }
  return true;
}
}

bool BuildBlockOps(const std::vector<Word>& matured_cb,
                   const specie::tx::BlockBody& bb,
                   uint64_t height,
                   std::vector<TransitionOp>& out) {
  out.clear();
  // spec: def:execroot, def:bodygrammar
  if (matured_cb.size() > specie_core::MAXCB || bb.matured_slots.size() != matured_cb.size())
    return false;
  out.reserve(matured_cb.size() + bb.txs.size() * 2);
  for (size_t j = 0; j < matured_cb.size(); ++j)
    out.push_back({specie::consensus::OP_COINBASE_INSERT, matured_cb[j], {}, 0, bb.matured_slots[j]});
  return AppendBodyOps(bb, height, true, out);
}

bool BuildBridgeOps(const specie::tx::BlockBody& bb, uint64_t height, std::vector<TransitionOp>& out) {
  out.clear();
  return AppendBodyOps(bb, height, false, out);
}

bool AssignPlacement(specie::tx::BlockBody& bb,
                     const specie::ledger::ICoinState& view,
                     size_t n_matured,
                     uint64_t height) {
  specie::tx::Word c{};
  std::set<uint64_t> used;
  for (auto& t : bb.txs)
    for (auto& in : t.inputs) {
      if (!specie::tx::Commitment(in.amount, in.owner, in.salt, c))
        return false;
      std::vector<uint64_t> slots;
      if (!view.LiveSlots(c.data(), slots))
        return false;
      bool placed = false;
      for (uint64_t s : slots) {
        if (used.insert(s).second) {
          in.index = static_cast<uint32_t>(s);
          placed = true;
          break;
        }
      }
      if (!placed)
        return false;
    }
  size_t n_out = 0;
  for (const auto& t : bb.txs)
    n_out += t.outputs.size();
  const bool post_ramp = height > static_cast<uint64_t>(specie::consensus::AGG_LAG);
  const size_t n_rel = post_ramp ? bb.releases.size() : 0;
  std::vector<uint64_t> slots;
  if (!view.PeekCreates(n_matured + n_out + n_rel, slots))
    return false;
  size_t k = 0;
  bb.matured_slots.clear();
  bb.matured_slots.reserve(n_matured);
  for (size_t j = 0; j < n_matured; ++j)
    bb.matured_slots.push_back(static_cast<uint32_t>(slots[k++]));
  for (auto& t : bb.txs)
    for (auto& o : t.outputs)
      o.index = static_cast<uint32_t>(slots[k++]);
  if (post_ramp)
    for (auto& r : bb.releases)
      r.index = static_cast<uint32_t>(slots[k++]);
  return true;
}

bool BuildPlacedBlock(const std::vector<TransitionOp>& ops, specie::ledger::PlacedBlock& out) {
  out = specie::ledger::PlacedBlock{};
  int cur_idx = -1;
  uint32_t cur_txi = 0;
  std::vector<std::pair<Word, uint64_t>> releases;
  auto tx_for = [&](uint32_t txi) -> specie::ledger::PlacedBlock::Tx& {
    if (cur_idx < 0 || txi != cur_txi) {
      out.txs.emplace_back();
      cur_idx = static_cast<int>(out.txs.size()) - 1;
      cur_txi = txi;
    }
    return out.txs[static_cast<size_t>(cur_idx)];
  };
  for (const auto& op : ops) {
    if (op.op_type == specie::consensus::OP_COINBASE_INSERT) {
      out.coinbase_matured.push_back({op.commitment, op.index});
    } else if (op.op_type == specie::consensus::OP_INPUT_DELETE) {
      tx_for(op.tx_index).inputs.push_back({op.commitment, op.index});
    } else if (op.op_type == specie::consensus::OP_OUTPUT_INSERT) {
      tx_for(op.tx_index).outputs.push_back({op.commitment, op.index});
    } else if (op.op_type == specie::consensus::OP_BRIDGE_RELEASE) {
      releases.push_back({op.commitment, op.index});
    }
  }
  if (!releases.empty()) {
    out.txs.emplace_back();
    out.txs.back().outputs = std::move(releases);
  }
  return true;
}

void SerializeEffects(const std::vector<TransitionOp>& ops, std::vector<uint8_t>& out) {
  out.clear();
  uint32_t n = 0;
  for (const auto& op : ops)
    if (TouchesStateTree(op.op_type))
      ++n;
  uint8_t cnt[4];
  for (int i = 0; i < 4; ++i)
    cnt[i] = static_cast<uint8_t>((n >> (8 * i)) & 0xff);
  out.insert(out.end(), cnt, cnt + 4);
  for (const auto& op : ops) {
    if (!TouchesStateTree(op.op_type))
      continue;
    out.push_back(op.op_type == specie::consensus::OP_INPUT_DELETE ? 0x01 : 0x00);
    out.insert(out.end(), op.commitment.begin(), op.commitment.end());
  }
}

void SerializeEffectIndices(const std::vector<TransitionOp>& ops, std::vector<uint64_t>& out) {
  out.clear();
  for (const auto& op : ops) {
    if (!TouchesStateTree(op.op_type))
      continue;
    out.push_back(static_cast<uint64_t>(op.index));
  }
}

Word ComputeExecutionRoot(const std::vector<TransitionOp>& ops, uint64_t height) {
  std::vector<specie_exec::ExecOp> eops;
  eops.reserve(ops.size());
  for (const auto& op : ops) {
    specie_exec::ExecOp e{};
    e.op_type = op.op_type;
    e.tx_index = op.tx_index;
    e.index = op.index;
    e.amount = op.amount;
    e.commitment = WordToW12(op.commitment.data());
    e.mint_commitment = WordToW12(op.mint_commitment.data());
    // Copy mint_commitment for every op; the vendored op_leaf alone decides which ops pair-wrap it.
    eops.push_back(e);
  }
  // spec: rule:releaseheight
  const specie_exec::W12 r = specie_exec::execution_digest(eops, height);
  Word w{};
  W12ToWord(r, w.data());
  return w;
}

Word ComputeBridgeOpDigest(const std::vector<TransitionOp>& ops, std::vector<BridgeOpLeaf>* out_leaves) {
  if (out_leaves)
    out_leaves->clear();
  specie_exec::W12 bd = specie_exec::W12{};
  for (const auto& op : ops) {
    if (op.op_type != specie_exec::OP_BRIDGE_LOCK_RESERVE && op.op_type != specie_exec::OP_BRIDGE_RELEASE_INSERT &&
        op.op_type != specie_exec::OP_BRIDGE_REGISTER_INSERT)
      continue;
    const uint32_t eff_index =
        (op.op_type == specie_exec::OP_BRIDGE_LOCK_RESERVE || op.op_type == specie_exec::OP_BRIDGE_REGISTER_INSERT)
            ? 0u
            : op.index;
    specie_exec::ExecOp e{};
    e.op_type = op.op_type;
    e.tx_index = op.tx_index;
    e.index = eff_index;
    e.amount = op.amount;
    e.commitment = WordToW12(op.commitment.data());
    e.mint_commitment = WordToW12(op.mint_commitment.data());
    const specie_exec::W12 pair = specie_exec::h2(e.commitment, e.mint_commitment);
    const specie_exec::W12 leaf = specie_exec::op_leaf(e);
    if (out_leaves) {
      BridgeOpLeaf L;
      L.op_type = op.op_type;
      L.tx_index = op.tx_index;
      L.index = eff_index;
      L.gross = (op.op_type == specie_exec::OP_BRIDGE_RELEASE_INSERT) ? op.amount : 0u;
      W12ToWord(pair, L.pair.data());
      W12ToWord(leaf, L.leaf.data());
      out_leaves->push_back(L);
    }
    bd = specie_exec::h2(bd, leaf);
  }
  Word w{};
  W12ToWord(bd, w.data());
  return w;
}

bool BridgeOpDigestFromBody(std::span<const uint8_t> body, uint64_t height, Word& out) {
  out = Word{};
  specie::tx::BlockBody bb;
  if (!specie::tx::DeserializeBlockBody(body, bb))
    return false;
  std::vector<TransitionOp> ops;
  if (!BuildBridgeOps(bb, height, ops))
    return false;
  out = ComputeBridgeOpDigest(ops);
  return true;
}

}
