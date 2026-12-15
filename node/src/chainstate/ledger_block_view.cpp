// Copyright (c) 2026 The Specie developers
// LedgerBlockView construction; see ledger_block_view.hpp.

#include <chainstate/ledger_block_view.hpp>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <cstdint>
#include <cstring>
#include <vector>

namespace specie::chainstate {

namespace {
SpecieOutputView MakeOutView(uint64_t amount, const tx::Word& owner, const tx::Word& salt, uint32_t index) {
  SpecieOutputView v{};
  v.amount = amount;
  std::memcpy(v.owner, owner.data(), 48);
  std::memcpy(v.salt, salt.data(), 48);
  v.index = index;
  return v;
}
}

void BuildLedgerBlockView(const tx::BlockBody& bb, uint64_t height, LedgerBlockView& out) {
  out.coinbase.clear();
  out.txs.clear();
  out.ins.clear();
  out.outs.clear();
  out.coinbase.reserve(bb.coinbase.size());
  for (uint32_t j = 0; j < bb.coinbase.size(); ++j)
    out.coinbase.push_back(MakeOutView(bb.coinbase[j].amount, bb.coinbase[j].owner, tx::CoinbaseSalt(height, j), 0));
  out.ins.reserve(bb.txs.size());
  out.outs.reserve(bb.txs.size());
  out.txs.reserve(bb.txs.size());
  for (const auto& t : bb.txs) {
    out.ins.emplace_back();
    out.ins.back().reserve(t.inputs.size());
    for (const auto& in : t.inputs)
      out.ins.back().push_back(MakeOutView(in.amount, in.owner, in.salt, in.index));
    out.outs.emplace_back();
    out.outs.back().reserve(t.outputs.size());
    for (const auto& o : t.outputs)
      out.outs.back().push_back(MakeOutView(o.amount, o.owner, o.salt, o.index));
    SpecieTxView tv{};
    tv.version = static_cast<uint32_t>(t.version);
    tv.fee_max = t.fee_max;
    tv.expiry_height = t.expiry_height;
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER) {
      const tx::Word reg_cid = tx::RegParamsChainId(t.reg_params);
      std::memcpy(tv.chain_id, reg_cid.data(), 48);
    } else {
      std::memcpy(tv.chain_id, t.chain_id.data(), 48);
    }
    tv.a_lock = t.a_lock;
    tv.mint_selector = t.mint_selector;
    std::memcpy(tv.dest, t.dest.data(), 48);
    std::memcpy(tv.nonce, t.nonce.data(), 48);
    tv.inputs = out.ins.back().data();
    tv.n_in = out.ins.back().size();
    tv.outputs = out.outs.back().data();
    tv.n_out = out.outs.back().size();
    out.txs.push_back(tv);
  }
}

}
