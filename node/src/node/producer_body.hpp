// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Producer body wire format: the `body` the -prove driver hands to the fold prover, from which the
// fold rebuilds the block's membership bundle. It is not the node's own block body; it frames the same
// pinned encodings the fold consumes.
//
//   body := emission (u64 LE)           sum of coinbase amounts (the claimed coinbase value)
//         | u8 n_cb | n_cb x (u64 LE amount | 48-B owner)      coinbase leaf (1..MAXCB), no salt on the wire
//         | u32 LE n_matured | n_matured x u32 slot             matured coinbase slots, may be empty
//         | u32 LE n_tx | n_tx x tx.Serialize()                 self-delimiting, no length prefix
//         | [releases | witnesses]                              bridge-in sections, absent if none
//

#ifndef SPECIE_NODE_PRODUCER_BODY_HPP
#define SPECIE_NODE_PRODUCER_BODY_HPP

#include <tx/transaction.hpp>
#include <consensus/ledger.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::node {

// Encodes a block body in the producer body wire format.
inline std::vector<uint8_t> SerializeProducerBody(const specie::tx::BlockBody& bb) {
  auto put_u32 = [](std::vector<uint8_t>& b, uint32_t v) {
    for (int i = 0; i < 4; ++i)
      b.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xff));
  };
  auto put_u64 = [](std::vector<uint8_t>& b, uint64_t v) {
    for (int i = 0; i < 8; ++i)
      b.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xff));
  };

  std::vector<uint8_t> b;

  uint64_t emission = 0;
  for (const auto& o : bb.coinbase)
    emission += o.amount;
  put_u64(b, emission);

  b.push_back(static_cast<uint8_t>(bb.coinbase.size()));
  for (const auto& o : bb.coinbase) {
    put_u64(b, o.amount);
    b.insert(b.end(), o.owner.begin(), o.owner.end());
  }

  put_u32(b, static_cast<uint32_t>(bb.matured_slots.size()));
  for (uint32_t slot : bb.matured_slots)
    put_u32(b, slot);

  put_u32(b, static_cast<uint32_t>(bb.txs.size()));
  for (const auto& tx : bb.txs) {
    const auto s = specie::tx::Serialize(tx);
    b.insert(b.end(), s.begin(), s.end());
  }

  // spec: def:relayedextra
  specie::tx::AppendBridgeInSections(b, bb);
  return b;
}

// Strictly parses a producer body; false on any malformed, non-canonical or trailing input.
inline bool DeserializeProducerBody(std::span<const uint8_t> body, specie::tx::BlockBody& out) {
  auto get_u32 = [](const uint8_t* p) {
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i)
      v |= static_cast<uint32_t>(p[i]) << (8 * i);
    return v;
  };
  auto get_u64 = [](const uint8_t* p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i)
      v |= static_cast<uint64_t>(p[i]) << (8 * i);
    return v;
  };

  std::size_t off = 0;
  auto need = [&](std::size_t k) { return off + k <= body.size(); };

  if (!need(8))
    return false;
  const uint64_t emission = get_u64(body.data() + off);
  off += 8;
  // Emission must fit in MAXCB coinbase outputs, each at most A_MAX.
  if (emission > static_cast<uint64_t>(specie_core::MAXCB) * specie::tx::A_MAX)
    return false;

  specie::tx::BlockBody bb;

  if (!need(1))
    return false;
  const uint8_t n_cb = body[off];
  off += 1;
  // 1..MAXCB, as the body format and the ledger gate require (a coinbase never has more outputs).
  if (n_cb < 1 || n_cb > specie_core::MAXCB)
    return false;
  uint64_t sum_cb = 0;
  for (uint8_t i = 0; i < n_cb; ++i) {
    if (!need(8 + 48))
      return false;
    specie::tx::CoinbaseOutput o;
    o.amount = get_u64(body.data() + off);
    off += 8;
    if (o.amount > specie::tx::A_MAX)
      return false;
    std::copy(body.begin() + off, body.begin() + off + 48, o.owner.begin());
    off += 48;
    if (!specie::tx::IsCanonicalWord(o.owner))
      return false;
    sum_cb += o.amount;
    bb.coinbase.push_back(o);
  }

  if (emission != sum_cb)
    return false;

  if (!need(4))
    return false;
  const uint32_t n_matured = get_u32(body.data() + off);
  off += 4;
  if (n_matured > static_cast<uint32_t>(specie_core::MAXCB))
    return false;
  for (uint32_t i = 0; i < n_matured; ++i) {
    if (!need(4))
      return false;
    const uint32_t slot = get_u32(body.data() + off);
    off += 4;
    if (static_cast<uint64_t>(slot) >= specie_core::LEDGER_CAPACITY)
      return false;
    bb.matured_slots.push_back(slot);
  }

  if (!need(4))
    return false;
  const uint32_t n_tx = get_u32(body.data() + off);
  off += 4;
  if (n_tx > 0xFFFF)
    return false;
  // No reserve(n_tx): the count is attacker-controlled, so growth must track the bytes present.
  for (uint32_t i = 0; i < n_tx; ++i) {
    specie::tx::SpecieTransaction tx;
    if (!specie::tx::ReadTransactionPrefix(body, off, tx))
      return false;
    bb.txs.push_back(std::move(tx));
  }

  if (!specie::tx::ParseBridgeInSections(body, off, bb))
    return false;
  if (off != body.size())
    return false;

  out = std::move(bb);
  return true;
}

}

#endif
