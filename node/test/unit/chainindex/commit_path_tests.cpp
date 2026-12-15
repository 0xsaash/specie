// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end test of the storage commit path together with the coin state.
// A three-block chain is connected through the same ordered steps the node uses: write the body to
// blk*.dat and fsync, apply the effects to the coin state, checkpoint the coin state, then commit the
// disk index entry and tip in one atomic batch.
// It checks that each committed index entry reaches its durable body bit-for-bit, that the coin
// state's persisted root equals the committed tip root, and that after a restart the tip pointer and
// every body are still reachable through the index.

#include <chain.h>
#include "chainstate/disk_index_codec.hpp"
#include "chainstate/body_store.hpp"

#include <storage/block_db.hpp>
#include <ledger/coin_state.hpp>
#include "util/placed_record.hpp"
#include <consensus/genesis_roots.h>

#include <sync.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <vector>

using specie::chainstate::BodyStore;
using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;

namespace {
void Check(bool c, const char* w) {
  BOOST_CHECK_MESSAGE(c, w);
}
uint256 U256(const std::array<uint8_t, 32>& b) {
  uint256 w;
  std::memcpy(w.begin(), b.data(), 32);
  return w;
}
uint256 Fill(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 Fill384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 U384(const specie::ledger::Word& b) {
  uint384 w;
  std::memcpy(w.begin(), b.data(), 48);
  return w;
}
std::vector<uint8_t> Effects(uint64_t h) {
  std::vector<uint8_t> fx{1, 0, 0, 0, 0x00};
  std::array<uint8_t, 48> key{};
  for (int i = 0; i < 8; ++i)
    key[i] = static_cast<uint8_t>((h >> (8 * i)) & 0xff);
  fx.insert(fx.end(), key.begin(), key.end());
  return fx;
}
struct Connected {
  uint256 hash;
  specie::ledger::Word root;
  FlatFilePos pos;
  std::vector<uint8_t> body;
};
}

BOOST_AUTO_TEST_SUITE(commit_path)

BOOST_AUTO_TEST_CASE(body_index_engine_chain_and_restart) {
  namespace fs = std::filesystem;
  using namespace specie;
  const fs::path dir = fs::temp_directory_path() / "specie-chainindex-commit";
  fs::remove_all(dir);

  std::vector<Connected> chain;
  {
    CoinState engine(dir / "coinstate");
    BodyStore bodies(dir / "blocks");
    storage::BlockDB db(dir / "index", false, true);

    uint256 prev = uint256();
    for (uint64_t height = 1; height <= 3; ++height) {
      std::vector<uint8_t> body(700 + height);
      for (size_t i = 0; i < body.size(); ++i)
        body[i] = static_cast<uint8_t>((0x5a ^ i) + height);
      const auto fx = Effects(height);

      const FlatFilePos pos = bodies.WriteBody(body);
      Check(!pos.IsNull(), "body written to blk*.dat");
      specie::ledger::Word applied{};
      std::vector<uint8_t> rec;
      Check(specie::testutil::ApplyEffectsAsPlaced(engine, fx, applied, rec), "coin state apply -> stateRoot");
      specie::ledger::Word newroot{};
      std::memcpy(newroot.data(), applied.data(), 48);
      Check(engine.Checkpoint() == CoinStateStatus::OK, "coin state checkpoint");

      CBlockHeader h;
      h.nVersion = 1;
      h.hashPrevBlock = prev;
      h.payloadRoot = Fill(static_cast<uint8_t>(0x22 + height));
      h.nTime = 1700009999u + static_cast<uint32_t>(height);
      h.nBits = 0x207fffffu;
      h.nNonce = static_cast<uint32_t>(height);
      // spec: def:hdrid
      h.stateRoot = U384(newroot);
      h.rulesVersion = 1;
      h.extraNonce = height;
      uint256 prev_local = prev;
      CBlockIndex parent;
      parent.phashBlock = &prev_local;
      CBlockIndex idx(h);
      idx.pprev = &parent;
      const uint256 bh = h.GetHash();
      idx.phashBlock = &bh;
      idx.nHeight = static_cast<int>(height);
      idx.nStatus = BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA;
      idx.nFile = pos.nFile;
      idx.nDataPos = pos.nPos;
      const auto entry = EncodeDiskIndex(idx);
      storage::TipPointer tip;
      tip.height = height;
      std::memcpy(tip.hash.data(), bh.begin(), 32);
      std::memcpy(tip.root.data(), newroot.data(), 48);
      db.CommitConnect(std::span<const uint8_t>(bh.begin(), 32), entry, tip);

      chain.push_back({bh, newroot, pos, body});
      prev = bh;
    }

    storage::TipPointer rt;
    Check(db.ReadTip(rt) && rt.height == 3 && std::memcmp(rt.hash.data(), chain[2].hash.begin(), 32) == 0,
          "tip = (3, block-3 hash) after the chain");
    Check(std::memcmp(rt.root.data(), chain[2].root.data(), 48) == 0, "tip root == block-3 state root");
    Check(chain[0].root != chain[1].root && chain[1].root != chain[2].root, "each block moved the state root");
    const specie::ledger::Word pr = engine.PersistedRoot();
    Check(std::memcmp(pr.data(), chain[2].root.data(), 48) == 0, "coin state persisted root == committed tip root");
    for (size_t i = 0; i < chain.size(); ++i) {
      const auto& c = chain[i];
      std::vector<uint8_t> eb;
      CDiskBlockIndex back;
      Check(db.ReadIndex(std::span<const uint8_t>(c.hash.begin(), 32), eb) && DecodeDiskIndex(eb, back) &&
                back.nFile == c.pos.nFile && back.nDataPos == c.pos.nPos && back.ConstructBlockHash() == c.hash,
            "index entry carries the body FlatFilePos + reconstructs the block hash");
      Check(back.nHeight == static_cast<int>(i + 1), "index entry carries the height");
      Check((back.nStatus & BLOCK_HAVE_DATA) != 0, "index entry marks the body present");
      Check(back.hashPrev == (i == 0 ? uint256() : chain[i - 1].hash), "index entry links to the parent hash");
      Check(std::memcmp(back.stateRoot.data(), c.root.data(), 48) == 0, "index entry carries the state root");
      std::vector<uint8_t> rb;
      Check(bodies.ReadBody(FlatFilePos(back.nFile, back.nDataPos), rb) && rb == c.body,
            "committed index -> durable body, bit-identical");
    }
  }

  {
    BodyStore bodies(dir / "blocks");
    storage::BlockDB db(dir / "index", false, false);
    CoinState engine(dir / "coinstate");
    storage::TipPointer rt;
    Check(db.ReadTip(rt) && rt.height == 3 && std::memcmp(rt.hash.data(), chain[2].hash.begin(), 32) == 0,
          "tip pointer survives the restart");
    Check(std::memcmp(rt.root.data(), chain[2].root.data(), 48) == 0, "tip root survives the restart");
    Check(!engine.FailedOpen(), "coin state reopens");
    Check(engine.Root() == chain[2].root && engine.PersistedRoot() == chain[2].root,
          "reopened coin state is at the committed tip root");
    for (uint64_t height = 1; height <= 3; ++height)
      Check(engine.Contains(Effects(height).data() + 5), "every connected block's coin is live after restart");
    for (const auto& c : chain) {
      std::vector<uint8_t> eb;
      CDiskBlockIndex back;
      Check(db.ReadIndex(std::span<const uint8_t>(c.hash.begin(), 32), eb) && DecodeDiskIndex(eb, back) &&
                back.ConstructBlockHash() == c.hash && back.nFile == c.pos.nFile && back.nDataPos == c.pos.nPos,
            "index entry survives the restart");
      std::vector<uint8_t> rb;
      Check(bodies.ReadBody(FlatFilePos(back.nFile, back.nDataPos), rb) && rb == c.body,
            "body reachable from the reloaded index after restart (the rebuild path), bit-identical");
    }
  }

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
