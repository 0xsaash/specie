// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the P2P tx-relay building blocks without a network.
// (1) The request tracker (the TxDownloadManager shim): announce, request, in-flight dedup, timeout,
//     retry with the next announcer, give-up, NOTFOUND failover, per-peer rejection of bad bytes,
//     the per-peer in-flight cap, mempool-have suppression and cleanup on disconnect.
// (2) The shim CTxMemPool forwarding (accept/get/have hooks) over test-local hooks: a real signed tx
//     round-trips through Serialize, AcceptSpecieTx, the live mempool and GetSpecieTxBytes.
// (3) The production hooks the peer stack binds over a live regtest node: the txid AcceptSpecieTx
//     reports must be the key the node's mempool stores the tx under, and the served bytes must be
//     the accepted wire bytes.
// Two-node wire propagation is covered by a separate integration test.

#include <txmempool.h>
#include <node/txdownloadman.h>
#include <primitives/transaction.h>
#include <uint256.h>
#include <random.h>

#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>
#include <ledger/coin_state.hpp>
#include "../util/mempool_fixture.hpp"
#include <node/node_context.hpp>
#include <node/peer_stack.hpp>

#include <kernel/cs_main.h>
#include <sync.h>

#include <chrono>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <set>
#include <vector>

namespace {
int g_fail = 0;
void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

using specie::tx::Word;
uint256 Id(uint8_t b) {
  uint256 u;
  u.begin()[0] = b;
  u.begin()[1] = 0x5a;
  return u;
}
GenTxid G(const uint256& id) {
  return GenTxid{Txid::FromUint256(id)};
}

// Inserts a coin commitment into the in-memory coin state at the slot the placement selects.
void InsertCoin(specie::ledger::CoinState& eng, const Word& c) {
  std::vector<uint64_t> slot;
  eng.PeekCreates(1, slot);
  specie::ledger::PlacedBlock b;
  b.txs.push_back({{}, {{c, slot.empty() ? 0 : slot[0]}}});
  specie::ledger::Word r{};
  std::vector<uint8_t> rec;
  eng.ApplyPlaced(b, r, rec);
  eng.Checkpoint();
}
// Inserts the coin whose commitment opens to the given amount, owner and salt.
void InsertOpening(specie::ledger::CoinState& eng, uint64_t amt, const Word& owner, const Word& salt) {
  Word c{};
  if (specie::tx::Commitment(amt, owner, salt, c))
    InsertCoin(eng, c);
}
bool LoadFixture(const char* path, Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  while (f) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (!f)
      break;
    uint32_t n = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(n);
    f.read(reinterpret_cast<char*>(s.data()), n);
    if (!f)
      break;
    sigs.push_back(std::move(s));
  }
  return true;
}
}

int main() {
  using namespace std::chrono;
  std::printf("== tx_relay_test ==\n");

  std::printf("== request tracker ==\n");
  {
    std::set<uint256> have;
    CTxMemPool pool;
    pool.BindSpecie({
        .accept = [](const std::vector<uint8_t>&, uint256&) { return -1; },
        .get_bytes = [](const uint256&, std::vector<uint8_t>&) { return false; },
        .have = [&have](const uint256& id) { return have.count(id) > 0; },
        .txids = []() { return std::vector<uint256>{}; },
    });
    FastRandomContext rng;
    node::TxDownloadManager dl(node::TxDownloadOptions{pool});

    const NodeId A = 1, B = 2;
    const uint256 T1 = Id(0x11), T2 = Id(0x22), T3 = Id(0x33);
    const microseconds t0{1'000'000};

    dl.AddTxAnnouncement(A, G(T1), t0);
    auto r1 = dl.GetRequestsToSend(A, t0);
    Check(r1.size() == 1 && r1[0].ToUint256() == T1, "announce -> request from the announcer");

    dl.AddTxAnnouncement(B, G(T1), t0);
    auto r2 = dl.GetRequestsToSend(B, t0 + microseconds{1'000'000});
    Check(r2.empty(), "in-flight: no duplicate request within the timeout");

    auto r3 = dl.GetRequestsToSend(B, t0 + microseconds{61'000'000});
    Check(r3.size() == 1 && r3[0].ToUint256() == T1, "request times out -> ask the next announcer");

    have.insert(T1);
    auto r4 = dl.GetRequestsToSend(B, t0 + microseconds{200'000'000});
    Check(r4.empty(), "already pooled -> stop requesting (HAVE dedup)");

    dl.AddTxAnnouncement(A, G(T2), t0);
    auto r5a = dl.GetRequestsToSend(A, t0);
    Check(r5a.size() == 1 && r5a[0].ToUint256() == T2, "single announcer asked (attempt 1)");
    auto r5b = dl.GetRequestsToSend(A, t0 + microseconds{61'000'000});
    Check(r5b.size() == 1 && r5b[0].ToUint256() == T2, "timed out -> RE-ASKED (attempt 2), not given up");
    auto r5c = dl.GetRequestsToSend(A, t0 + microseconds{122'000'000});
    Check(r5c.size() == 1 && r5c[0].ToUint256() == T2, "timed out -> re-asked (attempt 3)");
    auto r5d = dl.GetRequestsToSend(A, t0 + microseconds{183'000'000});
    Check(r5d.empty(), "retries exhausted -> give up");
    auto r5e = dl.GetRequestsToSend(A, t0 + microseconds{244'000'000});
    Check(r5e.empty(), "stays given up (no infinite loop)");

    const uint256 T4 = Id(0x44);
    dl.AddTxAnnouncement(A, G(T4), t0);
    dl.AddTxAnnouncement(B, G(T4), t0);
    auto r7a = dl.GetRequestsToSend(A, t0);
    Check(r7a.size() == 1 && r7a[0].ToUint256() == T4, "requested from A");
    const std::vector<GenTxid> nf_T4{G(T4)};
    dl.ReceivedNotFound(A, nf_T4);
    auto r7b = dl.GetRequestsToSend(B, t0 + microseconds{1'000});
    Check(r7b.size() == 1 && r7b[0].ToUint256() == T4, "NOTFOUND from A -> immediate failover to B");
    dl.ReceivedNotFound(B, nf_T4);
    auto r7c = dl.GetRequestsToSend(B, t0 + microseconds{2'000});
    Check(r7c.empty(), "all announcers NOTFOUND -> give up");

    const uint256 T5 = Id(0x55);
    dl.AddTxAnnouncement(A, G(T5), t0);
    auto r8a = dl.GetRequestsToSend(A, t0);
    Check(r8a.size() == 1 && r8a[0].ToUint256() == T5, "requested from A");
    // A received-and-judged tx that was never pooled is forgotten at once, unlike an undelivered one,
    // which keeps retrying; the mempool-have dedup never fires for it.
    dl.ForgetTxHash(T5);
    auto r8b = dl.GetRequestsToSend(A, t0 + microseconds{61'000'000});
    Check(r8b.empty(), "ForgetTxHash after receipt -> never re-requested (no retry drip, unlike T2)");
    auto r8c = dl.GetRequestsToSend(A, t0 + microseconds{183'000'000});
    Check(r8c.empty(), "stays forgotten across further timeouts");
    dl.AddTxAnnouncement(B, G(T5), t0 + microseconds{184'000'000});
    auto r8d = dl.GetRequestsToSend(B, t0 + microseconds{184'000'000});
    Check(r8d.size() == 1 && r8d[0].ToUint256() == T5, "re-announced after forget -> requested again");

    const uint256 T6 = Id(0x66);
    dl.AddTxAnnouncement(A, G(T6), t0);
    dl.AddTxAnnouncement(B, G(T6), t0);
    auto r9a = dl.GetRequestsToSend(A, t0);
    Check(r9a.size() == 1 && r9a[0].ToUint256() == T6, "requested from A");
    // The txid excludes the signature, so bad bytes from one peer must not drop an honest announcer's
    // copy of the same id.
    dl.CandidateBytesRejected(A, T6);
    auto r9b = dl.GetRequestsToSend(B, t0 + microseconds{1'000});
    Check(r9b.size() == 1 && r9b[0].ToUint256() == T6,
          "bad-sig from A -> HONEST announcer B is still requested (no manual re-delivery, unlike the old path)");
    dl.CandidateBytesRejected(B, T6);
    auto r9c = dl.GetRequestsToSend(B, t0 + microseconds{2'000});
    Check(r9c.empty(), "both announcers' bytes rejected -> forgotten (no candidates remain)");

    dl.AddTxAnnouncement(A, G(T3), t0);
    dl.DisconnectedPeer(A);
    auto r6 = dl.GetRequestsToSend(A, t0 + microseconds{300'000'000});
    Check(r6.empty(), "disconnected peer's announcements are dropped");

    {
      const NodeId C = 3;
      auto BurstId = [](int n) {
        uint256 u;
        u.begin()[0] = uint8_t(n & 0xff);
        u.begin()[1] = uint8_t((n >> 8) & 0xff);
        u.begin()[2] = 0xbb;
        return u;
      };
      const int N = node::MAX_PEER_TX_REQUEST_IN_FLIGHT + 50;
      for (int i = 0; i < N; ++i)
        dl.AddTxAnnouncement(C, G(BurstId(i)), t0);
      auto rc = dl.GetRequestsToSend(C, t0);
      Check((int)rc.size() == node::MAX_PEER_TX_REQUEST_IN_FLIGHT,
            "in-flight cap: >100 announcements yield at most MAX_PEER_TX_REQUEST_IN_FLIGHT (100) requests/round");
      auto rc2 = dl.GetRequestsToSend(C, t0 + microseconds{1'000'000});
      Check(rc2.empty(), "in-flight cap: at 100 outstanding, no further requests until slots free");
    }
  }

  std::printf("== live-mempool bridge ==\n");
  {
    specie::ledger::CoinState eng;

    Word owner{};
    std::vector<std::vector<uint8_t>> sigs;
    if (!LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) || sigs.size() < 1) {
      Check(false, "load node/test/fixtures/mempool_keys.bin");
    } else {
      InsertOpening(eng, specie::testfix::COIN1_AMOUNT, owner, specie::testfix::Coin1Salt());
      specie::mempool::Mempool live(1 << 20, [&eng](const uint8_t* c) { return eng.Contains(c) ? 1 : 0; });

      CTxMemPool pool;
      pool.BindSpecie({
          .accept = [&live](const std::vector<uint8_t>& bytes, uint256& out_txid) -> int {
            specie::tx::SpecieTransaction t;
            if (!specie::tx::Deserialize(bytes, t))
              return -1;
            Word id{};
            if (specie::tx::Txid(t, 3u, 0u, id))
              std::memcpy(out_txid.begin(), id.data(), 32);
            using R = specie::mempool::AcceptResult;
            const R r = live.Accept(t);
            return (r == R::ACCEPTED) ? 0 : 1;
          },
          .get_bytes = [&live](const uint256& txid, std::vector<uint8_t>& out) -> bool {
            for (const auto& w : live.Txids()) {
              if (std::memcmp(w.data(), txid.begin(), 32) != 0)
                continue;
              specie::tx::SpecieTransaction t;
              if (!live.Get(w, t))
                return false;
              out = specie::tx::Serialize(t);
              return true;
            }
            return false;
          },
          .have = [&live](const uint256& txid) -> bool {
            for (const auto& w : live.Txids())
              if (std::memcmp(w.data(), txid.begin(), 32) == 0)
                return true;
            return false;
          },
          .txids = [&live]() -> std::vector<uint256> {
            std::vector<uint256> out;
            for (const auto& w : live.Txids()) {
              uint256 u;
              std::memcpy(u.begin(), w.data(), 32);
              out.push_back(u);
            }
            return out;
          },
      });

      specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
      m.t1.inputs[0].sig = sigs[0];
      const std::vector<uint8_t> wire = specie::tx::Serialize(m.t1);

      LOCK(::cs_main);
      uint256 txid;
      const int cat = pool.AcceptSpecieTx(wire, txid);
      Check(cat == 0, "AcceptSpecieTx(real signed tx wire) -> accepted");

      Word id{};
      specie::tx::Txid(m.t1, 3u, 0u, id);
      Check(std::memcmp(txid.begin(), id.data(), 32) == 0, "bridge txid == dig(tx)");
      Check(pool.HaveSpecieTx(txid), "HaveSpecieTx after accept");

      std::vector<uint8_t> served;
      Check(pool.GetSpecieTxBytes(txid, served) && served == wire, "GetSpecieTxBytes round-trips the exact wire bytes");

      auto all = pool.SpecieTxids();
      Check(all.size() == 1 && all[0] == txid, "SpecieTxids lists the pooled tx");
    }
  }

  std::printf("== production peer-stack bridge over a live node ==\n");
  {
    namespace fs = std::filesystem;
    const fs::path dir = fs::temp_directory_path() / "specie-txrelay-bridge";
    fs::remove_all(dir);
    Word owner{};
    std::vector<std::vector<uint8_t>> sigs;
    auto node = specie::node::NodeContext::Create("regtest", dir);
    if (!LoadFixture("node/test/fixtures/mempool_keys.bin", owner, sigs) || sigs.empty() || !node || !node->Startup()) {
      Check(false, "fixture loaded and regtest node up");
    } else {
      // The height-1 coinbase is the spent coin; regtest maturity is 8 blocks.
      bool mined = true;
      for (uint64_t h = 1; h <= 9; ++h)
        mined = mined && node->ConnectCoinbaseBlock({{specie::tx::Emission(h), owner}});
      Check(mined && node->Height() == 9, "mined 9 coinbase blocks (coin1 mature)");
      {
        specie::node::PeerStack stack(*node);
        CTxMemPool& pool = stack.Mempool();
        specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
        m.t1.inputs[0].sig = sigs[0];
        const std::vector<uint8_t> wire = specie::tx::Serialize(m.t1);

        LOCK(::cs_main);
        uint256 txid;
        Check(pool.AcceptSpecieTx(wire, txid) == 0, "production AcceptSpecieTx(real signed tx) -> accepted");
        const auto keys = node->Mempool().Txids();
        Check(keys.size() == 1 && std::memcmp(keys[0].data(), txid.begin(), 32) == 0,
              "reported txid is the key the node's mempool holds the tx under");
        Check(pool.HaveSpecieTx(txid), "production HaveSpecieTx(reported txid)");
        std::vector<uint8_t> served;
        Check(pool.GetSpecieTxBytes(txid, served) && served == wire,
              "production GetSpecieTxBytes(reported txid) serves the exact accepted bytes");
        auto all = pool.SpecieTxids();
        Check(all.size() == 1 && all[0] == txid, "production SpecieTxids lists exactly the reported txid");
        uint256 bogus = txid;
        bogus.begin()[0] ^= 0xFF;
        Check(!pool.HaveSpecieTx(bogus), "production HaveSpecieTx rejects a different id");
      }
    }
    node.reset();
    fs::remove_all(dir);
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
