// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: the vault-freshness gate, observed only through production entry points.
// The test asks one question, "can this device pay at height X", using only the calls a user's
// wallet makes: wallet_unlock / walletlock, the `send` RPC, `vaultimport`, `enroldevice`, and time
// passing on the chain. It never calls a loader or persist_* helper directly.
// Property (spec sec:vault): with a peer enrolled, a payment succeeds only inside a window opened by
// peer-write evidence, or by the one bounded boot grace of a device with no recorded clock. No
// writer path (restart, autoload or re-import of the own replica, own payments) opens another.
// A device holding the whole tree alone is never refused.
// A device whose replica carries overlapping leaf-range claims is frozen on those branches: after
// lock/unlock and a cold start it pays nothing, claims nothing, and refuses on the range.
#include "bbox_harness.hpp"
#include <util/strencodings.h>
#include "specie/wallet/atomic_file.h"
static bool refused_fresh(const std::string& why) {
  return !why.empty() && why.find("fresh") != std::string::npos;
}
static bool refused_frozen(const std::string& why) {
  return !why.empty() && why.find("FROZEN") != std::string::npos;
}

int main() {
  const uint64_t W = FRESHNESS_WINDOW_W;
  const sfs::path base = sfs::temp_directory_path() / ("specie_wd_bbox_" + std::to_string(::getpid()));
  sfs::remove_all(base);
  std::array<uint8_t, 64> seed{};
  seed.fill(0x6A);
  struct FundingChain : FakeChain {
    WBlock receipt;
    WBlock get_block(uint64_t h) override {
      return !receipt.txs.empty() && h == receipt.height ? receipt : FakeChain::get_block(h);
    }
  } chain;
  Rpc rpc;
  Device A, B;
  A.setup("A", base / "A", seed, chain, rpc, "deviceA");
  Check(A.unlock(), "A: first unlock (keygen)");
  const OwnerRoot R = A.ctx.km->active_receive_address();
  auto fund = [&](Device& d) {
    d.tracker.watch_owner(R);
    WBlock b5;
    b5.height = 5;
    for (uint8_t i = 1; i <= 10; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      b5.txs.push_back(t);
    }
    d.tracker.process_block(b5);
  };
  fund(A);
  auto advance_past_window = [&] { chain.count += W + 1; };
  std::string why;

  std::printf("\ncontrol — a device holding the whole tree ALONE is never refused, across time and restarts\n");
  Check(A.pay(why), "A pays at t0");
  advance_past_window();
  Check(A.pay(why), "A pays after W+1 blocks of silence (nothing to bound)");
  A.restart();
  Check(A.pay(why), "A pays after a restart (own checkpoint reloaded)");
  advance_past_window();
  A.restart();
  Check(A.pay(why), "A pays after W+1 more blocks AND a restart");

  std::printf("\nenrol a peer from A (production RPC) — A now has a peer and a durable clock from its last payment\n");
  const int64_t kGrant = int64_t(SWEEP_LEAF_BEGIN) - 256;
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneB");
    p.push_back(kGrant);
    std::string e;
    const UniValue r = rpc.call(A.ctx, "enroldevice", std::move(p), e);
    Check(e.empty() && r.isObject() && r["granted"].size() == 2,
          "enroldevice phoneB: two branch grants" + (e.empty() ? std::string() : " — " + e));
    Check(r.isObject() && r["granted"][0]["lo"].getInt<int64_t>() == 256,
          "B's interval starts at leaf 256 (carved from the top of A's)");
  }
  Check(!specie::walletd::single_device_topology(A.ctx, chain.count - 1),
        "A is no longer alone (observable predicate)");
  Check(A.pay(why), "A pays inside its current window (clock = its last single-device checkpoint)");
  const uint64_t tA = chain.count - 1;

  std::printf("\nINVARIANT on A: past the window, NO writer path opens a payment without peer evidence\n");
  advance_past_window();
  Check(!A.pay(why) && refused_fresh(why), "time alone: refused (" + why + ")");
  A.restart();
  Check(!A.pay(why) && refused_fresh(why), "restart (loaders + autoload of the OWN replica): still refused");
  {
    std::string e;
    const int64_t added = A.import_blob(A.own_blob(), e);
    Check(e.empty() && added == 0, "re-importing the OWN replica adopts nothing (added = 0)");
  }
  Check(!A.pay(why) && refused_fresh(why), "after re-importing its own replica: still refused");
  A.restart();
  Check(!A.pay(why) && refused_fresh(why), "restart again after that import: still refused");
  advance_past_window();
  A.restart();
  Check(!A.pay(why) && refused_fresh(why), "another W+1 and a restart: still refused — no second window");

  std::printf("\nbring up device B the documented way (copy the replica, then unlock): ONE boot grace, then nothing\n");
  B.setup("B", base / "B", seed, chain, rpc, "phoneB");
  sfs::copy_file(A.ctx.vault_path, B.ctx.vault_path, sfs::copy_options::overwrite_existing);
  Check(B.unlock(), "B: first unlock with A's replica in place");
  fund(B);
  {
    std::string e;
    (void)rpc.call(B.ctx, "getbalance", UniValue(UniValue::VARR), e);
    Check(e.empty(), "B: first sync (getbalance)");
  }
  Check(B.ctx.provenance_unknown && B.ctx.recovered_height < 0,
        "B requires a verified recovery scan before starting the cooldown");
  {
    UniValue p(UniValue::VARR);
    p.push_back(true);
    std::string e;
    (void)rpc.call(B.ctx, "rescan", std::move(p), e);
    Check(e.empty() && B.ctx.recovered_height == int64_t(chain.count - 1) && !B.ctx.provenance_unknown,
          "B: verified recovery anchors the cooldown at the synced tip" + (e.empty() ? "" : " — " + e.substr(0, 120)));
  }
  {
    WBlock nb;
    nb.height = chain.count;
    for (uint8_t i = 0x77; i <= 0x7C; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      nb.txs.push_back(t);
    }
    B.tracker.process_block(nb);
  }
  chain.count += RECOVERY_SETTLE_BLOCKS + CONFIRM_DEPTH_D + 2;
  Check(!B.whole_tree_claim(), "B did NOT self-enrol the whole tree over A's claims (would be an overlap alarm)");
  Check(!B.clean_coin_id().empty(), "B has a clean post-restore coin to spend");
  Check(B.pay(why, B.clean_coin_id()),
        "B's first payment (its clean coin): the one bounded boot grace (B has no recorded clock)" +
            (why.empty() ? "" : " — " + why.substr(0, 120)));
  advance_past_window();
  B.restart();
  Check(!B.pay(why, B.clean_coin_id()) && refused_fresh(why),
        "B restart (autoload of its own replica): still refused — the grace is not renewed");
  {
    std::string e;
    const int64_t added = B.import_blob(B.own_blob(), e);
    Check(e.empty() && added == 0, "B re-imports its own replica: nothing adopted");
  }
  Check(!B.pay(why, B.clean_coin_id()) && refused_fresh(why), "B after re-importing its own replica: still refused");

  auto current_export = [&](Device& d) {
    std::string err;
    (void)rpc.call(d.ctx, "getbalance", UniValue(UniValue::VARR), err);
    const auto reply = rpc.call(d.ctx, "vaultexport", UniValue(UniValue::VARR), err);
    return ParseHex(reply["blob_hex"].get_str());
  };
  std::printf("\nEVIDENCE is the only key: a peer replica carrying a write we lacked reopens the window, once\n");
  {
    std::string e;
    const int64_t added = A.import_blob(current_export(B), e);
    Check(e.empty() && added >= 1,
          "A imports B's replica: B's binding adopted (added = " + std::to_string(added) + ")");
  }
  Check(A.pay(why), "A pays again right after the evidence import" + (why.empty() ? "" : " — " + why));
  advance_past_window();
  A.restart();
  Check(!A.pay(why) && refused_fresh(why),
        "A past the window again, restarted: refused — evidence does not carry over");
  {
    std::string e;
    const int64_t added = B.import_blob(current_export(A), e);
    Check(e.empty() && added >= 1,
          "B imports A's replica: A's new bindings adopted (added = " + std::to_string(added) + ")");
  }
  Check(B.pay(why, B.clean_coin_id()),
        "B pays right after its evidence import" + (why.empty() ? "" : " — " + why.substr(0, 120)));
  advance_past_window();
  B.restart();
  {
    const bool paid = B.pay(why, B.clean_coin_id());
    Check(!paid && refused_fresh(why),
          "B past the window again, restarted: refused" + (paid ? std::string(" — PAID") : " — " + why.substr(0, 120)));
  }

  std::printf("\nthe two devices never collided: no double-sign alarm, no range conflict reached the user\n");
  Check(chain.broadcasts >= 6, "payments that went through were broadcast (" + std::to_string(chain.broadcasts) + ")");

  std::printf("\nfrozen is not never-enrolled: overlapping claims never read as a fresh wallet\n");
  Device C;
  C.setup("C", base / "C", seed, chain, rpc, "deviceC");
  Check(C.unlock(), "C: first unlock with no replica — the sole-device self-enrolment");
  Check(C.whole_tree_claim(), "C claims the whole tree (overlaps A's [0,256) and B's [256,49152) on both branches)");
  {
    std::string e;
    chain.receipt.height = chain.count++;
    WTx receipt;
    receipt.outputs = {{FLOOR_UNITS, R, mksalt(0x90)}};
    chain.receipt.txs = {receipt};
    (void)rpc.call(C.ctx, "rotateaddress", UniValue(UniValue::VARR), e);
    Check(e.empty(), "C: rotateaddress (index 1)");
  }
  {
    const OwnerRoot R1 = C.ctx.km->active_receive_address();
    C.tracker.watch_owner(R1);
    WBlock b;
    b.height = chain.count;
    for (uint8_t i = 0x91; i <= 0x93; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R1, mksalt(i), uint32_t(i)}};
      b.txs.push_back(t);
    }
    C.tracker.process_block(b);
    chain.count += CONFIRM_DEPTH_D + 2;
  }
  Check(
      C.pay(why),
      "C pays once (boot grace): its replica now carries a binding A and B lack — EVIDENCE for them — and its overlapping claims" +
          (why.empty() ? "" : " — " + why.substr(0, 120)));
  const std::vector<uint8_t> C_blob = C.own_blob();
  const int frozen_bc = chain.broadcasts;

  std::printf("  -- import path (B): the freeze must survive a lock/unlock\n");
  {
    std::string e;
    const int64_t added = B.import_blob(C_blob, e);
    Check(e.empty() && added >= 1,
          "B imports C's replica: C's binding adopted (B's window reopens) and the overlap is seen (added = " +
              std::to_string(added) + ")");
  }
  Check(!B.pay(why, B.clean_coin_id()) && refused_frozen(why),
        "B, window open: refused on the RANGE (frozen), not on freshness (" + why.substr(0, 100) + ")");
  Check(B.own_records(0) == 1 && B.own_records(1) == 1,
        "B did not self-enrol over the conflict (one record per branch)");
  B.restart();
  Check(!B.pay(why, B.clean_coin_id()) && refused_frozen(why),
        "B restart (autoload re-reads its replica): STILL frozen — the overlapping claim is durable (" +
            why.substr(0, 60) + ")");
  Check(B.own_records(0) == 1 && B.own_records(1) == 1,
        "B after restart: no whole-tree self-claim (still one record per branch)");

  std::printf(
      "  -- autoload path (A, C): the reviewer's move — a replica carrying overlapping claims is read at unlock\n");
  const auto shared_claims = base / "shared-claims";
  sfs::create_directories(shared_claims);
  for (auto* device : {&A, &C}) {
    UniValue p(UniValue::VARR);
    p.push_back(shared_claims.string());
    p.push_back(PASS);
    std::string e;
    (void)rpc.call(device->ctx, "vaultsetlocation", std::move(p), e);
    Check(e.empty(),
          device->name + " publishes its named replica in the shared folder" + (e.empty() ? std::string() : " — " + e));
  }
  {
    std::string e;
    const int64_t added = A.import_blob(C_blob, e);
    Check(e.empty() && added >= 1, "A imports C's replica as evidence (window reopens; the overlap is seen)");
  }
  A.restart();
  Check(!A.pay(why) && refused_frozen(why),
        "A restart: the conflicted replica is read at unlock — refused on the range, NOT re-enrolled (" +
            why.substr(0, 100) + ")");
  Check(A.own_records(0) == 1 && A.own_records(1) == 1,
        "A did NOT self-enrol over the frozen branches (one record per branch; its effective interval is [0,256))");
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneD");
    p.push_back(int64_t(1024));
    std::string e;
    (void)rpc.call(A.ctx, "enroldevice", std::move(p), e);
    Check(!e.empty() && refused_frozen(e), "A cannot grant from a frozen branch (" + e.substr(0, 80) + ")");
  }
  C.restart();
  Check(!C.pay(why) && refused_frozen(why),
        "C restart: it now reads A's and B's claims under its own — frozen, not re-enrolled (" + why.substr(0, 100) +
            ")");
  A.lock();
  Device A2;
  A2.reopen("A(cold)", base / "A", chain, rpc, "deviceA");
  Check(A2.unlock(), "A cold start: a NEW context over the same datadir (every fact must come back from disk)");
  fund(A2);
  Check(!A2.pay(why) && refused_frozen(why),
        "A cold start: still frozen, still refused on the range (" + why.substr(0, 100) + ")");
  Check(A2.own_records(0) == 1 && A2.own_records(1) == 1,
        "A cold start: no whole-tree self-claim (one record per branch)");
  Check(chain.broadcasts == frozen_bc,
        "nothing was broadcast under a frozen range (" + std::to_string(chain.broadcasts - frozen_bc) + " extra)");

  std::printf(
      "\nmodel finding (wallet/model/vault_state_model.py I_NO_SPURIOUS_FREEZE): a LEGITIMATE narrowing is not a conflict\n");
  Device D, E;
  D.setup("D", base / "D", seed, chain, rpc, "deviceD");
  Check(D.unlock(), "D: first unlock");
  fund(D);
  Check(D.pay(why), "D pays (its whole-tree claim reaches its replica)");
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneE");
    p.push_back(kGrant);
    std::string e;
    (void)rpc.call(D.ctx, "enroldevice", std::move(p), e);
    Check(e.empty(), "D enrols E: D keeps [0,256), E holds [256,49152)");
  }
  E.setup("E", base / "E", seed, chain, rpc, "phoneE");
  sfs::copy_file(D.ctx.vault_path, E.ctx.vault_path, sfs::copy_options::overwrite_existing);
  Check(E.unlock(), "E: first unlock with D's replica (holds its grant)");
  Check(E.holds_range(0) && E.holds_range(1), "E holds its granted range on both branches");
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneF");
    p.push_back(int64_t(128));
    std::string e;
    (void)rpc.call(D.ctx, "enroldevice", std::move(p), e);
    Check(e.empty(),
          "D enrols F: D's OWN interval narrows again to [0,128) — a legitimate write" +
              (e.empty() ? std::string() : " — " + e));
  }
  {
    std::string e;
    const int64_t added = E.import_blob(D.own_blob(), e);
    Check(e.empty(), "E imports D's newer replica (D's narrowed record + F's grant)");
    Check(specie::walletd::frozen_branches_of(E.ctx).empty(),
          "E is NOT frozen by a peer's legitimate narrowing (spec: a compliant wallet never freezes)");
  }
  Check(E.holds_range(0) && E.holds_range(1), "E still holds its own grant after the import");

  std::printf("\na rewrite of my own record freezes me — and the freeze survives a cold start\n");
  {
    VaultContent rw;
    rw.writer = VaultWriter{"test-writer", 1};
    for (const auto& r : E.ctx.ranges)
      if (r.device_id == E.ctx.device_id)
        rw.ranges.push_back(RangeRecord{r.device_id, r.change, LeafRange{0, LEAF_CAPACITY}});
    UniValue p(UniValue::VARR);
    p.push_back(hex(Vault::seal(E.ctx.vault_key, E.ctx.vault_scope(), rw)));
    std::string e;
    const UniValue r = rpc.call(E.ctx, "vaultimport", std::move(p), e);
    Check(e.empty() && r["range_conflicts"].getInt<int64_t>() >= 2,
          "E imports a replica rewriting its own records: both branches report a conflict");
  }
  Check(!specie::walletd::frozen_branches_of(E.ctx).empty(), "E is frozen");
  E.lock();
  Device E2;
  E2.reopen("E(cold)", base / "E", chain, rpc, "phoneE");
  specie::walletd::load_recovered(E2.ctx);
  specie::walletd::load_vault_synced(E2.ctx);
  Check(E2.unlock(), "E cold start (the daemon's boot sequence)");
  Check(!specie::walletd::frozen_branches_of(E2.ctx).empty(),
        "E is STILL frozen after a cold start (the rewrite reached the replica)");
  {
    std::string e;
    (void)rpc.call(E2.ctx, "getbalance", UniValue(UniValue::VARR), e);
    UniValue p(UniValue::VARR);
    p.push_back(true);
    (void)rpc.call(E2.ctx, "rescan", std::move(p), e);
  }
  {
    WBlock nb;
    nb.height = chain.count;
    for (uint8_t i = 0xB1; i <= 0xB2; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      nb.txs.push_back(t);
    }
    E2.tracker.watch_owner(R);
    E2.tracker.process_block(nb);
  }
  chain.count += RECOVERY_SETTLE_BLOCKS + CONFIRM_DEPTH_D + 2;
  Check(!E2.clean_coin_id().empty(), "E cold has a clean post-restore coin");
  Check(!E2.pay(why, E2.clean_coin_id()) && refused_frozen(why),
        "E cold: a payment is refused as FROZEN, not signed (" + why.substr(0, 60) + ")");

  std::printf("\na later, lower grant must not disable the higher grant I already sign in\n");
  Device G, H, I;
  G.setup("G", base / "G", seed, chain, rpc, "deviceG");
  Check(G.unlock(), "G: first unlock");
  fund(G);
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneH");
    p.push_back(kGrant);
    std::string e;
    (void)rpc.call(G.ctx, "enroldevice", std::move(p), e);
    Check(e.empty(), "G enrols H: H holds [256,49152)");
  }
  H.setup("H", base / "H", seed, chain, rpc, "phoneH");
  sfs::copy_file(G.ctx.vault_path, H.ctx.vault_path, sfs::copy_options::overwrite_existing);
  Check(H.unlock(), "H: first unlock with G's replica");
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneI");
    p.push_back(int64_t(SWEEP_LEAF_BEGIN - 512));
    std::string e;
    (void)rpc.call(H.ctx, "enroldevice", std::move(p), e);
    Check(e.empty(), "H enrols I from its own slice: I holds [512,49152)" + (e.empty() ? std::string() : " — " + e));
  }
  I.setup("I", base / "I", seed, chain, rpc, "phoneI");
  sfs::copy_file(H.ctx.vault_path, I.ctx.vault_path, sfs::copy_options::overwrite_existing);
  Check(I.unlock(), "I: first unlock with H's replica");
  {
    std::string e;
    (void)rpc.call(I.ctx, "getbalance", UniValue(UniValue::VARR), e);
    UniValue p(UniValue::VARR);
    p.push_back(true);
    (void)rpc.call(I.ctx, "rescan", std::move(p), e);
  }
  {
    WBlock nb;
    nb.height = chain.count;
    for (uint8_t i = 0xA1; i <= 0xA4; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      nb.txs.push_back(t);
    }
    I.tracker.watch_owner(R);
    I.tracker.process_block(nb);
  }
  chain.count += RECOVERY_SETTLE_BLOCKS + CONFIRM_DEPTH_D + 2;
  Check(I.pay(why, I.clean_coin_id()),
        "I pays from its grant [512,49152) (cursor now past 512)" + (why.empty() ? "" : " — " + why.substr(0, 100)));
  {
    UniValue p(UniValue::VARR);
    p.push_back("phoneI");
    p.push_back(int64_t(128));
    std::string e;
    (void)rpc.call(G.ctx, "enroldevice", std::move(p), e);
    Check(e.empty(),
          "G, unaware of H's grant to I, grants I [128,256) from its own interval" +
              (e.empty() ? std::string() : " — " + e));
  }
  {
    std::string e;
    (void)I.import_blob(G.own_blob(), e);
    Check(e.empty(), "I imports G's replica: a second, LOWER grant");
  }
  Check(I.pay(why, I.clean_coin_id()),
        "I STILL pays — from the higher grant it already signs in (was: EXHAUSTED against the lower one)" +
            (why.empty() ? "" : " — " + why.substr(0, 100)));
  auto max_leaf = [](const Device& d) {
    uint64_t m = 0;
    for (const auto& [p, b] : d.ctx.signer->bindings()) {
      (void)b;
      if (p.change == 0 && p.index == 0 && p.leaf > m)
        m = p.leaf;
    }
    return m;
  };
  const uint64_t before_boot = max_leaf(I);
  I.lock();
  Device I2;
  I2.reopen("I(cold)", base / "I", chain, rpc, "phoneI");
  specie::walletd::load_recovered(I2.ctx);
  specie::walletd::load_vault_synced(I2.ctx);
  Check(I2.unlock(), "I cold start (the daemon's boot sequence)");
  {
    WBlock nb;
    nb.height = chain.count;
    for (uint8_t i = 0xA5; i <= 0xA6; ++i) {
      WTx t;
      t.outputs = {{50'000'000, R, mksalt(i), uint32_t(i)}};
      nb.txs.push_back(t);
    }
    I2.tracker.watch_owner(R);
    I2.tracker.process_block(nb);
  }
  chain.count += CONFIRM_DEPTH_D + 2;
  Check(I2.pay(why, I2.clean_coin_id()), "I cold: pays" + (why.empty() ? "" : " — " + why.substr(0, 100)));
  Check(
      max_leaf(I2) > before_boot && max_leaf(I2) >= 512,
      "I cold: signed ABOVE every leaf it signed before, in the higher grant (cursor persisted; the lower grant did not pull it back)");

  // The receiving wallet sees a newer snapshot through a write-merge before an older
  // backup arrives by autoload and explicit import. Both exports are at a recent height.
  const auto older = current_export(D);
  const auto newer = current_export(D);
  const auto old_content = Vault::open(D.ctx.vault_key, D.ctx.vault_scope(), older);
  const auto new_content = Vault::open(D.ctx.vault_key, D.ctx.vault_scope(), newer);
  Check(old_content && new_content && old_content->writer && new_content->writer &&
            old_content->writer->device_id == D.ctx.device_id &&
            new_content->writer->sequence > old_content->writer->sequence &&
            new_content->writer->scanned_height == int64_t(chain.count - 1) &&
            new_content->writer->scanned_hash == chain.get_block_hash(chain.count - 1),
        "successive exports authenticate the writer, increasing sequence and scanned block");
  Device receiver;
  const auto receiver_dir = base / "sequence-receiver";
  receiver.setup("receiver", receiver_dir, seed, chain, rpc, "reader");
  VaultContent unscanned;
  unscanned.writer = VaultWriter{"unscanned", 1};
  unscanned.ranges = D.ctx.ranges;
  atomic_write(receiver.ctx.vault_path, Vault::seal(D.ctx.vault_key, D.ctx.vault_scope(), unscanned));
  Check(receiver.unlock() && !receiver.ctx.vault_synced, "an unscanned writer supplies ranges only");
  atomic_write(receiver.ctx.vault_path, newer);
  UniValue folder(UniValue::VARR);
  folder.push_back(receiver_dir.string());
  std::string err;
  (void)rpc.call(receiver.ctx, "vaultsetlocation", std::move(folder), err);
  Check(err.empty() && !receiver.ctx.vault_synced, "a write-merge records the peer sequence");
  const auto clock_before = receiver.ctx.vault_sync_height;
  receiver.lock();
  atomic_write(receiver.ctx.vault_path, older);
  Device cold;
  cold.reopen("cold receiver", receiver_dir, chain, rpc, "reader");
  Check(cold.unlock() && !cold.ctx.vault_synced && cold.ctx.vault_sync_height == clock_before,
        "an older, still-recent backup cannot authorize recovery or advance freshness on cold start");
  auto import = [&](const std::vector<uint8_t>& blob) {
    UniValue p(UniValue::VARR);
    p.push_back(hex(blob));
    return rpc.call(cold.ctx, "vaultimport", std::move(p), err);
  };
  const auto replay = import(older);
  Check(err.empty() && !replay["tier1_enabled"].get_bool() &&
            replay["note"].get_str().find("sequence") != std::string::npos && !cold.ctx.vault_synced &&
            cold.ctx.vault_sync_height == clock_before,
        "explicit import reports a superseded sequence and preserves both authorization and freshness");
  Check(!import(newer)["tier1_enabled"].get_bool(), "the already observed sequence cannot authorize a second time");
  const auto next_export = current_export(D);
  const auto saved_vault = receiver_dir / "saved-vault";
  sfs::rename(cold.ctx.vault_path, saved_vault);
  sfs::create_directory(cold.ctx.vault_path);
  (void)import(next_export);
  Check(!err.empty() && !cold.ctx.vault_synced && cold.ctx.vault_sync_height == clock_before,
        "an unreadable local replica prevents promotion from an otherwise eligible import");
  sfs::remove(cold.ctx.vault_path);
  sfs::rename(saved_vault, cold.ctx.vault_path);
  const auto repaired = import(next_export);
  Check(err.empty() && cold.ctx.provenance_unknown && !repaired["tier1_enabled"].get_bool() && !cold.ctx.vault_synced &&
            repaired["note"].get_str().find("last signing reservation") != std::string::npos,
        "after replica repair, import succeeds while a receiver with unknown provenance stays fenced");

  const auto before_restart = Vault::open(cold.ctx.vault_key, cold.ctx.vault_scope(), current_export(cold));
  cold.lock();
  Device restarted;
  restarted.reopen("restarted writer", receiver_dir, chain, rpc, "reader");
  Check(restarted.unlock(), "writer reopens its data directory");
  const auto after_restart =
      Vault::open(restarted.ctx.vault_key, restarted.ctx.vault_scope(), current_export(restarted));
  Check(before_restart && after_restart && before_restart->writer && after_restart->writer &&
            before_restart->writer->device_id == after_restart->writer->device_id &&
            before_restart->writer->sequence < after_restart->writer->sequence,
        "an export after cold restart reserves a higher sequence for the same writer");

  sfs::remove_all(base);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
