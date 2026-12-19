// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays traces from the vault state model through the real wallet entry points.
// Traces come from wallet/model/vault_state_model.py. Each step (boot, lock/unlock, send, vaultimport,
// enroldevice, vaultsetlocation, copy-the-replica bring-up, forbidden fresh install, time) runs on the
// bbox_harness Device and its outcome class is compared with the model's.
// The model is exhaustive within its bound but abstract; hand-written scenarios are concrete but few.
// A disagreement is either a model bug or a wallet bug.
// Mapping: a model leaf unit is UNIT_LEAVES real leaves (the top unit runs to SWEEP_LEAF_BEGIN); a model
// time unit is W/W_model blocks, so k units are fresh iff k <= W_model; the copy bring-up ritual
// (sync, recovery scan, a post-restore coin, cool-down) is one time unit.
#include "bbox_harness.hpp"
#include <fstream>
#include <map>
#include <memory>
#include <sstream>

namespace {
constexpr uint64_t UNIT_LEAVES = 64;
constexpr uint64_t K_MODEL = 4;
constexpr uint64_t W_MODEL = 2;
constexpr uint64_t BLOCKS_PER_UNIT = FRESHNESS_WINDOW_W / W_MODEL;
const std::map<std::string, std::string> DEVICE_IDS{{"A", "devA"}, {"B", "devB"}, {"C", "devC"}};

struct Install {
  std::unique_ptr<Device> dev;
  bool restored = false;
  std::vector<WBlock> funding;
  std::set<std::string> paid_with;
  int64_t last_leaf = -1;
};
std::set<uint64_t> bound_leaves(const Device& d) {
  std::set<uint64_t> out;
  if (d.ctx.signer)
    for (const auto& [p, b] : d.ctx.signer->bindings()) {
      (void)b;
      if (p.change == 0 && p.index == 0)
        out.insert(p.leaf);
    }
  return out;
}

std::string classify_pay(const std::string& why) {
  if (why.empty())
    return "OK";
  if (why.find("FROZEN") != std::string::npos)
    return "REFUSED_FROZEN";
  if (why.find("fresh") != std::string::npos || why.find("stale") != std::string::npos)
    return "REFUSED_STALE";
  if (why.find("leaf range") != std::string::npos)
    return "REFUSED_NO_RANGE";
  if (why.find("exhausted") != std::string::npos)
    return "REFUSED_EXHAUSTED";
  return "OTHER(" + why.substr(0, 80) + ")";
}
std::string classify_enrol(const std::string& e) {
  if (e.empty())
    return "OK";
  if (e.find("FROZEN") != std::string::npos)
    return "REFUSED_FROZEN";
  if (e.find("already holds") != std::string::npos)
    return "REFUSED_HOLDS";
  if (e.find("no enrolled leaf range") != std::string::npos ||
      e.find("effective interval is empty") != std::string::npos)
    return "REFUSED_NO_RANGE";
  if (e.find("whole range") != std::string::npos)
    return "REFUSED_WHOLE";
  if (e.find("cursor") != std::string::npos || e.find("exhausted") != std::string::npos)
    return "REFUSED_CURSOR";
  if (e.find("overlap") != std::string::npos)
    return "REFUSED_OVERLAP";
  return "OTHER(" + e.substr(0, 80) + ")";
}
}

int main(int argc, char** argv) {
  const std::string corpus = argc > 1 ? argv[1] : std::string(MODEL_TRACES_PATH);
  const size_t max_traces = argc > 2 ? size_t(std::atoi(argv[2])) : size_t(-1);
  std::ifstream in(corpus);
  if (!in) {
    std::printf("cannot open %s\n", corpus.c_str());
    return 2;
  }
  std::stringstream ss;
  ss << in.rdbuf();
  UniValue traces;
  if (!traces.read(ss.str()) || !traces.isArray()) {
    std::printf("corpus is not a JSON array\n");
    return 2;
  }
  std::array<uint8_t, 64> seed{};
  seed.fill(0x6A);
  const sfs::path base_all = sfs::temp_directory_path() / ("specie_wd_replay_" + std::to_string(::getpid()));
  sfs::remove_all(base_all);
  size_t ran = 0, failed_traces = 0, steps = 0;
  Rpc rpc;
  for (size_t ti = 0; ti < traces.size() && ran < max_traces; ++ti, ++ran) {
    const UniValue& tr = traces[ti];
    const std::string name = tr["name"].get_str();
    const sfs::path base = base_all / std::to_string(ti);
    FakeChain chain;
    std::map<std::string, Install> installs;
    std::optional<OwnerRoot> R;
    auto fund_at = [&](Install& ins, uint64_t height, uint8_t tag0) {
      WBlock b;
      b.height = height;
      for (uint8_t i = 0; i < 12; ++i) {
        WTx t;
        t.outputs = {{50'000'000, *R, mksalt(uint8_t(tag0 + i)), uint32_t(tag0 + i)}};
        b.txs.push_back(t);
      }
      ins.dev->tracker.watch_owner(*R);
      ins.dev->tracker.process_block(b);
      ins.funding.push_back(b);
    };
    auto bind_dev = [&](Install& ins) {
      if (!R)
        R = ins.dev->ctx.km->active_receive_address();
      ins.dev->paid_with = ins.paid_with;
      for (const auto& b : ins.funding) {
        ins.dev->tracker.watch_owner(*R);
        ins.dev->tracker.process_block(b);
      }
    };
    std::string first_mismatch;
    std::printf("[%s] %zu steps\n", name.c_str(), tr["steps"].size());
    for (size_t si = 0; si < tr["steps"].size() && first_mismatch.empty(); ++si, ++steps) {
      const UniValue& st = tr["steps"][si];
      const UniValue& a = st["action"];
      const std::string kind = a[0].get_str();
      const std::string expect = st["outcome"].get_str();
      std::string got = "OK";
      auto step_label = [&] {
        std::string l = kind;
        for (size_t k = 1; k < a.size(); ++k)
          l += "/" + (a[k].isStr() ? a[k].get_str() : a[k].write());
        return l;
      };
      if (kind == "tick") {
        chain.count += uint64_t(a[1].getInt<int64_t>()) * BLOCKS_PER_UNIT;
      } else if (kind == "install") {
        const std::string d = a[1].get_str();
        if (installs.count(d)) {
          got = "EXISTS";
        } else {
          Install& ins = installs[d];
          ins.dev = std::make_unique<Device>();
          ins.dev->setup(d, base / d, seed, chain, rpc, DEVICE_IDS.at(d));
          if (!ins.dev->unlock()) {
            got = "OTHER(unlock failed)";
          } else {
            bind_dev(ins);
            fund_at(ins, 5, uint8_t(0x10 * (installs.size())));
            got = installs.size() == 1 ? "CREATED" : "FORBIDDEN_INSTALL";
          }
        }
      } else if (kind == "copy") {
        const std::string d = a[1].get_str(), s = a[2].get_str();
        const sfs::path src = base / s / "vault.bin";
        if (installs.count(d))
          got = "EXISTS";
        else if (!sfs::exists(src))
          got = "NO_BLOB";
        else {
          Install& ins = installs[d];
          ins.dev = std::make_unique<Device>();
          ins.restored = true;
          ins.dev->setup(d, base / d, seed, chain, rpc, DEVICE_IDS.at(d));
          sfs::copy_file(src, base / d / "vault.bin", sfs::copy_options::overwrite_existing);
          if (!ins.dev->unlock())
            got = "OTHER(unlock failed)";
          else {
            bind_dev(ins);
            std::string e;
            (void)rpc.call(ins.dev->ctx, "getbalance", UniValue(UniValue::VARR), e);
            {
              UniValue p(UniValue::VARR);
              p.push_back(true);
              (void)rpc.call(ins.dev->ctx, "rescan", std::move(p), e);
            }
            fund_at(ins, chain.count, uint8_t(0x80 + 0x10 * installs.size()));
            chain.count += BLOCKS_PER_UNIT;
          }
        }
      } else if (kind == "pay") {
        Install& ins = installs.at(a[1].get_str());
        std::string why;
        const std::string coin = ins.restored ? ins.dev->clean_coin_id() : std::string();
        if (ins.restored && coin.empty())
          got = "OTHER(no clean coin left)";
        else {
          const std::set<uint64_t> before = bound_leaves(*ins.dev);
          ins.dev->pay(why, coin);
          got = classify_pay(why);
          ins.paid_with = ins.dev->paid_with;
          if (got == "OK") {
            int64_t signed_leaf = -1;
            for (uint64_t l : bound_leaves(*ins.dev))
              if (!before.count(l))
                signed_leaf = int64_t(l);
            if (signed_leaf < 0)
              got = "OTHER(paid but no new binding found)";
            else if (signed_leaf <= ins.last_leaf)
              got = "OTHER(cursor went backwards: leaf " + std::to_string(signed_leaf) + " after " +
                    std::to_string(ins.last_leaf) + ")";
            else {
              ins.last_leaf = signed_leaf;
              if (!st["iv"].isNull()) {
                const int64_t lo_u = st["iv"][0].getInt<int64_t>(), hi_u = st["iv"][1].getInt<int64_t>();
                const int64_t real_lo = lo_u * int64_t(UNIT_LEAVES);
                const int64_t real_hi =
                    hi_u >= int64_t(K_MODEL) ? int64_t(SWEEP_LEAF_BEGIN) : hi_u * int64_t(UNIT_LEAVES);
                if (signed_leaf < real_lo || signed_leaf >= real_hi)
                  got = "OTHER(signed leaf " + std::to_string(signed_leaf) + " outside the model's interval [" +
                        std::to_string(real_lo) + "," + std::to_string(real_hi) + "))";
              }
            }
          }
        }
      } else if (kind == "relock") {
        Install& ins = installs.at(a[1].get_str());
        ins.dev->lock();
        if (!ins.dev->unlock())
          got = "OTHER(unlock failed)";
        else if (ins.restored && ins.dev->ctx.recovered_height < 0)
          got = "OTHER(recovery height lost on relock)";
      } else if (kind == "boot") {
        const std::string d = a[1].get_str();
        Install& ins = installs.at(d);
        ins.dev = std::make_unique<Device>();
        ins.dev->reopen(d, base / d, chain, rpc, DEVICE_IDS.at(d));
        specie::walletd::load_recovered(ins.dev->ctx);
        specie::walletd::load_vault_synced(ins.dev->ctx);
        if (!ins.dev->unlock())
          got = "OTHER(unlock failed)";
        else {
          bind_dev(ins);
          if (ins.restored && ins.dev->ctx.recovered_height < 0)
            got = "OTHER(recovery height lost on cold start)";
        }
      } else if (kind == "import") {
        Install& ins = installs.at(a[1].get_str());
        const sfs::path src = base / a[2].get_str() / "vault.bin";
        std::vector<uint8_t> blob;
        if (!sfs::exists(src) || !specie::wallet::read_file(src.string(), blob) || blob.empty())
          got = "NO_BLOB";
        else {
          const size_t ranges_before = ins.dev->ctx.ranges.size();
          UniValue p(UniValue::VARR);
          p.push_back(hex(blob));
          std::string e;
          const UniValue r = rpc.call(ins.dev->ctx, "vaultimport", std::move(p), e);
          if (!e.empty())
            got = "OTHER(" + e.substr(0, 60) + ")";
          else if (r["range_conflicts"].getInt<int64_t>() > 0)
            got = "CONFLICT";
          else if (r["added"].getInt<int64_t>() > 0 || ins.dev->ctx.ranges.size() != ranges_before)
            got = "ADDED";
          else
            got = "NOTHING";
        }
      } else if (kind == "rewrite") {
        Install& ins = installs.at(a[1].get_str());
        VaultContent rw;
        rw.writer = VaultWriter{"test-writer", 1};
        for (const auto& r : ins.dev->ctx.ranges)
          if (r.device_id == ins.dev->ctx.device_id && !(r.range.lo == 0 && r.range.hi == LEAF_CAPACITY))
            rw.ranges.push_back(RangeRecord{r.device_id, r.change, LeafRange{0, LEAF_CAPACITY}});
        if (rw.ranges.empty())
          got = "NO_RECORD";
        else {
          UniValue p(UniValue::VARR);
          p.push_back(hex(Vault::seal(ins.dev->ctx.vault_key, ins.dev->ctx.vault_scope(), rw)));
          std::string e;
          const UniValue r = rpc.call(ins.dev->ctx, "vaultimport", std::move(p), e);
          got = !e.empty() ? "OTHER(" + e.substr(0, 60) + ")"
                           : (r["range_conflicts"].getInt<int64_t>() > 0 ? "CONFLICT" : "NOTHING");
        }
      } else if (kind == "setloc") {
        Install& ins = installs.at(a[1].get_str());
        const sfs::path dir = base / a[2].get_str();
        sfs::create_directories(dir);
        UniValue p(UniValue::VARR);
        p.push_back(dir.string());
        p.push_back(PASS);
        std::string e;
        (void)rpc.call(ins.dev->ctx, "vaultsetlocation", std::move(p), e);
        if (!e.empty())
          got = "OTHER(" + e.substr(0, 60) + ")";
      } else if (kind == "enrol") {
        Install& ins = installs.at(a[1].get_str());
        const int64_t leaves = st["real_leaves"].isNull() ? int64_t(UNIT_LEAVES) * a[3].getInt<int64_t>()
                                                          : st["real_leaves"].getInt<int64_t>();
        UniValue p(UniValue::VARR);
        p.push_back(DEVICE_IDS.at(a[2].get_str()));
        p.push_back(leaves);
        std::string e;
        (void)rpc.call(ins.dev->ctx, "enroldevice", std::move(p), e);
        got = classify_enrol(e);
      } else {
        got = "OTHER(unknown action)";
      }
      if (got != expect)
        first_mismatch =
            "step " + std::to_string(si) + " " + step_label() + ": model says " + expect + ", wallet says " + got;
    }
    if (first_mismatch.empty())
      std::printf("  [PASS] %s\n", name.c_str());
    else {
      std::printf("  [FAIL] %s — %s\n", name.c_str(), first_mismatch.c_str());
      ++failed_traces;
      ++g_fail;
    }
    for (auto& [n, ins] : installs)
      if (ins.dev && ins.dev->ctx.km)
        ins.dev->lock();
    installs.clear();
  }
  sfs::remove_all(base_all);
  std::printf("\n%s: %zu trace(s) replayed, %zu step(s), %zu disagreement(s)\n",
              failed_traces ? "FAILED" : "OK",
              ran,
              steps,
              failed_traces);
  return failed_traces ? 1 : 0;
}
