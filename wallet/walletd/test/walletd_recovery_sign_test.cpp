// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exercise first signing, lost replies, local resumption and a retired recovery transfer through RPC.
#include "bbox_harness.hpp"
#include "recovery_terminal.hpp"
#include "wallet_recovery_review.hpp"
#include "wallet_scan.hpp"
#include "wallet_vault_store.hpp"
#include "specie/wallet/bip39.h"
#include <atomic>
#include <csignal>
#include <future>
#include <sys/wait.h>

using namespace specie::walletd;
namespace {
struct RecoveryChain : FakeChain {
  WBlock credit;
  std::atomic<uint64_t> rate{0};
  std::vector<std::vector<uint8_t>> wires;
  std::vector<WTx> pending;
  uint64_t get_base_fee() override { return rate.load(); }
  WBlock get_block(uint64_t h) override { return h == credit.height ? credit : FakeChain::get_block(h); }
  std::vector<WTx> get_mempool() override { return pending; }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    wires.push_back(wire);
    if (++broadcasts == 1)
      throw std::runtime_error("lost node reply");
    return {};
  }
};
UniValue args(std::initializer_list<UniValue> fields) {
  UniValue a(UniValue::VARR);
  for (const auto& field : fields)
    a.push_back(field);
  return a;
}
UniValue invoke(Device& d, const char* method, UniValue params) {
  std::string err;
  auto result = d.rpc->call(d.ctx, method, std::move(params), err);
  if (!err.empty())
    throw std::runtime_error(std::string(method) + " " + err);
  return result;
}
// Fail a specific file before rename; the journal and the secondary coin holds use separate writes.
struct FailReplacement {
  explicit FailReplacement(const sfs::path& path) {
    set_crash_hook([dir = path.parent_path(), prefix = path.filename().string() + ".tmp."](const char* point) {
      if (std::string_view(point) != "pre_rename")
        return;
      for (const auto& entry : sfs::directory_iterator(dir))
        if (entry.path().filename().string().starts_with(prefix))
          throw std::runtime_error("injected replacement failure");
    });
  }
  ~FailReplacement() { clear_crash_hook(); }
};
void exercise(const sfs::path& base) {
  Rpc rpc;
  Terminal tty;
  const auto console = std::make_shared<RecoveryConsole>();
  RecoveryChain chain;
  const auto phrase = bip39_from_entropy(std::vector<uint8_t>(16, 0x4c));
  const auto seed = bip39_to_seed(phrase);
  sfs::create_directories(base / "keys");
  auto km = KeyManager::open((base / "keys").string(), seed, 0);
  std::array<std::string, 4> sources;
  WTx funding;
  for (uint8_t i = 0; i < sources.size(); ++i) {
    const auto owner = km.generate(i);
    sources[i] = encode_address(Network::Regtest, owner);
    funding.outputs.push_back({2'000'000, owner, mksalt(51 + i), uint32_t(i + 5)});
  }
  auto twin = funding.outputs.front();
  twin.slot = 18;
  funding.outputs.push_back(twin);
  chain.credit.height = 5;
  chain.credit.txs = {funding};
  const auto destination = encode_address(Network::Regtest, mksalt(77));
  auto open = [&](Device& d, const char* name) {
    const auto path = base / name;
    sfs::create_directories(path / "keys");
    d.reopen(name, path, chain, rpc, "");
    d.ctx.installation_dir = path.string() + "-registry";
    d.ctx.recovery_console = console;
  };
  auto prompt =
      [&](Device& device, const char* method, UniValue params, const std::string& action, const auto& on_display) {
        auto task = std::async(std::launch::async, [&] { return invoke(device, method, params); });
        std::string screen;
        try {
          screen = tty.prompt();
        } catch (...) {
          if (task.wait_for(std::chrono::milliseconds(0)) == std::future_status::ready)
            return task.get();
          console->cancel();
          throw;
        }
        const auto at = screen.rfind(action + " ");
        if (at == std::string::npos) {
          tty.answer("cancel\n");
          throw std::runtime_error("unexpected terminal challenge for " + action);
        }
        on_display(screen);
        tty.answer(action + " " + screen.substr(at + action.size() + 1, 8) + "\n");
        return task.get();
      };
  auto check_destination = [&](const std::string& screen) {
    Check(screen.find(destination) != std::string::npos, "terminal shows pinned destination");
  };
  auto refusal = [](auto&& call, std::string_view code) {
    try {
      call();
    } catch (const std::runtime_error& e) {
      return std::string_view(e.what()).find(code) != std::string_view::npos;
    }
    return false;
  };
  Device b, c;
  open(b, "B");
  open(c, "C");
  const auto receiver = invoke(c, "importmnemonic", args({phrase, PASS, false, false, true}));
  prompt(b, "importmnemonic", args({phrase, PASS, false, false, false, destination}), "PIN", check_destination);
  auto quoted = [&](Device& d, int index) {
    const auto q = invoke(d, "previewrecoverysweep", args({sources[index], destination}));
    return args({sources[index], destination, q["quote_id"]});
  };
  const auto first = quoted(b, 0);
  Check(refusal(
            [&] {
              auto task = std::async(std::launch::async, [&] { return invoke(b, "signrecoverysweep", first); });
              check_destination(tty.prompt());
              tty.answer("cancel\n");
              return task.get();
            },
            "RECOVERY_REVIEW_DECLINED"),
        "declining the recovery terminal prompt cancels without signing");
  Check(
      refusal(
          [&] { prompt(b, "signrecoverysweep", first, "FIRST", [&](const std::string&) { chain.rate = 4'000'000; }); },
          "RECOVERY_QUOTE_CHANGED"),
      "changed fee cancels the exact reviewed batch");
  chain.rate = 0;
  Check(b.ctx.signer->size() == 0 && chain.wires.empty(), "declined or changed quote reserves nothing");
  {
    FailReplacement failure(b.ctx.binding_path + ".next");
    Check(refusal([&] { prompt(b, "signrecoverysweep", first, "FIRST", check_destination); },
                  "injected replacement failure"),
          "a failed candidate write returns a storage error");
  }
  Check(!b.ctx.signer && chain.wires.empty(), "an ambiguous journal write locks the installation before broadcast");
  if (!b.unlock())
    throw std::runtime_error("failed to reopen after the candidate write");
  invoke(b, "rescan", args({}));
  Check(b.ctx.signer->size() == 0 && b.ctx.signer->recovery_use() == RecoveryUse::First,
        "an uncommitted candidate neither holds inputs nor changes first use");
  const auto recorded = prompt(b, "signrecoverysweep", first, "FIRST", check_destination);
  const auto original_wire = chain.wires.at(0);
  const auto cursor = b.ctx.km->durable_cursor(0, 0);
  Check(recorded["status"].get_str() == "recorded" && b.ctx.signer->size() == 1 &&
            b.ctx.signer->recovery_records_for(0, 0).leaves.count() == 1 && cursor == 0,
        "lost reply preserves one reservation for both twins without advancing the ordinary cursor");
  Check(invoke(b, "signrecoverysweep", first).write() == recorded.write() && chain.wires.size() == 1,
        "repeating a signed quote returns its receipt without drawing or broadcasting");
  b.lock();
  Device reopened;
  open(reopened, "B");
  if (!reopened.unlock())
    throw std::runtime_error("recovery restart failed");
  invoke(reopened, "rescan", args({}));
  Check(reopened.ctx.signer->recovery_use() == RecoveryUse::Resume,
        "local journal covers the last reservation across restart");
  const auto replay = invoke(reopened, "rebroadcast", args({recorded["txid"]}));
  Check(replay.isArray() && replay.size() == 1 && replay[0]["status"].get_str() == "resent" &&
            chain.wires.back() == original_wire && chain.wires.size() == 2,
        "restart regenerates the byte-identical signed transaction from the unsigned journal");
  VaultContent replica;
  Check(reopened.ctx.vault_path.empty() && !sfs::exists(base / "B" / "vault.bin") &&
            reopened.ctx.vault_sequences.empty() &&
            refusal([&] { invoke(reopened, "vaultexport", args({})); }, "RECOVERY_ONLY") &&
            refusal([&] { seal_writer_snapshot(reopened.ctx, replica); }, "RECOVERY_ONLY") &&
            refusal([&] { autosave_vault(reopened.ctx, true, true); }, "RECOVERY_ONLY") &&
            refusal([&] { autosave_vault(reopened.ctx, false, false); }, "RECOVERY_ONLY") &&
            reopened.ctx.vault_sequences.empty() && !sfs::exists(base / "B" / "vault.bin"),
        "exact replay and refused exports cannot create a writer sequence or signing replica");
  const auto address = invoke(reopened, "getaddress", args({}));
  Check(refusal([&] { invoke(reopened, "getnewaddress", args({})); }, "RECOVERY_ONLY") &&
            refusal([&] { invoke(reopened, "rotateaddress", args({})); }, "RECOVERY_ONLY") &&
            refusal([&] { invoke(reopened, "createinvoice", args({1'000'000})); }, "RECOVERY_ONLY") &&
            invoke(reopened, "getaddress", args({})).write() == address.write(),
        "the old receiving address stays readable and recovery cannot issue an invoice or address");
  --chain.count;
  sync_logged(reopened.ctx);
  Check(refusal([&] { quoted(reopened, 1); }, "NODE_REGRESSED") && reopened.ctx.signer->size() == 1,
        "a tracker caught up to a shorter ancestor cannot quote below its durable scan height");
  ++chain.count;
  sync_logged(reopened.ctx);
  const auto second = quoted(reopened, 1);
  Check(
      refusal(
          [&] { prompt(reopened, "signrecoverysweep", second, "RESUME", [&](const std::string&) { --chain.count; }); },
          "NODE_REGRESSED") &&
          reopened.ctx.signer->size() == 1 && chain.wires.size() == 2,
      "a tip regression during terminal confirmation prevents the reservation");
  ++chain.count;
  const auto holds = reopened.ctx.used_coins;
  UniValue saved;
  {
    FailReplacement failure(reopened.ctx.used_path);
    saved = prompt(reopened, "signrecoverysweep", second, "RESUME", check_destination);
  }
  Check(saved["status"].get_str() == "recorded" && saved["txid"].get_str().size() == 96 && !reopened.ctx.signer &&
            holds == reopened.ctx.used_coins && chain.wires.size() == 2,
        "a failed secondary write returns the committed txid, preserves live holds and sends nothing");
  if (!reopened.unlock())
    throw std::runtime_error("failed to reopen after the hold write");
  invoke(reopened, "rescan", args({}));
  Check(invoke(reopened, "signrecoverysweep", second).write() == saved.write() && reopened.ctx.signer->size() == 2 &&
            reopened.ctx.signer->recovery_use() == RecoveryUse::Resume,
        "retrying a recorded batch returns its original receipt and consumes no leaf");
  const auto retry = invoke(reopened, "rebroadcast", args({saved["txid"]}));
  Check(retry.size() == 1 && retry[0]["status"].get_str() == "resent", "the recorded batch is replayable");

  auto floors = reopened.ctx.highwater;
  floors.raise(0, 1, DISASTER_LEAF_BEGIN - 1);
  checkpoint_highwater(reopened.ctx, floors);
  const auto stage = invoke(reopened, "stagehandoff", args({receiver["destination_id"], receiver["receiver_request"]}));
  const auto retire = args({PASS, receiver["destination_id"], receiver["receiver_request"], stage["transfer_id"]});
  const auto delivery = invoke(reopened, "retirehandoff", retire);
  std::string error;
  Check(!wallet_unlock(reopened.ctx, PASS, error) && error.starts_with("HANDOFF_SOURCE_RETIRED"),
        "retired recovery source stays closed");
  Check(invoke(reopened, "retirehandoff", retire).write() == delivery.write(),
        "retirement redelivers the identical recovery package");
  const auto activation = args({PASS, delivery});
  WTx ordinary_spend;
  ordinary_spend.inputs.push_back({{}, km.generate(1), uint32_t(DISASTER_LEAF_BEGIN - 2), {}});
  chain.credit.txs.push_back(ordinary_spend);
  invoke(c, "activatehandoff", activation);
  if (!c.unlock())
    throw std::runtime_error("could not reopen the activated recovery receiver");
  Check(c.ctx.km->durable_cursor(0, 1) == 0 && c.ctx.highwater.high_water_for(0, 1) == 0,
        "a recovery-only handoff does not materialize transferred or observed ordinary cursors");
  invoke(c, "rescan", args({}));
  Check(c.ctx.signer->recovery_use() == RecoveryUse::Resume && !c.ctx.installation_device->primary &&
            c.ctx.signer->size() == 2 && c.ctx.ranges.empty() && !c.pay(error),
        "receiver inherits only the pinned recovery role");
  const auto third = quoted(c, 2);
  Check(prompt(c, "signrecoverysweep", third, "RESUME", check_destination)["status"].get_str() == "broadcast",
        "a retired recovery handoff resumes the verified journal");
  c.lock();
  Check(refusal([&] { invoke(c, "rebroadcast", args({recorded["txid"]})); }, "Open the wallet"),
        "a locked receiver must authenticate its role before replay");
  invoke(c, "activatehandoff", activation);
  if (!c.unlock())
    throw std::runtime_error("could not reopen the redelivered receiver");
  invoke(c, "rescan", args({}));
  Check(c.ctx.signer->size() == 3 && c.ctx.signer->recovery_use() == RecoveryUse::Resume,
        "exact redelivery preserves newer reservations");
  WTx observed;
  observed.inputs.push_back({{}, km.generate(1), uint32_t(DISASTER_LEAF_BEGIN + 42), {}});
  // Pick a different leaf even if the random original draw happened to be 42.
  if (c.ctx.signer->recovery_records_for(0, 1).leaves.test(42))
    ++*observed.inputs[0].leaf_index;
  chain.pending = {observed};
  const auto last = quoted(c, 3);
  Check(c.ctx.signer->size() == 3 && c.ctx.signer->recovery_use() == RecoveryUse::BlindRepeat,
        "an unexplained disaster index on another address requires explicit blind-repeat confirmation");
  Check(refusal([&] { prompt(c, "signrecoverysweep", last, "RESUME", check_destination); }, "RECOVERY_REVIEW_DECLINED"),
        "RESUME is refused once unexplained disaster-band evidence appears");
  const auto repeated = prompt(c, "signrecoverysweep", last, "REPEAT", [&](const std::string& text) {
    check_destination(text);
    Check(text.find("WARNING: prior disaster-recovery evidence exists") != std::string::npos &&
              text.find("collision risk") != std::string::npos,
          "blind-repeat prompt displays the unseen-leaf collision warning");
  });
  Check(repeated["status"].get_str() == "broadcast" && c.ctx.signer->size() == 4 &&
            c.ctx.signer->recovery_use() == RecoveryUse::BlindRepeat,
        "explicit REPEAT on the operator console signs a fresh batch and preserves blind-repeat status");
  Check(refusal([&] { invoke(c, "previewhandoff", args({std::string(32, '8')})); }, "RECOVERY_JOURNAL_UNVERIFIED"),
        "a blind-repeat installation cannot hand off as a verified recovery journal");
  chain.pending.clear();
  const auto head = c.ctx.installation_device->recovery_head;
  const auto leaves = c.ctx.signer->recovery_records_for(0, 1).leaves;
  uint32_t index = 0;
  while (leaves.test(index))
    ++index;
  c.lock();
  *observed.inputs[0].leaf_index = DISASTER_LEAF_BEGIN + index;
  WBlock disconnected;
  disconnected.height = chain.count;
  disconnected.txs = {observed};
  c.tracker.process_block(disconnected);
  c.tracker.disconnect_block(disconnected.height);
  if (!c.unlock())
    throw std::runtime_error("could not reopen with a locked-time observation");
  Check(c.ctx.signer->recovery_use() == RecoveryUse::BlindRepeat &&
            c.ctx.signer->recovery_records_for(0, 1).leaves.test(index),
        "restart preserves blind-repeat status and persists an observed leaf after block disconnect");
  Check(refusal([&] { invoke(c, "previewhandoff", args({std::string(32, '8')})); }, "RECOVERY_JOURNAL_UNVERIFIED"),
        "handoff stays refused across restart after a blind-repeat draw");

  c.lock();
  Check(sfs::remove(head), "removed the activated receiver's recovery head");
  if (!c.unlock())
    throw std::runtime_error("could not reopen the surviving bindings for replay");
  Check(c.ctx.signer->recovery_use() == RecoveryUse::Unverified &&
            c.ctx.signer->recovery_records_for(0, 1).leaves.test(index),
        "a missing head retains the durable leaf evidence and cannot authorize fresh signing");
  const auto passive = invoke(c, "rebroadcast", args({recorded["txid"]}));
  Check(passive.size() == 1 && passive[0]["status"].get_str() == "resent" && chain.wires.back() == original_wire,
        "the activated receiver can still replay the exact recorded transaction without a head");
}
}
int main() {
  const auto child = fork();
  if (child < 0)
    return 1;
  if (!child) {
    if (setsid() < 0)
      return 1;
    setvbuf(stdout, nullptr, _IOLBF, 0);
    signal(SIGHUP, SIG_IGN);
    alarm(240);
    const auto dir = sfs::temp_directory_path() / ("specie-recovery-sign-" + std::to_string(getpid()));
    try {
      exercise(dir);
    } catch (const std::exception& e) {
      Check(false, e.what());
    }
    sfs::remove_all(dir);
    return g_fail ? 1 : 0;
  }
  int status;
  return waitpid(child, &status, 0) == child && WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}
