// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exercise the operator RPC against a real controlling terminal, including changes while a person is reading.
#include "bbox_harness.hpp"
#include "recovery_terminal.hpp"
#include "wallet_recovery_review.hpp"
#include "wallet_scan.hpp"
#include "wallet_replay.hpp"
#include "specie/wallet/bip39.h"

#include <atomic>
#include <csignal>
#include <cstdlib>
#include <fcntl.h>
#include <future>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/wait.h>

using namespace specie::walletd;
using namespace std::chrono_literals;

struct ReviewChain : FakeChain {
  WBlock receipt;
  unsigned tip_changes = 0;
  Hash get_block_hash(uint64_t h) override {
    auto hash = get_block(h).hash;
    if (h + 1 == count && tip_changes) {
      --tip_changes;
      hash[0] ^= 1;
    }
    return hash;
  }
  std::vector<WTx> pending;
  std::atomic<uint64_t> rate{0};
  WBlock get_block(uint64_t h) override { return h == receipt.height ? receipt : FakeChain::get_block(h); }
  uint64_t get_base_fee() override { return rate.load(); }
  std::vector<WTx> get_mempool() override { return pending; }
};

struct Reply {
  UniValue result;
  std::string error;
};

static void check_replacement(const sfs::path& base,
                              Terminal& tty,
                              Rpc& rpc,
                              const std::shared_ptr<RecoveryConsole>& console) {
  ReviewChain chain;
  constexpr uint32_t account = 7;
  const auto phrase = bip39_from_entropy(std::vector<uint8_t>(16, 0x6a));
  const auto seed = bip39_to_seed(phrase);
  const auto source_dir = base / "source-keys";
  sfs::create_directories(source_dir);
  auto source_keys = KeyManager::open(source_dir.string(), seed, account);
  const auto owner = source_keys.generate(0);
  WTx fund;
  fund.outputs = {{uint64_t(A_MAX), owner, mksalt(51), 5}, {uint64_t(A_MAX), owner, mksalt(51), 9}};
  chain.receipt.height = 5;
  chain.receipt.txs = {fund};
  const auto dir = base / "recovery";
  const auto registry = base / "installation";
  auto open = [&](Device& d, const sfs::path& location) {
    sfs::create_directories(location / "keys");
    d.reopen("disaster", location, chain, rpc, "");
    d.ctx.installation_dir = registry;
    d.ctx.account = account;
  };
  Device d;
  open(d, dir);
  const auto source = encode_address(d.ctx.net, owner);
  // It takes new chain activity at the edge of the minimum probe to discover this address.
  const auto receiving_root = source_keys.generate_change(RECOVERY_DESTINATION_PROBE);
  const auto dest = encode_address(d.ctx.net, receiving_root);
  const auto other = encode_address(d.ctx.net, mksalt(56));
  std::string pass = "short";
  auto prepare = [&](const std::string& to) {
    UniValue params(UniValue::VARR);
    params.push_back(phrase);
    params.push_back(pass);
    for (int i = 0; i < 3; ++i)
      params.push_back(false);
    params.push_back(to);
    Reply reply;
    reply.result = rpc.call(d.ctx, "importmnemonic", params, reply.error);
    return reply;
  };
  Check(prepare(dest).error.starts_with("RECOVERY_CONSOLE_REQUIRED:") && !sfs::exists(registry),
        "a remote request alone cannot establish recovery policy");
  d.ctx.recovery_console = console;
  auto confirm = [&](const std::string& to, bool accept) {
    auto task = std::async(std::launch::async, prepare, to);
    const auto screen = tty.prompt();
    Check(screen.find(to) != std::string::npos && screen.find("regtest, account 7") != std::string::npos,
          "operator sees the full destination, account and network");
    const auto at = screen.rfind("PIN ");
    tty.answer(accept ? "PIN " + screen.substr(at + 4, 8) + "\n" : "no\n");
    return task.get();
  };
  Check(confirm(dest, false).error.starts_with("RECOVERY_REVIEW_DECLINED:") && !sfs::exists(registry),
        "declining preserves the empty installation");
  Check(confirm(source, true).error.starts_with("RECOVERY_DESTINATION_OWNED:") && !sfs::exists(registry),
        "discovery rejects an owned destination before pinning");
  const auto near_change = encode_address(d.ctx.net, source_keys.generate_change(1));
  Check(confirm(near_change, true).error.starts_with("RECOVERY_DESTINATION_OWNED:") && !sfs::exists(registry),
        "an unused change address beyond the ordinary gap cannot be pinned");
  sfs::create_directories(base / "default-account");
  auto zero = KeyManager::open((base / "default-account").string(), seed, 0);
  Check(confirm(encode_address(d.ctx.net, zero.generate(1)), true).error.starts_with("RECOVERY_DESTINATION_OWNED:") &&
            !sfs::exists(registry),
        "account seven checks account zero before creating its installation");
  chain.tip_changes = 2;
  Check(confirm(dest, true).error.starts_with("RESTORE_TIP_CHANGED:") && !sfs::exists(registry) &&
            chain.tip_changes == 0,
        "two consecutive tip changes exhaust the retry before pinning");
  chain.tip_changes = 1;
  const auto prepared = confirm(dest, true);
  if (!prepared.result.isObject()) {
    Check(false, "prepare recovery-only wallet: " + prepared.error);
    return;
  }
  Check(prepared.result["status"].get_str() == "recovery_only" &&
            prepared.result["warning"].get_str().starts_with("WEAK_PASSPHRASE:") && chain.tip_changes == 0 &&
            !sfs::exists(dir / "vault.bin") &&
            d.ctx.signer->recovery_destination() == decode_address(d.ctx.net, dest) && d.ctx.ranges.empty(),
        "phrase restore pins the external destination without issuing normal grants");
  auto preview = [&](Device& wallet, const std::string& to) {
    UniValue params(UniValue::VARR);
    params.push_back(source);
    params.push_back(to);
    Reply reply;
    reply.result = rpc.call(wallet.ctx, "previewrecoverysweep", params, reply.error);
    return reply;
  };
  Check(preview(d, dest).result["inputs"].size() == 2 &&
            preview(d, other).error.starts_with("RECOVERY_DESTINATION_MISMATCH:"),
        "both twins are discoverable only in a quote for the fixed destination");
  std::string error;
  Check(!d.pay(error) && error.starts_with("RECOVERY_ONLY:") && d.ctx.signer->size() == 0 && chain.broadcasts == 0,
        "an ordinary payment refuses before reserving leaves or broadcasting");
  VaultContent passive;
  passive.writer = VaultWriter{"first-backup", 1, 0, {}};
  passive.recovery_leaves[{0, 0}].set(17);
  const auto blob = Vault::seal(d.ctx.vault_key, d.ctx.vault_scope(), passive);
  UniValue backup(UniValue::VARR);
  backup.push_back(hex(blob));
  const auto imported = rpc.call(d.ctx, "vaultimport", backup, error);
  Check(imported.isObject() && !d.ctx.vault_synced && d.ctx.signer->recovery_records_for(0, 0).leaves.test(17) &&
            !d.pay(error) && d.ctx.signer->size() == 0,
        "an authenticated passive import contributes exclusions and grants no ordinary authority");
  persist_wire(d.ctx, std::string(96, 'a'), {1, 2, 3});
  const auto pending = rpc.call(d.ctx, "rebroadcast", UniValue(UniValue::VARR), error);
  Check(pending.isArray() && pending.size() == 0 && chain.broadcasts == 0,
        "a file without a pinned recovery binding is excluded from replay");
  d.lock();
  Check(confirm(other, true).error.starts_with("RECOVERY_DESTINATION_MISMATCH:"),
        "re-import cannot change the approved destination");
  Device restarted;
  open(restarted, dir);
  if (!wallet_unlock(restarted.ctx, pass, error)) {
    Check(false, "unlock the recovery-only wallet on a new daemon");
    return;
  }
  Check(preview(restarted, dest).error.starts_with("RECOVERY_SCAN_REQUIRED:") &&
            preview(restarted, other).error.starts_with("RECOVERY_DESTINATION_MISMATCH:"),
        "restart enforces the pin before the fresh tracker has scanned");
  const auto rescanned = rpc.call(restarted.ctx, "rescan", UniValue(UniValue::VARR), error);
  const auto ready = preview(restarted, dest);
  Check(rescanned.isObject() && ready.result["inputs"].size() == 2 && !restarted.pay(error) &&
            error.starts_with("RECOVERY_ONLY:"),
        "after rescan both twins are visible and ordinary spending stays disabled");
  ReplayReservation batch;
  batch.owners[{0, 0}] = {0, 0, DISASTER_LEAF_BEGIN};
  batch.binding.replay.outputs = {{1000, receiving_root, {}}};
  Check(batch.permitted_by(*restarted.ctx.signer, *restarted.ctx.km),
        "the recorded batch initially passes destination checks");
  WTx edge;
  edge.outputs = {{1'000'000, source_keys.generate_change(RECOVERY_DESTINATION_PROBE - 1), mksalt(58), 21}};
  chain.receipt.txs.push_back(edge);
  rpc.call(restarted.ctx, "rescan", UniValue(UniValue::VARR), error);
  Check(error.starts_with("RECOVERY_DESTINATION_OWNED:"), "rescan identifies the newly discoverable destination");
  restarted.lock();
  Check(wallet_unlock(restarted.ctx, pass, error), "reopen after discovering the destination");
  Check(!batch.permitted_by(*restarted.ctx.signer, *restarted.ctx.km) &&
            preview(restarted, dest).error.starts_with("RECOVERY_DESTINATION_OWNED:"),
        "later discovery that the destination belongs to the seed blocks both quote and replay");
  restarted.lock();
  UniValue ordinary(UniValue::VARR);
  ordinary.push_back(phrase);
  ordinary.push_back(pass);
  ordinary.push_back(false);
  ordinary.push_back(true);
  rpc.call(restarted.ctx, "importmnemonic", ordinary, error);
  Check(error.find("RECOVERY_ONLY:") != std::string::npos,
        "sole-device reclaim cannot reopen a recovery wallet for signing");
  const auto copy = base / "copied-recovery";
  sfs::copy(dir, copy, sfs::copy_options::recursive);
  Device copied;
  open(copied, copy);
  Check(!wallet_unlock(copied.ctx, pass, error) && error.starts_with("RECOVERY_INSTALLATION_MISMATCH:"),
        "a directory copy cannot become a recovery writer");
  copied.ctx.installation_dir = base / "fresh-installation";
  UniValue unlock(UniValue::VARR);
  unlock.push_back(pass);
  for (int i = 0; i < 4; ++i) {
    rpc.call(copied.ctx, "walletunlock", unlock, error);
    Check(error.starts_with("RECOVERY_INSTALLATION_REQUIRED:") && copied.ctx.unlock_fails == 0 && !copied.ctx.signer,
          "a copy without the installation record fails without a passphrase penalty");
  }
  const auto next_account = base / "another-account";
  sfs::create_directories(next_account / "keys");
  const auto to = *decode_address(d.ctx.net, dest);
  prepare_disaster_recovery(registry,
                            next_account / "keys",
                            seed,
                            d.ctx.net,
                            account + 1,
                            to,
                            true,
                            recovery_probe_accounts(registry, seed, account + 1));
  Check(open_disaster_recovery(registry, next_account / "keys", seed, d.ctx.net, account + 1).recovery_destination ==
            to,
        "another account has its own recovery directory and the same destination");
  const auto inventory = recovery_probe_accounts(registry, seed, 11);
  Check(inventory == std::set<uint32_t>{0, account, account + 1, 11}, "the destination probe includes prior accounts");
  sfs::create_directories(base / "extra-account-keys");
  auto extra = KeyManager::open((base / "extra-account-keys").string(), seed, account + 1);
  Check(confirm(encode_address(d.ctx.net, extra.generate(0)), true).error.starts_with("RECOVERY_DESTINATION_OWNED:"),
        "an address in another admitted account is rejected before the existing pin is compared");
  try {
    register_wallet_device(registry, next_account / "keys", seed, d.ctx.net, account + 1, DeviceRegistration::Reclaim);
    Check(false, "ordinary device registration refused for the entire seed");
  } catch (const std::runtime_error& e) {
    Check(std::string_view(e.what()).starts_with("RECOVERY_ONLY:"),
          "ordinary device registration refused for the entire seed");
  }
  pass = "incorrect passphrase";
  for (int attempt = 0; attempt < 3; ++attempt)
    Check(prepare(dest).error == "wrong passphrase", "invalid sealed-seed passphrase counts as a miss");
  pass = "short";
  Check(d.ctx.unlock_fails == 3 && prepare(dest).error.starts_with("too many failed unlock attempts"),
        "recovery preparation checks cooldown before requesting terminal input");
}

static void check_review(const sfs::path& dir) {
  bool headless = false;
  try {
    RecoveryConsole console;
  } catch (const std::runtime_error& error) {
    headless = std::string_view(error.what()).starts_with("RECOVERY_CONSOLE_REQUIRED:");
  }
  Check(headless, "a process without a controlling terminal cannot enable recovery review");
  Terminal tty;
  Rpc rpc;
  ReviewChain chain;
  Device wallet;
  Bip39Seed seed{};
  seed.fill(0x5a);
  wallet.setup("review", dir, seed, chain, rpc, "primary");
  if (!wallet.unlock())
    throw std::runtime_error("could not open the review wallet");
  const auto owner = wallet.ctx.km->active_root();
  const auto other = wallet.ctx.km->generate_change(0);
  wallet.tracker.watch_owner(other);
  WTx fund;
  fund.outputs = {{uint64_t(A_MAX), owner, mksalt(51), 5}, {uint64_t(A_MAX), owner, mksalt(51), 9}};
  chain.receipt.height = 5;
  chain.receipt.txs = {fund};
  wallet.tracker.rewind_scan();
  sync_logged(wallet.ctx);
  const auto cursor = wallet.ctx.signer->next_leaf_for(0, 0);
  UniValue args(UniValue::VARR);
  args.push_back(encode_address(wallet.ctx.net, owner));
  args.push_back(encode_address(wallet.ctx.net, mksalt(47)));
  auto call = [&](const char* method, UniValue params) {
    Reply reply;
    reply.result = rpc.call(wallet.ctx, method, std::move(params), reply.error);
    return reply;
  };
  auto quote = [&] { return call("previewrecoverysweep", args).result; };
  const auto original = quote();
  const auto id = original["quote_id"].get_str();
  auto review_args = [&](const std::string& pin) {
    auto params = args;
    params.push_back(pin);
    return params;
  };
  auto review = [&](const std::string& pin) { return call("reviewrecoverysweep", review_args(pin)); };
  const auto disabled = review(id);
  const bool needs_console = disabled.error.starts_with("RECOVERY_CONSOLE_REQUIRED:");
  Check(needs_console, "an operator review requires the daemon console");
  if (!needs_console)
    return;
  wallet.ctx.recovery_console = std::make_shared<RecoveryConsole>();
  auto extra = review_args(id);
  extra.push_back(true);
  Check(call("reviewrecoverysweep", extra).result.isNull(), "an RPC flag cannot supply the terminal decision");
  Check(review(std::string(64, '0')).error.starts_with("RECOVERY_QUOTE_CHANGED:"),
        "a stale quote fails before prompting the operator");

  auto start = [&](const std::string& pin) { return std::async(std::launch::async, review, pin); };
  auto code = [](const std::string& prompt) { return prompt.substr(prompt.rfind("REPEAT ") + 7, 8); };
  auto first = start(id);
  const auto screen = tty.prompt();
  Check(original["outputs"].size() == 2 && screen.find(original.write(2)) != std::string::npos &&
            screen.find("independent control") != std::string::npos &&
            screen.find("no previous or concurrent") != std::string::npos,
        "the terminal displays the complete two-output quote and the first-use attestation");
  Check(review(id).error.starts_with("RECOVERY_REVIEW_BUSY:"), "only one prompt owns the operator terminal");
  tty.answer("FIRST " + code(screen) + "\n");
  const auto first_result = first.get().result;
  Check(first_result["quote_id"].write() == original["quote_id"].write() &&
            first_result["decision"].get_str() == "first_recovery",
        "the valid first-use decision identifies the reviewed quote");

  auto repeat = start(id);
  const auto empty_screen = tty.prompt();
  tty.answer("REPEAT " + code(empty_screen) + "\n");
  Check(repeat.get().result["decision"].get_str() == "blind_repeat",
        "an operator can disclose a blind repeat even when no recovery leaf is visible");
  auto declined = start(id);
  tty.prompt();
  tty.answer("yes\n");
  Check(declined.get().error.starts_with("RECOVERY_REVIEW_DECLINED:"), "a generic acknowledgment cancels the review");

  auto long_reply = start(id);
  tty.prompt();
  tty.answer(std::string(100, 'x') + "\n");
  Check(long_reply.get().error.starts_with("RECOVERY_REVIEW_DECLINED:"), "overlength terminal input cannot approve");
  auto ended = start(id);
  tty.prompt();
  tty.answer(std::string(1, '\x04'));
  Check(ended.get().error.starts_with("RECOVERY_REVIEW_CANCELLED:"), "terminal EOF is reported as cancellation");

  auto stale = start(id);
  const auto stale_screen = tty.prompt();
  chain.rate = 4'000'000;
  tty.answer("FIRST " + code(stale_screen) + "\n");
  Check(stale.get().error.starts_with("RECOVERY_QUOTE_CHANGED:"),
        "a fee change during human review invalidates the decision");
  chain.rate = 0;
  WTx previous;
  previous.inputs = {{mksalt(55), other, DISASTER_LEAF_BEGIN + 8, 17}};
  chain.pending = {previous};
  const auto known = quote();
  const auto known_id = known["quote_id"].get_str();
  chain.pending.clear();
  Check(known["known_recovery_leaves"].getInt<int>() == 0 && known["account_recovery_observed"].get_bool() &&
            known_id != id && quote()["quote_id"].get_str() == known_id,
        "evidence on another address survives eviction and changes the review of this source");
  auto contradicts = start(known_id);
  const auto warning = tty.prompt();
  Check(warning.find("Enter FIRST") == std::string::npos && warning.find("Only a warned repeat") != std::string::npos &&
            warning.find("replay an eligible original payment") != std::string::npos,
        "the repeat prompt offers exact replay first and explains the risk");
  tty.answer("FIRST " + code(warning) + "\n");
  Check(contradicts.get().error.starts_with("RECOVERY_REVIEW_DECLINED:"),
        "known recovery evidence rules out first use");
  auto accepted_repeat = start(known_id);
  const auto repeat_screen = tty.prompt();
  tty.answer("REPEAT " + code(repeat_screen) + "\n");
  Check(accepted_repeat.get().result["decision"].get_str() == "blind_repeat",
        "an explicit warned repeat can be reviewed");

  auto cancelled = start(known_id);
  tty.prompt();
  wallet.lock();
  if (!wallet.unlock())
    throw std::runtime_error("could not reopen the wallet during review");
  Check(cancelled.wait_for(2s) == std::future_status::ready &&
            cancelled.get().error.starts_with("RECOVERY_REVIEW_CANCELLED:"),
        "lock and reopen cancel the pending review without waiting for terminal input");
  Check(wallet.ctx.used_coins.empty() && wallet.ctx.signer->size() == 0 &&
            wallet.ctx.signer->next_leaf_for(0, 0) == cursor && chain.broadcasts == 0,
        "terminal decisions leave coins, bindings, the signing cursor and broadcasts untouched");
  check_replacement(dir / "replacement", tty, rpc, wallet.ctx.recovery_console);
}

int main() {
  // Create a session with no inherited controlling terminal; stdin and stdout remain on the CTest pipes.
  const auto child = fork();
  if (child < 0)
    return 1;
  if (child == 0) {
    if (setsid() < 0)
      return 1;
    signal(SIGHUP, SIG_IGN);
    setvbuf(stdout, nullptr, _IOLBF, 0);
    alarm(350);
    const auto dir = sfs::temp_directory_path() / ("specie-review-" + std::to_string(getpid()));
    try {
      check_review(dir);
    } catch (const std::exception& e) {
      Check(false, e.what());
    }
    sfs::remove_all(dir);
    return g_fail ? 1 : 0;
  }
  int status;
  return waitpid(child, &status, 0) == child && WIFEXITED(status) ? WEXITSTATUS(status) : 1;
}
