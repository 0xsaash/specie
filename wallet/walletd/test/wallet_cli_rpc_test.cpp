// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end test of specie-wallet-cli against a live walletd RPC server.
// Starts a locked empty wallet (the --await-setup state), creates it through the
// CLI with the passphrase on stdin, unlocks, reads getbalance, and checks that a
// passphrase given as an argument is refused, an empty passphrase is refused, and
// a wrong cookie is reported as HTTP 401 naming the cookie path.

#include "wallet_rpc.hpp"
#include "wallet_server.hpp"

#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"
#include "node_tx.hpp"

#include <sys/wait.h>
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <stdexcept>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const std::string& w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w.c_str());
  if (!c)
    ++g_fail;
}

struct FakeChain : public ChainClient {
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 0; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t) override { throw std::runtime_error("no blocks"); }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
};

struct CliRun {
  int code = -1;
  std::string out;
  std::string err;
};

#ifndef SPECIE_WALLET_CLI_BIN
#define SPECIE_WALLET_CLI_BIN ""
#endif

static CliRun RunCli(const std::vector<std::string>& args, const std::string& input) {
  CliRun r;
  if (std::string(SPECIE_WALLET_CLI_BIN).empty()) {
    r.err = "SPECIE_WALLET_CLI_BIN unset";
    return r;
  }
  int in_p[2], out_p[2], err_p[2];
  if (pipe(in_p) || pipe(out_p) || pipe(err_p))
    throw std::runtime_error("pipe");
  const pid_t pid = fork();
  if (pid < 0)
    throw std::runtime_error("fork");
  if (pid == 0) {
    dup2(in_p[0], STDIN_FILENO);
    dup2(out_p[1], STDOUT_FILENO);
    dup2(err_p[1], STDERR_FILENO);
    close(in_p[0]);
    close(in_p[1]);
    close(out_p[0]);
    close(out_p[1]);
    close(err_p[0]);
    close(err_p[1]);
    std::vector<std::string> a{SPECIE_WALLET_CLI_BIN};
    a.insert(a.end(), args.begin(), args.end());
    std::vector<char*> argv;
    for (auto& s : a)
      argv.push_back(s.data());
    argv.push_back(nullptr);
    execv(SPECIE_WALLET_CLI_BIN, argv.data());
    _exit(127);
  }
  close(in_p[0]);
  close(out_p[1]);
  close(err_p[1]);
  if (!input.empty()) {
    const char* p = input.data();
    size_t n = input.size();
    while (n) {
      const ssize_t w = write(in_p[1], p, n);
      if (w <= 0)
        break;
      p += w;
      n -= static_cast<size_t>(w);
    }
  }
  close(in_p[1]);
  auto slurp = [](int fd) {
    std::string s;
    char buf[4096];
    ssize_t n;
    while ((n = read(fd, buf, sizeof buf)) > 0)
      s.append(buf, static_cast<size_t>(n));
    return s;
  };
  r.out = slurp(out_p[0]);
  r.err = slurp(err_p[0]);
  close(out_p[0]);
  close(err_p[0]);
  int status = 0;
  waitpid(pid, &status, 0);
  r.code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
  return r;
}

int main() {
  if (std::string(SPECIE_WALLET_CLI_BIN).empty()) {
    std::printf("  [skip] SPECIE_WALLET_CLI_BIN not defined\n");
    return 0;
  }

  const CliRun refused = RunCli({"createwallet", "secretpass"}, "");
  Check(refused.code != 0 && refused.err.find("refuses a passphrase") != std::string::npos,
        "createwallet with a passphrase argument is refused");
  Check(refused.out.find("mnemonic") == std::string::npos, "a refused createwallet prints no mnemonic");

  const CliRun refused_named = RunCli({"--named", "walletunlock", "passphrase=secretpass"}, "");
  Check(refused_named.code != 0 && refused_named.err.find("refuses") != std::string::npos,
        "walletunlock passphrase= on the command line is refused");

  const CliRun empty_pass = RunCli({"createwallet", "24"}, "\n");
  Check(empty_pass.code != 0 && empty_pass.err.find("passphrase must not be empty") != std::string::npos,
        "createwallet with an empty passphrase is refused");
  Check(empty_pass.out.find("mnemonic") == std::string::npos, "an empty passphrase prints no mnemonic");

  const CliRun vloc_pos = RunCli({"vaultsetlocation", "/tmp", "secretpass"}, "");
  Check(vloc_pos.code != 0 && vloc_pos.err.find("refuses a passphrase") != std::string::npos &&
            vloc_pos.err.find("secretpass") == std::string::npos,
        "vaultsetlocation refuses a positional passphrase without echoing it");

  const CliRun vloc_named = RunCli({"--named", "vaultsetlocation", "dir=/tmp", "passphrase=secretpass"}, "");
  Check(vloc_named.code != 0 && vloc_named.err.find("refuses") != std::string::npos &&
            vloc_named.err.find("secretpass") == std::string::npos,
        "vaultsetlocation refuses a named passphrase without echoing it");

  const CliRun retire_pos = RunCli({"retirehandoff", "secretpass", "dest", "req", "tid"}, "");
  Check(retire_pos.code != 0 && retire_pos.err.find("refuses a passphrase") != std::string::npos &&
            retire_pos.err.find("secretpass") == std::string::npos,
        "retirehandoff refuses a positional passphrase without echoing it");

  const CliRun retire_named = RunCli({"--named",
                                      "retirehandoff",
                                      "passphrase=secretpass",
                                      "destination_id=dest",
                                      "receiver_request=req",
                                      "transfer_id=tid"},
                                     "");
  Check(retire_named.code != 0 && retire_named.err.find("refuses") != std::string::npos &&
            retire_named.err.find("secretpass") == std::string::npos,
        "retirehandoff refuses a named passphrase without echoing it");

  const CliRun act_pos = RunCli({"activatehandoff", "secretpass", "{}"}, "");
  Check(act_pos.code != 0 && act_pos.err.find("refuses a passphrase") != std::string::npos &&
            act_pos.err.find("secretpass") == std::string::npos,
        "activatehandoff refuses a positional passphrase without echoing it");

  const CliRun act_bare = RunCli({"activatehandoff", "secretpass"}, "");
  Check(act_bare.code != 0 && act_bare.err.find("refuses a passphrase") != std::string::npos &&
            act_bare.err.find("secretpass") == std::string::npos,
        "activatehandoff refuses a non-JSON argument as a passphrase");

  const CliRun act_named = RunCli({"--named", "activatehandoff", "passphrase=secretpass", "handoff={}"}, "");
  Check(act_named.code != 0 && act_named.err.find("refuses") != std::string::npos &&
            act_named.err.find("secretpass") == std::string::npos,
        "activatehandoff refuses a named passphrase without echoing it");

  const CliRun retire_empty = RunCli({"retirehandoff", "dest", "req", "tid"}, "\n");
  Check(retire_empty.code != 0 && retire_empty.err.find("passphrase must not be empty") != std::string::npos,
        "retirehandoff refuses an empty passphrase on stdin");

  const CliRun act_empty = RunCli({"activatehandoff", "{}"}, "\n");
  Check(act_empty.code != 0 && act_empty.err.find("passphrase must not be empty") != std::string::npos,
        "activatehandoff refuses an empty passphrase on stdin");

  const CliRun bad_opt = RunCli({"--passphrase=supersecretvalue", "walletunlock"}, "");
  Check(bad_opt.code != 0 && bad_opt.err.find("unknown option --passphrase") != std::string::npos &&
            bad_opt.err.find("supersecretvalue") == std::string::npos,
        "an unknown --option=value diagnostic redacts the option value");

  FakeChain chain;
  CoinTracker tracker;
  UrandomSalt salts;
  specie::walletd::WalletContext ctx;
  const fs::path dir = fs::temp_directory_path() / ("wallet-cli-rpc-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  ctx.net = Network::Regtest;
  ctx.tracker = &tracker;
  ctx.chain = &chain;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.watchonly_path = (dir / "watchonly.dat").string();
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.observer_cookie = true;
  opts.port = 22000 + static_cast<int>(::getpid() % 20000);
  if (!specie::walletd::StartWalletRpcServer(ctx, opts)) {
    std::printf("FATAL: RPC server failed to start\n");
    return 1;
  }
  std::string cookie;
  for (int i = 0; i < 60 && cookie.empty(); ++i) {
    std::ifstream f(dir / ".cookie", std::ios::binary);
    cookie.assign((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    if (cookie.empty())
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  Check(!cookie.empty(), "cookie file appears after the RPC server starts");

  const std::string port = std::to_string(opts.port);
  const std::string dd = "--datadir=" + dir.string();
  const std::string rp = "--rpcport=" + port;
  const fs::path bad_cookie = dir / "wrong.cookie";
  {
    std::ofstream f(bad_cookie);
    f << "__cookie__:not-the-cookie\n";
  }
  const CliRun unauth = RunCli({dd, rp, "--rpccookiefile=" + bad_cookie.string(), "getbalance"}, "");
  Check(unauth.code != 0 && unauth.err.find("HTTP 401") != std::string::npos &&
            unauth.err.find(bad_cookie.string()) != std::string::npos,
        "a wrong cookie is reported as HTTP 401 naming the cookie path");
  const CliRun created = RunCli({dd, rp, "createwallet", "24"}, "testpass1\n");
  Check(created.code == 0 && created.out.find("mnemonic") != std::string::npos,
        "createwallet through the CLI with the passphrase on stdin succeeds");
  Check(created.out.find("testpass1") == std::string::npos, "the passphrase is not printed");

  const CliRun locked = RunCli({dd, rp, "walletlock"}, "");
  Check(locked.code == 0, "walletlock through the CLI");

  const CliRun unlocked = RunCli({dd, rp, "walletunlock"}, "testpass1\n");
  Check(unlocked.code == 0 && unlocked.out.find("unlocked") != std::string::npos,
        "walletunlock through the CLI with the passphrase on stdin");

  const CliRun bal = RunCli({dd, rp, "getbalance"}, "");
  Check(bal.code == 0 && bal.out.find("available_units") != std::string::npos,
        "getbalance through the CLI after unlock");

  const auto observer = "--rpccookiefile=" + (dir / ".observer.cookie").string();
  const CliRun observed = RunCli({dd, rp, observer, "getbalance"}, "");
  Check(observed.code == 0 && observed.out == bal.out, "the observer CLI reads the same unlocked wallet balance");

  const CliRun forbidden = RunCli({dd, rp, observer, "getaddress"}, "");
  Check(forbidden.code != 0 && forbidden.err.find("HTTP 403") != std::string::npos &&
            forbidden.err.find("getaddress") != std::string::npos,
        "a method disallowed for the observer cookie is reported as HTTP 403 naming the method");

  const CliRun help = RunCli({dd, rp, "help", "getbalance"}, "");
  Check(help.code == 0 && help.out.find("getbalance") != std::string::npos,
        "help getbalance lists the method from the server");

  const fs::path custom_backup = dir / "custom-backup";
  fs::create_directories(custom_backup);
  const CliRun vloc_no_pw = RunCli({dd, rp, "vaultsetlocation", custom_backup.string()}, "");
  Check(vloc_no_pw.code != 0 && vloc_no_pw.err.find("requires the wallet passphrase") != std::string::npos,
        "vaultsetlocation to a custom dir without stdin passphrase is rejected by the daemon");
  const CliRun vloc_ok = RunCli({dd, rp, "vaultsetlocation", custom_backup.string()}, "testpass1\n");
  Check(vloc_ok.code == 0 && vloc_ok.out.find("custom-backup") != std::string::npos &&
            vloc_ok.out.find("testpass1") == std::string::npos,
        "vaultsetlocation to a custom dir reads passphrase from stdin and succeeds");
  const CliRun vloc_approved = RunCli({dd, rp, "vaultsetlocation", dir.string()}, "");
  Check(vloc_approved.code == 0 && vloc_approved.out.find(dir.string()) != std::string::npos,
        "vaultsetlocation to the wallet datadir succeeds with empty stdin");
  const CliRun vloc_named_ok =
      RunCli({dd, rp, "--named", "vaultsetlocation", "dir=" + custom_backup.string()}, "testpass1\n");
  Check(vloc_named_ok.code == 0 && vloc_named_ok.out.find("custom-backup") != std::string::npos &&
            vloc_named_ok.out.find("testpass1") == std::string::npos,
        "vaultsetlocation --named reads passphrase from stdin and succeeds");

  const CliRun retire_bad_pw = RunCli({dd, rp, "retirehandoff", "dest", "00", "00"}, "wrongpass\n");
  Check(retire_bad_pw.code != 0 && retire_bad_pw.err.find("cannot authenticate") != std::string::npos &&
            retire_bad_pw.err.find("wrongpass") == std::string::npos,
        "retirehandoff sends stdin passphrase for daemon authentication");
  const CliRun retire_auth_ok = RunCli({dd, rp, "retirehandoff", "dest", "00", "00"}, "testpass1\n");
  Check(retire_auth_ok.code != 0 && retire_auth_ok.err.find("HANDOFF_DESTINATION_INVALID") != std::string::npos &&
            retire_auth_ok.err.find("testpass1") == std::string::npos,
        "retirehandoff authenticates with stdin passphrase and forwards destination arguments");

  const std::string pkg =
      R"({"source_id":"s","destination_id":"d","transfer_id":"00","blob_hex":"","authority_hex":""})";
  const CliRun act_auth_ok = RunCli({dd, rp, "activatehandoff", pkg}, "testpass1\n");
  Check(act_auth_ok.code != 0 && act_auth_ok.err.find("HANDOFF_DESTINATION_MISMATCH") != std::string::npos &&
            act_auth_ok.err.find("testpass1") == std::string::npos,
        "activatehandoff authenticates with stdin passphrase and forwards the handoff object");

  specie::walletd::StopWalletRpcServer();
  fs::remove_all(dir);
  std::printf("%s\n", g_fail ? "FAIL" : "ok");
  return g_fail ? 1 : 0;
}
