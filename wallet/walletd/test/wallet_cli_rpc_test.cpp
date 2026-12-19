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

  const CliRun help = RunCli({dd, rp, "help", "getbalance"}, "");
  Check(help.code == 0 && help.out.find("getbalance") != std::string::npos,
        "help getbalance lists the method from the server");

  specie::walletd::StopWalletRpcServer();
  fs::remove_all(dir);
  std::printf("%s\n", g_fail ? "FAIL" : "ok");
  return g_fail ? 1 : 0;
}
