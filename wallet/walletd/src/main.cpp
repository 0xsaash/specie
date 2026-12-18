// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-walletd, the local wallet daemon.
// Wires the key manager, the chain client (which talks to the node over cookie-authenticated HTTP),
// the node transaction seam (consensus serialize and digest) and the wallet JSON-RPC server.
// Parses options (see --help), refuses unsafe configurations such as the public demo seed on a real
// network or plaintext RPC to a non-loopback node, boots the wallet locked, unlocked or awaiting
// setup, then runs the idle-lock and background sync ticks until SIGINT or SIGTERM.
// The UI reads the RPC cookie from <datadir>/.cookie.

#include "node_tx.hpp"
#include "real_chain_client.hpp"
#include "seed_boot_policy.hpp"
#include "wallet_log.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"

#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/salt_source.h"

#include <sodium.h>

#include <algorithm>
#include <atomic>
#include <optional>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>

#include <fcntl.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <fstream>
#include <iterator>
#include <memory>
#include <string>
#include <thread>
#include <vector>

namespace {
std::atomic<bool> g_shutdown{false};
void OnSignal(int) {
  g_shutdown = true;
}

std::optional<specie::wallet::Network> ParseNet(const std::string& s) {
  if (s == "mainnet" || s == "main")
    return specie::wallet::Network::Mainnet;
  if (s == "testnet" || s == "test")
    return specie::wallet::Network::Testnet;
  if (s == "regtest" || s == "reg")
    return specie::wallet::Network::Regtest;
  return std::nullopt;
}
const char* NetChain(specie::wallet::Network n) {
  switch (n) {
  case specie::wallet::Network::Mainnet:
    return "mainnet";
  case specie::wallet::Network::Testnet:
    return "testnet";
  default:
    return "regtest";
  }
}
bool ParseHexSeed(const std::string& h, specie::wallet::Bip39Seed& out) {
  if (h.size() != 128)
    return false;
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    if (c >= 'A' && c <= 'F')
      return c - 'A' + 10;
    return -1;
  };
  for (int i = 0; i < 64; i++) {
    int hi = nib(h[2 * i]), lo = nib(h[2 * i + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out[i] = uint8_t((hi << 4) | lo);
  }
  return true;
}
void Log(const std::string& m) {
  wlog(specie::walletd::LogLevel::Info, "daemon", m);
}
}

int main(int argc, char** argv) {
  namespace fs = std::filesystem;
  ::umask(S_IRWXG | S_IRWXO);
  std::signal(SIGPIPE, SIG_IGN);
  {
    struct rlimit rl{};
    rl.rlim_cur = 0;
    rl.rlim_max = 0;
    ::setrlimit(RLIMIT_CORE, &rl);
  }
  specie::wallet::Network net = specie::wallet::Network::Regtest;
  int min_peers = -1;
  std::string datadir = "./specie-walletd-data";
  std::string node_endpoint = "127.0.0.1:29591";
  std::string node_cookie;
  bool allow_insecure_node_rpc = false;
  int rpcport = 18645;
  bool debug = false;
  bool await_setup = false;
  int64_t idle_lock_s = 0;
  uint32_t account = 0;
  std::string passphrase;
  specie::wallet::Bip39Seed seed{};
  specie::walletd::fill_demo_seed(seed.data(), seed.size());
  bool seed_from_cli = false;
  bool passphrase_from_cli = false;
  bool allow_insecure_seed = false;

  auto read_pw_file = [](const std::string& path) -> std::string {
    const int fd = ::open(path.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0)
      return {};
    struct stat st{};
    if (::fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_uid != ::geteuid() || (st.st_mode & (S_IRWXG | S_IRWXO))) {
      ::close(fd);
      return {};
    }
    std::string s;
    char buf[1024];
    ssize_t n;
    while ((n = ::read(fd, buf, sizeof(buf))) > 0)
      s.append(buf, size_t(n));
    sodium_memzero(buf, sizeof(buf));
    ::close(fd);
    if (n < 0) {
      sodium_memzero(s.data(), s.size());
      return {};
    }
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' '))
      s.pop_back();
    return s;
  };

  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    auto val = [&](const char* p) { return a.substr(std::string(p).size()); };
    if (a == "--help" || a == "-h") {
      std::printf(
          "specie-walletd — local wallet daemon (wallet JSON-RPC over cookie-auth HTTP)\n\n"
          "  --chain=<main|test|regtest>   network (default regtest)\n"
          "  --datadir=<path>              walletd datadir (its .cookie lives here)\n"
          "  --rpcport=<n>                 walletd RPC listen port (default 18645)\n"
          "  --node-endpoint=<host:port>   specied RPC endpoint (default 127.0.0.1:29591)\n"
          "  --node-cookie=<path>          specied's .cookie (to reach the node)\n"
          "  --allow-insecure-node-rpc     permit plaintext RPC to a NON-loopback node (unsafe: the\n"
          "                                node cookie + your queries travel in the clear; prefer an\n"
          "                                SSH tunnel or TLS proxy so the endpoint stays loopback)\n"
          "  --seed-hex=<128hex>           regtest only: BIP39 seed\n"
          "  --passphrase=<pw>             regtest only: encrypt or unlock seed.enc\n"
          "  --passphrase-file=<path>      read from an owner-only regular file\n"
          "  --idle-lock=<seconds>         auto-relock after N idle seconds (0 = off)\n"
          "  --min-peers=<n>               anti-rollback sign-gate connection floor (default: "
          "regtest 0 / testnet 1 / mainnet 3)\n"
          "  --await-setup                 GUI first-run: boot with NO wallet; await createwallet/importmnemonic\n"
          "  --i-know-this-is-insecure     allow the compiled-in demo seed on a real network (TESTING ONLY)\n"
          "  --debug                       verbose logging (per-RPC, node calls, body-scan)\n");
      return 0;
    }
    if (a.rfind("--chain=", 0) == 0) {
      auto n = ParseNet(val("--chain="));
      if (!n) {
        Log("unknown --chain (expected mainnet / testnet / regtest)");
        return 1;
      }
      net = *n;
    } else if (a.rfind("--datadir=", 0) == 0)
      datadir = val("--datadir=");
    else if (a.rfind("--rpcport=", 0) == 0) {
      try {
        rpcport = std::stoi(val("--rpcport="));
      } catch (...) {
        Log("bad --rpcport (not an integer)");
        return 1;
      }
      if (rpcport < 1 || rpcport > 65535) {
        Log("bad --rpcport (out of range 1-65535)");
        return 1;
      }
    } else if (a.rfind("--node-endpoint=", 0) == 0)
      node_endpoint = val("--node-endpoint=");
    else if (a.rfind("--node-cookie=", 0) == 0)
      node_cookie = val("--node-cookie=");
    else if (a == "--allow-insecure-node-rpc")
      allow_insecure_node_rpc = true;
    else if (a.rfind("--seed-hex=", 0) == 0) {
      if (!ParseHexSeed(val("--seed-hex="), seed)) {
        Log("bad --seed-hex");
        return 1;
      }
      seed_from_cli = true;
      Log("WARNING: --seed-hex is a SECRET on the command line — visible in `ps` and shell history. For a real "
          "wallet use an at-rest seed.enc (createwallet/importmnemonic), not a CLI seed.");
    } else if (a == "--i-know-this-is-insecure")
      allow_insecure_seed = true;
    else if (a.rfind("--passphrase=", 0) == 0) {
      passphrase_from_cli = true;
      passphrase = val("--passphrase=");
      Log("WARNING: --passphrase is a SECRET on the command line — visible in `ps` and shell history. "
          "Prefer --passphrase-file=<path> (headless) instead.");
    } else if (a.rfind("--passphrase-file=", 0) == 0) {
      passphrase = read_pw_file(val("--passphrase-file="));
      if (passphrase.empty()) {
        Log("--passphrase-file must be a nonempty regular file owned and readable only by this user");
        return 1;
      }
    } else if (a.rfind("--idle-lock=", 0) == 0) {
      try {
        idle_lock_s = std::stoll(val("--idle-lock="));
      } catch (...) {
        Log("bad --idle-lock (not an integer)");
        return 1;
      }
      if (idle_lock_s < 0 || idle_lock_s > 31'536'000) {
        Log("bad --idle-lock (expected 0..31536000 seconds)");
        return 1;
      }
    } else if (a.rfind("--min-peers=", 0) == 0) {
      try {
        min_peers = std::stoi(val("--min-peers="));
      } catch (...) {
        Log("bad --min-peers (not an integer)");
        return 1;
      }
      if (min_peers < 0) {
        Log("bad --min-peers (must be >= 0)");
        return 1;
      }
    } else if (a == "--await-setup")
      await_setup = true;
    else if (a == "--debug")
      debug = true;
    else {
      std::fputs("specie-walletd: unknown option (try --help)\n", stderr);
      return 1;
    }
  }
  if (net != specie::wallet::Network::Regtest && (seed_from_cli || passphrase_from_cli)) {
    sodium_memzero(seed.data(), seed.size());
    sodium_memzero(passphrase.data(), passphrase.size());
    Log("--seed-hex and --passphrase are restricted to regtest. Use --await-setup to create or restore a wallet "
        "and --passphrase-file to unlock it.");
    return 1;
  }
  if (debug)
    specie::walletd::set_log_level(specie::walletd::LogLevel::Debug);
  Log(std::string("log level = ") + (debug ? "debug (per-RPC + node + scan trace)" : "info (actions)"));
  if (node_cookie.empty()) {
    Log("WARNING: no --node-cookie; node RPC calls will fail auth");
  }

  const auto colon = node_endpoint.find(':');
  if (colon == std::string::npos) {
    Log("bad --node-endpoint (expected host:port): " + node_endpoint);
    return 1;
  }
  const std::string nhost = node_endpoint.substr(0, colon);
  int nport = 0;
  try {
    nport = std::stoi(node_endpoint.substr(colon + 1));
  } catch (...) {
    Log("bad --node-endpoint port (not a number): " + node_endpoint);
    return 1;
  }
  if (nport < 1 || nport > 65535) {
    Log("bad --node-endpoint port (out of range 1-65535): " + node_endpoint);
    return 1;
  }
  if (specie::walletd::node_rpc_insecure_forbidden(nhost, allow_insecure_node_rpc)) {
    Log("REFUSING plaintext node RPC to non-loopback endpoint '" + nhost +
        "': the node cookie and your "
        "queries would travel unencrypted, and a MITM would control the anti-rollback gates. Reach a remote "
        "node over an SSH tunnel or a TLS proxy (so the endpoint stays 127.0.0.1), or pass "
        "--allow-insecure-node-rpc if you already trust the network path.");
    return 1;
  }
  if (!specie::walletd::is_loopback_host(nhost))
    Log("WARNING: --allow-insecure-node-rpc set: talking to non-loopback node '" + nhost +
        "' over "
        "PLAINTEXT HTTP — the node cookie + your queries are exposed on the wire. Prefer an SSH tunnel / TLS "
        "proxy so the endpoint stays loopback.");

  if (std::error_code sec; fs::is_symlink(fs::symlink_status(fs::path(datadir), sec))) {
    Log("FATAL: --datadir '" + datadir +
        "' is a SYMLINK; refusing (it would chmod and populate the link's target). "
        "Point --datadir at a real directory.");
    return 1;
  }
  fs::create_directories(fs::path(datadir) / "keys");
  fs::create_directories(fs::path(datadir) / "pending");
  {
    std::error_code ec;
    fs::permissions(fs::path(datadir), fs::perms::owner_all, fs::perm_options::replace, ec);
  }

  {
    std::string lock_err;
    const int lock_fd = specie::walletd::lock_datadir(datadir, lock_err);
    if (lock_fd < 0) {
      Log("FATAL: " + lock_err);
      return 1;
    }
  }

  if (min_peers < 0)
    min_peers = (net == specie::wallet::Network::Regtest) ? 0 : (net == specie::wallet::Network::Testnet) ? 1 : 3;
  Log("anti-rollback sign gate: min_peers = " + std::to_string(min_peers) + " (" + NetChain(net) + ")");
  if (net == specie::wallet::Network::Mainnet && std::getenv("SPECIE_TEST_TREE_CACHE")) {
    ::unsetenv("SPECIE_TEST_TREE_CACHE");
    Log("WARNING: SPECIE_TEST_TREE_CACHE is set but this is MAINNET — IGNORED (trees are always folded from the seed)");
  }
  if (net == specie::wallet::Network::Mainnet && std::getenv("SPECIE_AT_REST_FAST_KDF")) {
    ::unsetenv("SPECIE_AT_REST_FAST_KDF");
    Log("WARNING: SPECIE_AT_REST_FAST_KDF is set but this is MAINNET — IGNORED (new seed.enc seals stay at the "
        "SENSITIVE Argon2id preset; the fast preset is for test tiers only)");
  }

  specie::walletd::RealChainClient chain(nhost, nport, node_cookie, min_peers);
  specie::wallet::CoinTracker tracker;
  tracker.set_reorg_logger(
      [](const std::string& m) { specie::walletd::wlog(specie::walletd::LogLevel::Info, "reorg", m); });
  specie::wallet::UrandomSalt salts;

  const std::string seed_path = (fs::path(datadir) / "seed.enc").string();
  const std::string keys_dir = (fs::path(datadir) / "keys").string();
  const std::string watchonly_path = (fs::path(datadir) / "watchonly.dat").string();

  specie::wallet::g_coinbase_maturity =
      (net == specie::wallet::Network::Regtest) ? 8 : specie::wallet::COINBASE_MATURITY_BLOCKS;

  specie::walletd::WalletContext ctx;

  try {
    ctx.installation_dir = specie::walletd::installation_directory();
    if (ctx.installation_dir.empty())
      throw std::runtime_error("wallet installation directory is unavailable");
  } catch (const std::exception& e) {
    Log(std::string("FATAL: ") + e.what());
    return 1;
  }
  ctx.min_peers = min_peers;
  ctx.net = net;
  ctx.allow_insecure_seed = allow_insecure_seed;
  ctx.tracker = &tracker;
  ctx.chain = &chain;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;
  ctx.node_endpoint = node_endpoint;
  ctx.keys_dir = keys_dir;
  ctx.watchonly_path = watchonly_path;
  ctx.history_path = (fs::path(datadir) / "history.dat").string();
  ctx.used_path = (fs::path(datadir) / "used.dat").string();
  ctx.invoices_path = (fs::path(datadir) / "invoices.dat").string();
  ctx.pending_dir = (fs::path(datadir) / "pending").string();
  ctx.binding_path = (fs::path(datadir) / "bindings.dat").string();
  ctx.highwater_path = (fs::path(keys_dir) / "highwater").string();
  ctx.fence_applied_path = (fs::path(keys_dir) / "fence.applied").string();
  ctx.origin_fresh_path = (fs::path(keys_dir) / "origin.fresh").string();
  ctx.vault_path = (fs::path(datadir) / "vault.bin").string();
  ctx.vault_location_path = (fs::path(datadir) / "vault.location").string();
  ctx.recovered_path = (fs::path(datadir) / "recovered.marker").string();
  ctx.backup_pending_path = (fs::path(datadir) / "backup.pending").string();
  ctx.vault_synced_path = (fs::path(datadir) / "vault.synced").string();
  ctx.vault_fresh_path = (fs::path(datadir) / "vault.fresh").string();
  specie::walletd::load_recovered(ctx);
  specie::walletd::load_vault_synced(ctx);
  ctx.account = account;

  if (specie::walletd::demo_seed_boot_forbidden(seed_from_cli,
                                                net == specie::wallet::Network::Regtest,
                                                allow_insecure_seed,
                                                fs::exists(seed_path),
                                                await_setup)) {
    Log(std::string("FATAL: refusing to boot a signing wallet from the compiled-in demo seed on ") + NetChain(net) +
        " — this seed is PUBLIC, so any funds sent to its addresses can be swept by anyone. Provide a real "
        "seed with --await-setup to create or restore a wallet. Use regtest for the public demo seed.");
    return 1;
  }

  if (await_setup && !fs::exists(seed_path)) {
    sodium_memzero(seed.data(), seed.size());
    ctx.seed_path = seed_path;
    Log("--await-setup: no wallet at " + seed_path + "; awaiting createwallet/importmnemonic over RPC");
  } else if (!passphrase.empty()) {
    if (!fs::exists(seed_path)) {
      if (net != specie::wallet::Network::Regtest && specie::walletd::is_demo_seed(seed.data(), seed.size())) {
        Log("refusing to seal the public demo seed on this network; use --await-setup");
        return 1;
      }
      if (specie::walletd::datadir_has_history(ctx)) {
        Log("FATAL: no seed.enc at " + seed_path +
            " but the datadir carries wallet history (bindings / used.dat / "
            "keys/highwater / markers) — refusing to seal a new seed over another wallet's state. Restore the "
            "recovery phrase with importmnemonic, or point --datadir at an empty directory.");
        sodium_memzero(seed.data(), seed.size());
        return 1;
      }
      {
        std::string cerr;
        if (!specie::walletd::declare_wallet_creation(ctx, seed, cerr)) {
          Log("FATAL: " + cerr);
          sodium_memzero(seed.data(), seed.size());
          return 1;
        }
      }
      std::vector<uint8_t> sb{'S'};
      sb.insert(sb.end(), seed.begin(), seed.end());
      specie::wallet::at_rest_write(seed_path, passphrase, sb);
      sodium_memzero(sb.data(), sb.size());
      Log("sealed new seed to " + seed_path + " (Argon2id + XChaCha20-Poly1305)");
    }
    sodium_memzero(seed.data(), seed.size());
    ctx.seed_path = seed_path;
    Log("unlocking at boot (--passphrase) — first unlock folds the active address's XMSS tree (H=16, ~5 s) ...");
    std::string err;
    const bool unlocked = specie::walletd::wallet_unlock(ctx, passphrase, err);
    sodium_memzero(passphrase.data(), passphrase.size());
    if (!unlocked) {
      Log("FATAL: " + err);
      return 1;
    }
    Log("unlocked; address " + specie::wallet::encode_address(net, ctx.km->active_root()));
  } else if (fs::exists(seed_path)) {
    ctx.seed_path = seed_path;
    const size_t watched = specie::walletd::load_watchonly(ctx);
    Log("seed.enc present; booting LOCKED — awaiting walletunlock" +
        (watched ? (" (watch-only: " + std::to_string(watched) + " root(s) loaded; balance/preview live)")
                 : std::string("")));
  } else {
    if (specie::walletd::is_demo_seed(seed.data(), seed.size()) && net != specie::wallet::Network::Regtest &&
        !allow_insecure_seed) {
      sodium_memzero(seed.data(), seed.size());
      Log(std::string("FATAL: refusing to build a signing wallet from the compiled-in PUBLIC demo seed on ") +
          NetChain(net) +
          " (supplied via --seed-hex) — its addresses are derivable by anyone and any funds "
          "are sweepable. Use a real seed, --chain=regtest, or --i-know-this-is-insecure.");
      return 1;
    }
    try {
      const bool legacy_creation_state = specie::walletd::datadir_in_creation_state(ctx);
      ctx.installation_device = specie::walletd::register_wallet_device(ctx.installation_dir, keys_dir, seed, net);
      ctx.km_store =
          std::make_unique<specie::wallet::KeyManager>(specie::wallet::KeyManager::open(keys_dir, seed, account));
      ctx.vault_key = specie::wallet::derive_vault_key(seed);
      ctx.vault_key_ready = true;
      const bool legacy_first_keygen = !ctx.km_store->has_root(account);
      if (legacy_first_keygen) {
        std::string cerr;
        if (!specie::walletd::declare_wallet_creation(ctx, seed, cerr)) {
          Log("FATAL: " + cerr);
          sodium_memzero(seed.data(), seed.size());
          return 1;
        }
      }
      sodium_memzero(seed.data(), seed.size());
      ctx.km_store->mlock_seed();
      ctx.km = ctx.km_store.get();
      if (legacy_first_keygen)
        Log("generating wallet key (xmss-root; folds the address's 2^16-leaf tree, ~5 s) ...");
      specie::walletd::build_bind_signer(ctx, account);
      if (legacy_first_keygen) {
        specie::walletd::persist_origin_fresh(ctx, true, legacy_creation_state);
        {
          std::error_code rec;
          fs::remove(specie::walletd::created_pending_path(ctx), rec);
        }
      }
      for (const auto& o : ctx.km_store->all_roots())
        tracker.watch_owner(o);
      specie::walletd::load_durable_state(ctx);
      Log("unlocked (legacy seed); address " + specie::wallet::encode_address(net, ctx.km->active_root()));
    } catch (const std::exception& e) {
      sodium_memzero(seed.data(), seed.size());
      Log(std::string("FATAL: legacy --seed-hex boot failed: ") + e.what());
      return 1;
    }
  }

  specie::walletd::WalletServerOptions opts;
  opts.datadir = datadir;
  opts.chaintype = NetChain(net);
  opts.port = rpcport;
  if (!specie::walletd::StartWalletRpcServer(ctx, opts)) {
    Log("FATAL: wallet RPC server failed to start");
    return 1;
  }
  Log("wallet JSON-RPC listening on port " + std::to_string(rpcport) + " (cookie auth: " + datadir +
      "/.cookie); node=" + node_endpoint + "; Ctrl-C to stop");

  std::signal(SIGINT, OnSignal);
  std::signal(SIGTERM, OnSignal);
  if (idle_lock_s > 0)
    Log("idle auto-relock enabled (" + std::to_string((long long)idle_lock_s) + "s)");
  Log("background sync tick enabled (every " +
      std::to_string((long long)(specie::walletd::SYNC_TICK_INTERVAL_MS / 1000)) +
      "s; drives the body scan to the node tip without any client poll)");
  while (!g_shutdown.load()) {
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
    if (idle_lock_s > 0)
      specie::walletd::wallet_idle_lock_tick(ctx, idle_lock_s * 1000);
    specie::walletd::wallet_sync_tick(ctx, specie::walletd::SYNC_TICK_INTERVAL_MS);
  }
  Log("shutdown; stopping wallet RPC server");
  specie::walletd::StopWalletRpcServer();
  return 0;
}
