// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that specie-walletd never auto-unlocks a signing wallet from the compiled-in demo seed.
// The demo seed is publicly known, so any address derived from it could be swept by anyone.
// Checked in two layers:
//   (1) the pure boot-policy predicates (demo-seed refusal, loopback host check, seed blob parsing),
//   (2) the real specie-walletd binary: `--chain=main` with no seed exits non-zero before opening
//       the RPC port.
// Also covers symlinked datadir/keychain refusal, SIGPIPE/SIGTERM handling and RPC cookie cleanup.

#include "seed_boot_policy.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/bip39.h"

#include <algorithm>
#include <atomic>
#include <csignal>
#include <cerrno>
#include <system_error>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <functional>
#include <optional>
#include <string>
#include <vector>
#include <unistd.h>
#include <sys/wait.h>

static int g_fail = 0;
#define CHECK(cond, msg)                                                                                               \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      std::printf("  [FAIL] %s\n", (msg));                                                                             \
      ++g_fail;                                                                                                        \
    } else {                                                                                                           \
      std::printf("  [pass] %s\n", (msg));                                                                             \
    }                                                                                                                  \
  } while (0)

int main() {
  using specie::walletd::demo_seed_boot_forbidden;

  CHECK(demo_seed_boot_forbidden(false, false, false, false, false) == true, "demo seed on mainnet/testnet -> REFUSE");

  CHECK(demo_seed_boot_forbidden(false, true, false, false, false) == false,
        "demo seed on REGTEST -> allow (throwaway test net)");
  CHECK(demo_seed_boot_forbidden(true, false, false, false, false) == false,
        "--seed-hex on a real network -> allow (a deliberate user seed, not the demo)");
  CHECK(demo_seed_boot_forbidden(false, false, true, false, false) == false,
        "--i-know-this-is-insecure -> allow (explicit opt-in escape hatch)");
  CHECK(demo_seed_boot_forbidden(false, false, false, true, false) == false,
        "existing seed.enc -> boot PROCEEDS (coarse pre-filter) — the seed's PROVENANCE is decided at unlock "
        "by is_demo_seed on the DECRYPTED bytes, not by seed.enc merely existing");

  using specie::walletd::is_demo_seed;
  using specie::walletd::fill_demo_seed;
  unsigned char demo[64];
  fill_demo_seed(demo, sizeof(demo));
  CHECK(demo[0] == 0x42, "fill_demo_seed sets the 0x42 sentinel byte");
  CHECK(is_demo_seed(demo, sizeof(demo)) == true, "is_demo_seed recognizes the compiled-in demo constant");
  unsigned char real1[64];
  fill_demo_seed(real1, sizeof(real1));
  real1[7] = 0x01;
  CHECK(is_demo_seed(real1, sizeof(real1)) == false, "a seed with any non-zero tail byte is NOT the demo");
  unsigned char real2[64];
  for (auto& b : real2)
    b = 0;
  real2[0] = 0x43;
  CHECK(is_demo_seed(real2, sizeof(real2)) == false, "a different first byte is NOT the demo");
  unsigned char zeros[64];
  for (auto& b : zeros)
    b = 0;
  CHECK(is_demo_seed(zeros, sizeof(zeros)) == false, "an all-zero seed is NOT the demo (0x42 sentinel absent)");

  using specie::walletd::unlock_failure_is_demo_refusal;
  using specie::walletd::DEMO_SEED_REFUSED_PREFIX;
  CHECK(unlock_failure_is_demo_refusal(std::string(DEMO_SEED_REFUSED_PREFIX) + ": refusing ...") == true,
        "a DEMO_SEED_REFUSED-tagged failure is classified as the refusal (limiter exempt)");
  CHECK(unlock_failure_is_demo_refusal("wrong passphrase or corrupt seed.enc") == false,
        "a wrong-passphrase failure is NOT the refusal (limiter counts it)");
  CHECK(unlock_failure_is_demo_refusal("seed.enc malformed (bad recovery phrase or length)") == false,
        "a malformed-seed failure is NOT the refusal");
  CHECK(unlock_failure_is_demo_refusal("") == false, "an empty error is NOT the refusal");
  CHECK(unlock_failure_is_demo_refusal(std::string("note: ") + DEMO_SEED_REFUSED_PREFIX) == false,
        "the tag must be a PREFIX — a mention mid-string does not classify (no accidental exemption)");
  CHECK(demo_seed_boot_forbidden(false, false, false, false, true) == false,
        "--await-setup -> allow (GUI first-run creates a real seed; demo discarded)");
  CHECK(demo_seed_boot_forbidden(false, true, false, false, false) == false, "regtest is never refused");

  using specie::walletd::is_loopback_host;
  using specie::walletd::node_rpc_insecure_forbidden;
  CHECK(is_loopback_host("127.0.0.1"), "127.0.0.1 is loopback");
  CHECK(is_loopback_host("127.1.2.3"), "127.0.0.0/8 is loopback");
  CHECK(is_loopback_host("localhost"), "localhost is loopback");
  CHECK(is_loopback_host("::1") && is_loopback_host("[::1]"), "IPv6 ::1 (bare + bracketed) is loopback");
  CHECK(!is_loopback_host("10.0.0.5") && !is_loopback_host("node.example.com") && !is_loopback_host("0.0.0.0"),
        "a LAN/public/any host is NOT loopback");
  CHECK(!is_loopback_host("127.0.0.1.evil.com"), "BYPASS: '127.0.0.1.evil.com' (attacker DNS) is NOT loopback");
  CHECK(!is_loopback_host("127.0.0.1@evil.com"), "BYPASS: '127.0.0.1@evil.com' is NOT loopback");
  CHECK(!is_loopback_host("127.0.0.1x") && !is_loopback_host("127.0.0.256") && !is_loopback_host("127.0.0"),
        "trailing junk / out-of-range octet / too-few octets are NOT loopback");
  CHECK(is_loopback_host("127.0.0.2") && is_loopback_host("127.1.2.3"),
        "other numeric 127.0.0.0/8 hosts ARE loopback (a node may bind 127.0.0.2)");
  CHECK(node_rpc_insecure_forbidden("127.0.0.1.evil.com", false) == true,
        "the DNS-suffix bypass is REFUSED by the gate");
  CHECK(node_rpc_insecure_forbidden("node.example.com", false) == true, "plaintext RPC to a remote node -> REFUSE");
  CHECK(node_rpc_insecure_forbidden("10.0.0.5", false) == true, "plaintext RPC to a LAN node -> REFUSE");
  CHECK(node_rpc_insecure_forbidden("127.0.0.1", false) == false,
        "loopback -> allowed (plaintext never leaves the host)");
  CHECK(node_rpc_insecure_forbidden("node.example.com", true) == false,
        "--allow-insecure-node-rpc -> the explicit opt-in permits it");

  {
    using specie::walletd::seed_from_blob;
    std::vector<uint8_t> raw(64);
    for (size_t i = 0; i < 64; ++i)
      raw[i] = uint8_t(0xA0 + i);
    raw[0] = 'M';
    std::string mn;
    auto r = seed_from_blob(raw, &mn);
    CHECK(r && std::equal(r->begin(), r->end(), raw.begin()) && mn.empty(),
          "a 64-byte untagged raw seed starting with 0x4D ('M') reads as THAT raw seed (not 'malformed')");
    std::vector<uint8_t> tagged{'S'};
    tagged.insert(tagged.end(), raw.begin(), raw.end());
    r = seed_from_blob(tagged, nullptr);
    CHECK(r && std::equal(r->begin(), r->end(), raw.begin()), "'S' || 64 bytes reads as the raw seed");
    std::string p63;
    {
      auto pack = [](const std::vector<uint32_t>& idx11, uint32_t k) {
        std::vector<uint8_t> ent(16, 0);
        auto put = [&](uint32_t v, int pos, int n) {
          for (int b = 0; b < n; ++b) {
            const int bit = pos + b;
            if (v & (1u << (n - 1 - b)))
              ent[size_t(bit / 8)] |= uint8_t(0x80 >> (bit % 8));
          }
        };
        for (size_t i = 0; i < idx11.size(); ++i)
          put(idx11[i], int(i * 11), 11);
        put(k, 121, 7);
        return ent;
      };
      auto first_word = [&](const std::string& ph) { return ph.substr(0, ph.find(' ')); };
      std::vector<uint32_t> four;
      for (uint32_t i = 0; i < 2048 && four.size() < 40; ++i)
        if (first_word(specie::wallet::bip39_from_entropy(pack({i}, 0))).size() == 4)
          four.push_back(i);
      for (size_t start = 0; start + 11 <= four.size() && p63.empty(); ++start) {
        const std::vector<uint32_t> idx11(four.begin() + long(start), four.begin() + long(start) + 11);
        for (uint32_t k = 0; k < 128 && p63.empty(); ++k) {
          const std::string ph = specie::wallet::bip39_from_entropy(pack(idx11, k));
          if (ph.size() == 63 && specie::wallet::bip39_validate(ph))
            p63 = ph;
        }
      }
    }
    CHECK(!p63.empty(), "precondition: a 63-char valid 12-word phrase was CONSTRUCTED (hard fail, never skip)");
    if (!p63.empty()) {
      std::vector<uint8_t> mb{'M'};
      mb.insert(mb.end(), p63.begin(), p63.end());
      CHECK(mb.size() == 64, "precondition: the 'M'-tagged 63-char phrase is a 64-byte blob");
      std::string out;
      r = seed_from_blob(mb, &out);
      const auto want = specie::wallet::bip39_to_seed(p63);
      CHECK(r && out == p63 && std::equal(r->begin(), r->end(), want.begin()),
            "a 64-byte 'M' || VALID phrase reads as the PHRASE (validation decides, not the length)");
    }
    std::vector<uint8_t> bad{'M'};
    std::string junk(40, 'x');
    bad.insert(bad.end(), junk.begin(), junk.end());
    CHECK(!seed_from_blob(bad, nullptr),
          "'M' || an invalid phrase of another length is malformed (nullopt), not a raw seed");
    std::vector<uint8_t> valid{'M'};
    const std::string p24 = specie::wallet::bip39_generate(256);
    valid.insert(valid.end(), p24.begin(), p24.end());
    std::string out2;
    r = seed_from_blob(valid, &out2);
    CHECK(r && out2 == p24, "a normal 'M' || phrase still reads as the phrase");
  }

#ifdef SPECIE_WALLETD_BIN
  namespace fs = std::filesystem;
  const std::string dd = (fs::temp_directory_path() / ("wd_seedboot_" + std::to_string(::getpid()))).string();
  const auto installation = dd + ".installation";
  fs::remove_all(installation);
  setenv("SPECIE_FIXTURE_INSTALLATION", installation.c_str(), 1);
  const std::string out = dd + ".out";
  const std::string ddarg = "--datadir=" + dd;

  auto fork_child = [] {
    const pid_t pid = fork();
    if (pid < 0)
      throw std::system_error(errno, std::generic_category(), "fork walletd");
    return pid;
  };
  auto child_running = [](pid_t pid, int& code) {
    if (code != -2)
      return false;
    int status;
    pid_t result;
    do {
      result = waitpid(pid, &status, WNOHANG);
    } while (result < 0 && errno == EINTR);
    if (result == 0)
      return true;
    if (result < 0)
      throw std::system_error(errno, std::generic_category(), "wait for walletd");
    code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    return false;
  };
  auto stop_after_boot = [&](pid_t pid, int& code, bool listening) {
    if (listening) {
      kill(pid, SIGTERM);
      for (int i = 0; i < 100 && child_running(pid, code); ++i)
        usleep(100000);
    }
    // A boot that misses its readiness deadline still owns the datadir until it exits.
    if (child_running(pid, code)) {
      kill(pid, SIGKILL);
      while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {
      }
    }
  };

  struct Run {
    bool exited;
    int code;
    std::string log;
  };
  auto spawn = [&](std::vector<std::string> extra, std::function<void()> pre = {}) -> Run {
    std::error_code ec;
    fs::remove_all(dd, ec);
    fs::remove(out, ec);
    if (pre)
      pre();
    std::fflush(stdout);
    const pid_t pid = fork_child();
    if (pid == 0) {
      FILE* of = std::freopen(out.c_str(), "w", stdout);
      if (of)
        dup2(fileno(stdout), fileno(stderr));
      std::vector<std::string> args{SPECIE_WALLETD_BIN, ddarg};
      for (auto& e : extra)
        args.push_back(e);
      std::vector<char*> argv;
      for (auto& a : args)
        argv.push_back(a.data());
      argv.push_back(nullptr);
      execv(SPECIE_WALLETD_BIN, argv.data());
      _exit(127);
    }
    int code = -2;
    bool exited = false;
    for (int i = 0; i < 300; ++i) {
      int status = 0;
      if (waitpid(pid, &status, WNOHANG) == pid) {
        code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
        exited = true;
        break;
      }
      usleep(100000);
    }
    if (!exited) {
      kill(pid, SIGKILL);
      waitpid(pid, nullptr, 0);
    }
    std::ifstream f(out);
    std::stringstream ss;
    ss << f.rdbuf();
    return Run{exited, code, ss.str()};
  };

  {
    const Run r = spawn({"--chain=main"});
    CHECK(r.exited && r.code == 1, "specie-walletd --chain=main (compiled-in demo seed) EXITS 1 (refused, no boot)");
    CHECK(r.log.find("refusing to boot") != std::string::npos, "the refusal is logged (names the public-seed hazard)");
    CHECK(r.log.find("listening on port") == std::string::npos,
          "the RPC server is NOT started (refused before serving)");
  }
  {
    std::string demo_hex = "42";
    demo_hex.append(126, '0');
    const Run r = spawn({"--chain=main", "--seed-hex=" + demo_hex});
    CHECK(r.exited && r.code == 1,
          "--seed-hex=<demo bytes> --chain=main EXITS 1 (the legacy path refuses the public seed)");
    CHECK(r.log.find("restricted to regtest") != std::string::npos, "the secret flag restriction is logged");
    CHECK(r.log.find("listening on port") == std::string::npos, "the RPC server is NOT started for a pasted demo seed");
  }
  {
    const std::string marker = "fixture-secret-value";
    const Run r = spawn({"--passphrase=" + marker, "--chain=test"});
    CHECK(r.exited && r.code == 1 && r.log.find("restricted to regtest") != std::string::npos &&
              r.log.find(marker) == std::string::npos,
          "testnet refuses a command-line passphrase regardless of option order");
    const Run typo = spawn({"-passphrase=" + marker});
    CHECK(typo.exited && typo.code == 1 && typo.log.find("unknown option") != std::string::npos &&
              typo.log.find(marker) == std::string::npos,
          "unknown options do not disclose the supplied value");
    const auto pwfile = fs::path(dd) / "password";
    const Run insecure = spawn({"--passphrase-file=" + pwfile.string()}, [&] {
      fs::create_directories(dd);
      std::ofstream(pwfile) << marker;
      fs::permissions(pwfile, fs::perms::owner_read | fs::perms::group_read);
    });
    CHECK(insecure.exited && insecure.code == 1 && insecure.log.find("owned and readable only") != std::string::npos,
          "group-readable passphrase files are refused");
  }
  {
    const Run r = spawn({"--chain=regtest", "--passphrase=pw"}, [&] {
      std::error_code ec;
      fs::create_directories(fs::path(dd) / "keys", ec);
      ::symlink("/dev/null", (fs::path(dd) / "keys" / "keychain").c_str());
    });
    CHECK(
        r.exited && r.code == 1,
        "a symlinked keychain on the --passphrase boot EXITS 1 gracefully (not a signal-death abort with the seed on the stack)");
    CHECK(r.log.find("FATAL") != std::string::npos && r.log.find("UNREADABLE") != std::string::npos,
          "the boot logs the refusal and names the UNREADABLE keychain (caught inside wallet_unlock, not terminate())");
    CHECK(r.log.find("listening on port") == std::string::npos,
          "the RPC server is NOT started over a substituted keychain");
  }

  {
    std::error_code ecd;
    fs::remove_all(dd, ecd);
    fs::remove(out, ecd);
    std::string seed_hex;
    for (int i = 0; i < 64; ++i) {
      char b[3];
      std::snprintf(b, sizeof b, "%02x", (0x5e + i * 7) & 0xff);
      seed_hex += b;
    }
    const std::string port = std::to_string(20000 + (::getpid() % 20000));
    std::fflush(stdout);
    const pid_t pid = fork_child();
    if (pid == 0) {
      FILE* of = std::freopen(out.c_str(), "w", stdout);
      if (of)
        dup2(fileno(stdout), fileno(stderr));
      std::vector<std::string> args{SPECIE_WALLETD_BIN,
                                    ddarg,
                                    "--chain=regtest",
                                    "--seed-hex=" + seed_hex,
                                    "--rpcport=" + port,
                                    "--node-endpoint=127.0.0.1:1"};
      std::vector<char*> argv;
      for (auto& a : args)
        argv.push_back(a.data());
      argv.push_back(nullptr);
      execv(SPECIE_WALLETD_BIN, argv.data());
      _exit(127);
    }
    auto log_now = [&] {
      std::ifstream f(out);
      std::stringstream ss;
      ss << f.rdbuf();
      return ss.str();
    };
    int code = -2;
    bool listening = false;
    for (int i = 0; i < 600 && child_running(pid, code); ++i) {
      if (log_now().find("listening on port") != std::string::npos) {
        listening = true;
        break;
      }
      usleep(100000);
    }
    CHECK(listening, "W-precondition: a real daemon boots to 'listening' (regtest, random seed, unreachable node)");
    if (listening) {
      CHECK(fs::exists(fs::path(dd) / ".cookie"), "precondition: the RPC cookie exists while the daemon runs");
      kill(pid, SIGPIPE);
      usleep(500000);
      const bool survived = child_running(pid, code);
      CHECK(
          survived,
          "SIGPIPE does NOT kill the daemon (ignored process-wide: a dead log pipe / hung-up RPC client is an EPIPE, not a death)");
      if (survived) {
        kill(pid, SIGTERM);
        bool exited = false;
        for (int i = 0; i < 100; ++i) {
          if (!child_running(pid, code)) {
            exited = true;
            break;
          }
          usleep(100000);
        }
        if (!exited) {
          kill(pid, SIGKILL);
          waitpid(pid, nullptr, 0);
        }
        CHECK(exited && code == 0, "... and SIGTERM still shuts it down cleanly (exit 0)");
        CHECK(!fs::exists(fs::path(dd) / ".cookie"),
              "the RPC cookie is REMOVED on a clean stop (a credential must not outlive its process)");
      } else {
        std::printf("      daemon died on SIGPIPE (code %d = signal death)\n", code);
      }
    } else {
      if (child_running(pid, code)) {
        kill(pid, SIGKILL);
        waitpid(pid, nullptr, 0);
      }
      const std::string l = log_now();
      std::printf("      daemon never reached 'listening' (code %d); log tail:\n%s\n",
                  code,
                  l.substr(l.size() > 800 ? l.size() - 800 : 0).c_str());
    }
  }

  {
    std::error_code ece;
    fs::remove_all(dd, ece);
    fs::remove(out, ece);
    std::string seed_hex = "4d";
    for (int i = 0; i < 63; ++i) {
      char b[3];
      std::snprintf(b, sizeof b, "%02x", (0x31 + i * 5) & 0xff);
      seed_hex += b;
    }
    const std::string port = std::to_string(20000 + ((::getpid() + 7) % 20000));
    auto live_boot = [&](std::vector<std::string> extra) -> std::pair<bool, int> {
      fs::remove(out, ece);
      std::fflush(stdout);
      const pid_t pid = fork_child();
      if (pid == 0) {
        FILE* of = std::freopen(out.c_str(), "w", stdout);
        if (of)
          dup2(fileno(stdout), fileno(stderr));
        std::vector<std::string> args{SPECIE_WALLETD_BIN,
                                      ddarg,
                                      "--chain=regtest",
                                      "--rpcport=" + port,
                                      "--node-endpoint=127.0.0.1:1"};
        for (auto& e : extra)
          args.push_back(e);
        std::vector<char*> argv;
        for (auto& a : args)
          argv.push_back(a.data());
        argv.push_back(nullptr);
        execv(SPECIE_WALLETD_BIN, argv.data());
        _exit(127);
      }
      int code = -2;
      bool listening = false;
      for (int i = 0; i < 600 && child_running(pid, code); ++i) {
        std::ifstream f(out);
        std::stringstream ss;
        ss << f.rdbuf();
        if (ss.str().find("listening on port") != std::string::npos) {
          listening = true;
          break;
        }
        usleep(100000);
      }
      stop_after_boot(pid, code, listening);
      return {listening, code};
    };
    const auto b1 = live_boot({"--seed-hex=" + seed_hex, "--passphrase=pw"});
    CHECK(b1.first, "boot 1 (--seed-hex 4d... + --passphrase) seals seed.enc and reaches 'listening'");
    const auto b2 = live_boot({"--passphrase=pw"});
    if (!b2.first) {
      std::ifstream f(out);
      std::stringstream ss;
      ss << f.rdbuf();
      const std::string l = ss.str();
      std::printf("      boot 2 log tail: %s\n", l.substr(l.size() > 400 ? l.size() - 400 : 0).c_str());
    }
    CHECK(
        b2.first,
        "boot 2 (passphrase only) UNLOCKS the sealed 4d... seed and reaches 'listening' (was: 'seed.enc malformed' forever)");
  }

  {
    std::error_code ecf;
    fs::remove_all(dd, ecf);
    fs::remove(out, ecf);
    const fs::path victim = fs::temp_directory_path() / ("wd_symlink_victim_" + std::to_string(::getpid()));
    fs::remove_all(victim, ecf);
    fs::create_directories(victim);
    fs::permissions(victim,
                    fs::perms::owner_all | fs::perms::group_all | fs::perms::others_read | fs::perms::others_exec,
                    fs::perm_options::replace);
    const auto before = fs::status(victim).permissions();
    const Run r = spawn({"--chain=regtest", "--seed-hex=" + std::string(128, 'a')},
                        [&] { ::symlink(victim.c_str(), dd.c_str()); });
    CHECK(r.exited && r.code == 1, "a symlinked --datadir EXITS 1 (refused)");
    CHECK(r.log.find("SYMLINK") != std::string::npos, "the refusal names the symlink");
    CHECK(fs::status(victim).permissions() == before,
          "the link's TARGET was not chmod'd (still 0775, not clobbered to 0700)");
    CHECK(!fs::exists(victim / "keys") && !fs::exists(victim / ".cookie") && fs::is_empty(victim),
          "nothing was created in the target");
    fs::remove(dd, ecf);
    fs::remove_all(victim, ecf);
  }

  {
    const Run r = spawn({"--chain=regtest", "--seed-hex=" + std::string(128, 'b')}, [&] {
      std::error_code ec;
      fs::create_directories(fs::path(dd) / "keys", ec);
      ::symlink("/dev/null", (fs::path(dd) / "keys" / "keychain").c_str());
    });
    CHECK(r.exited && r.code == 1, "a symlinked keychain on the LEGACY boot EXITS 1 gracefully (not a signal death)");
    CHECK(r.log.find("FATAL: legacy --seed-hex boot failed") != std::string::npos, "the boundary names the failure");
  }

  {
    std::error_code ech;
    fs::remove_all(dd, ech);
    fs::remove(out, ech);
    const std::string port = std::to_string(20000 + ((::getpid() + 13) % 20000));
    std::atomic<bool> dummy{false};
    (void)dummy;
    auto boot_and_capture = [&](std::vector<std::string> extra) -> std::string {
      fs::remove(out, ech);
      std::fflush(stdout);
      const pid_t pid = fork_child();
      if (pid == 0) {
        FILE* of = std::freopen(out.c_str(), "w", stdout);
        if (of)
          dup2(fileno(stdout), fileno(stderr));
        std::vector<std::string> args{SPECIE_WALLETD_BIN,
                                      ddarg,
                                      "--chain=regtest",
                                      "--rpcport=" + port,
                                      "--node-endpoint=127.0.0.1:1"};
        for (auto& e : extra)
          args.push_back(e);
        std::vector<char*> argv;
        for (auto& a : args)
          argv.push_back(a.data());
        argv.push_back(nullptr);
        execv(SPECIE_WALLETD_BIN, argv.data());
        _exit(127);
      }
      int code = -2;
      bool listening = false;
      for (int i = 0; i < 600 && child_running(pid, code); ++i) {
        std::ifstream f(out);
        std::stringstream ss;
        ss << f.rdbuf();
        if (ss.str().find("listening on port") != std::string::npos) {
          listening = true;
          break;
        }
        usleep(100000);
      }
      stop_after_boot(pid, code, listening);
      std::ifstream f(out);
      std::stringstream ss;
      ss << f.rdbuf();
      return ss.str();
    };
    const std::string log = boot_and_capture({"--seed-hex=" + std::string(128, 'c')});
    CHECK(log.find("listening on port") != std::string::npos, "precondition: the legacy boot reaches 'listening'");
    CHECK(log.find("durable state loaded") != std::string::npos,
          "the legacy boot LOADS the durable state (used/fence/vault/recovery) like wallet_unlock");
    CHECK(
        fs::exists(fs::path(dd) / "keys" / "origin.fresh"),
        "a fresh legacy --seed-hex wallet carries a fresh ATTESTATION after boot (declared pre-wipe, verified under the live seed)");
    CHECK(log.find("provenance UNKNOWN") == std::string::npos, "... and the boot did not fall into UNKNOWN provenance");
  }

  {
    const Run r = spawn({"--chain=main"}, [&] { ::setenv("SPECIE_AT_REST_FAST_KDF", "1", 1); });
    ::unsetenv("SPECIE_AT_REST_FAST_KDF");
    CHECK(r.exited && r.code == 1, "precondition: the mainnet boot still exits 1 (demo-seed gate)");
    CHECK(r.log.find("SPECIE_AT_REST_FAST_KDF is set but this is MAINNET") != std::string::npos,
          "on MAINNET the fast-KDF knob is refused and logged (a leaked env var cannot weaken a mainnet seal)");
    const Run r2 = spawn({"--chain=regtest", "--seed-hex=" + std::string(128, 'd')},
                         [&] { ::setenv("SPECIE_AT_REST_FAST_KDF", "1", 1); });
    ::unsetenv("SPECIE_AT_REST_FAST_KDF");
    CHECK(r2.log.find("is set but this is MAINNET") == std::string::npos,
          "on regtest the knob is not refused (test tiers keep it)");
  }

  {
    const Run r = spawn({"--chain=regtest", "--seed-hex=" + std::string(128, 'e'), "--passphrase=pw"}, [&] {
      std::error_code ec;
      fs::create_directories(dd, ec);
      std::ofstream(fs::path(dd) / "bindings.dat", std::ios::binary).put('x');
    });
    CHECK(r.exited && r.code == 1, "--passphrase boot with history but no seed.enc EXITS 1 (refused)");
    CHECK(r.log.find("carries wallet history") != std::string::npos, "the refusal names the history");
    CHECK(!fs::exists(fs::path(dd) / "seed.enc"), "NO new seed.enc was sealed over the history");
  }

  std::error_code ec;
  fs::remove_all(installation, ec);
  fs::remove_all(dd, ec);
  fs::remove(out, ec);
#else
  std::printf("  [skip] SPECIE_WALLETD_BIN not defined — predicate-only run\n");
#endif

  std::printf(g_fail ? "\nFAILED: %d failure(s)\n" : "\nOK: %d failure(s)\n", g_fail);
  return g_fail ? 1 : 0;
}
