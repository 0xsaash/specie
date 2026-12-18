// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Drives RealChainClient against the node's real HTTP JSON-RPC server.
// Starts a live regtest node context with its RPC server and checks that the wallet's chain client
// speaks the node wire (cookie, Basic auth, JSON-RPC) for getblockcount, getbestblockhash,
// getcoin and waitfornewblock.
// Also unit-checks the client's parsing and safety paths: strict decoding of node responses,
// fail-closed sync posture, block identity checks, response-size and total-deadline limits,
// abort handling, and fee-check scoping for bridge lock transactions.

#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <node/node_context.hpp>
#include <rpc/rpc_server_init.hpp>
#include <tx/transaction.hpp>

#include "real_chain_client.hpp"
#include "specie/wallet/specie_wallet.h"
#include "wallet_log.hpp"

static_assert(specie::walletd::WALLET_TX_VERSION_BRIDGE_LOCK == specie::consensus::TX_VERSION_BRIDGE_LOCK,
              "wallet BRIDGE_LOCK tx version must match specie::consensus::TX_VERSION_BRIDGE_LOCK");

#include "specie/wallet/consts.h"
#include "specie/wallet/leaf_cursor.h"

#include <univalue.h>

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <arpa/inet.h>
#include <netinet/in.h>

#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>

namespace fs = std::filesystem;
using specie::walletd::RealChainClient;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static std::string hex(const specie::wallet::Hash& h) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (auto b : h) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}

static bool PortFree(int port) {
  const int s = ::socket(AF_INET, SOCK_STREAM, 0);
  if (s < 0)
    return false;
  sockaddr_in a{};
  a.sin_family = AF_INET;
  a.sin_port = htons(static_cast<uint16_t>(port));
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  const bool ok = ::bind(s, reinterpret_cast<sockaddr*>(&a), sizeof(a)) == 0;
  ::close(s);
  return ok;
}

static int PickFreePort() {
  const int base = 20000 + static_cast<int>(::getpid() % 20000);
  for (int i = 0; i < 512; ++i) {
    const int p = 20000 + ((base - 20000 + i) % 20000);
    if (PortFree(p))
      return p;
  }
  return base;
}

int main() {
  {
    using namespace std::chrono;
    std::signal(SIGPIPE, SIG_IGN);
    const fs::path ddir = fs::temp_directory_path() / ("specie-drip-" + std::to_string(::getpid()));
    fs::create_directories(ddir);
    const std::string cookie = (ddir / ".cookie").string();
    {
      std::ofstream(cookie) << "__cookie__:deadbeef";
    }
    const int ls = ::socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    ::setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    sockaddr_in a{};
    a.sin_family = AF_INET;
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    a.sin_port = 0;
    ::bind(ls, reinterpret_cast<sockaddr*>(&a), sizeof a);
    ::listen(ls, 8);
    socklen_t al = sizeof a;
    ::getsockname(ls, reinterpret_cast<sockaddr*>(&a), &al);
    const int port = ntohs(a.sin_port);
    std::atomic<bool> stop{false};
    bool wedged = false;
    std::thread drip([&] {
      while (!stop.load()) {
        const int c = ::accept(ls, nullptr, nullptr);
        if (c < 0)
          break;
        char buf[4096];
        (void)::recv(c, buf, sizeof buf, 0);
        const char* hdr = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 100000\r\n\r\n";
        (void)::send(c, hdr, std::strlen(hdr), 0);
        for (int i = 0; i < 400 && !stop.load(); ++i) {
          if (::send(c, " ", 1, 0) < 0)
            break;
          std::this_thread::sleep_for(milliseconds(300));
        }
        ::close(c);
      }
    });
    auto timed_call = [&](RealChainClient& c, seconds bound, std::string& err) -> long {
      std::atomic<bool> done{false};
      std::atomic<long> took{-1};
      std::string e;
      const auto t0 = steady_clock::now();
      std::thread th([&] {
        try {
          (void)c.get_block_count();
        } catch (const std::exception& ex) {
          e = ex.what();
        }
        took = duration_cast<milliseconds>(steady_clock::now() - t0).count();
        done = true;
      });
      while (!done.load() && steady_clock::now() - t0 < bound)
        std::this_thread::sleep_for(milliseconds(20));
      if (done.load()) {
        th.join();
        err = e;
        return took.load();
      }
      th.detach();
      wedged = true;
      err = "(call did not return within the bound)";
      return -1;
    };
    {
      using specie::walletd::sanitize_for_log;
      Check(sanitize_for_log("ok: bad-txns\nFORGED LINE\x1b[31mred\x7f\r") == "ok: bad-txns?FORGED LINE?[31mred??",
            "\\n, ESC, DEL and \\r become '?' — one log line stays one line");
      Check(sanitize_for_log("plain text, digits 123, punct !?:;") == "plain text, digits 123, punct !?:;",
            "printable text is untouched");
    }
    {
      using specie::walletd::block_count_from_height;
      Check(block_count_from_height(0) && *block_count_from_height(0) == 1, "height 0 -> count 1");
      Check(block_count_from_height(41) && *block_count_from_height(41) == 42, "height 41 -> count 42");
      Check(!block_count_from_height(-1), "a NEGATIVE node height is rejected (was: wrapped to ~2^64)");
      Check(!block_count_from_height(std::numeric_limits<int64_t>::max()),
            "INT64_MAX is rejected (was: height + 1 signed overflow)");
    }
    specie::walletd::set_node_call_timeout_s(2);
    RealChainClient c("127.0.0.1", port, cookie, 0);
    std::string e1;
    const long ms1 = timed_call(c, seconds(8), e1);
    Check(ms1 >= 1500 && ms1 <= 6000,
          "a slow-DRIP node (1 byte / 300 ms) is cut off by the 2 s TOTAL deadline (call returned ~2 s, not never)");
    Check(e1.find("TOTAL deadline") != std::string::npos,
          "... and the error names the total deadline (not a generic transport failure)");
    {
      const int ls2 = ::socket(AF_INET, SOCK_STREAM, 0);
      ::setsockopt(ls2, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
      sockaddr_in a2{};
      a2.sin_family = AF_INET;
      a2.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
      a2.sin_port = 0;
      ::bind(ls2, reinterpret_cast<sockaddr*>(&a2), sizeof a2);
      ::listen(ls2, 4);
      socklen_t al2 = sizeof a2;
      ::getsockname(ls2, reinterpret_cast<sockaddr*>(&a2), &al2);
      RealChainClient c2("127.0.0.1", ntohs(a2.sin_port), cookie, 0);
      std::atomic<size_t> sent{0};
      std::atomic<bool> big_mode{true};
      std::thread bigsrv([&] {
        const int c = ::accept(ls2, nullptr, nullptr);
        if (c < 0)
          return;
        char buf[4096];
        (void)::recv(c, buf, sizeof buf, 0);
        const size_t claim = specie::walletd::NODE_RESPONSE_MAX_BYTES * 2;
        const std::string hdr =
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: " + std::to_string(claim) +
            "\r\n\r\n";
        (void)::send(c, hdr.data(), hdr.size(), 0);
        std::vector<char> chunk(1 << 20, 'x');
        while (sent.load() < claim && big_mode.load()) {
          const auto n = ::send(c, chunk.data(), chunk.size(), 0);
          if (n <= 0)
            break;
          sent += size_t(n);
        }
        ::close(c);
      });
      specie::walletd::set_node_call_timeout_s(30);
      std::string eb;
      const long msb = timed_call(c2, seconds(40), eb);
      big_mode = false;
      ::shutdown(ls2, SHUT_RDWR);
      ::close(ls2);
      bigsrv.join();
      std::printf("      [cap] server sent %zu MiB before the client went away; call took %ld ms; err=%s\n",
                  sent.load() >> 20,
                  msb,
                  eb.substr(0, 60).c_str());
      Check(msb >= 0 && !eb.empty(), "an over-cap response is a transport ERROR, not a 256 MiB allocation");
      Check(sent.load() < specie::walletd::NODE_RESPONSE_MAX_BYTES + (8u << 20),
            "the client aborted at the cap — the server could not deliver the claimed body");
      Check(msb < 25000, "... and it aborted on the CAP, not on the 30 s deadline (no vacuous timeout pass)");
    }
    specie::walletd::request_node_io_abort();
    std::string e2;
    const long ms2 = timed_call(c, seconds(4), e2);
    Check(ms2 >= 0 && ms2 < 300 && e2.find("aborted") != std::string::npos,
          "with the abort raised, a node call fails IMMEDIATELY (before any I/O), naming the abort");
    specie::walletd::clear_node_io_abort();
    specie::walletd::set_node_call_timeout_s(6);
    std::atomic<bool> done3{false};
    std::string e3;
    long ms3 = -1;
    const auto t3 = steady_clock::now();
    std::thread th3([&] {
      try {
        (void)c.get_block_count();
      } catch (const std::exception& ex) {
        e3 = ex.what();
      }
      ms3 = duration_cast<milliseconds>(steady_clock::now() - t3).count();
      done3 = true;
    });
    std::this_thread::sleep_for(milliseconds(700));
    specie::walletd::request_node_io_abort();
    while (!done3.load() && steady_clock::now() - t3 < seconds(10))
      std::this_thread::sleep_for(milliseconds(20));
    if (done3.load())
      th3.join();
    else {
      th3.detach();
      wedged = true;
    }
    Check(
        done3.load() && ms3 >= 700 && ms3 < 2000 && e3.find("aborted") != std::string::npos,
        "an abort raised MID-call breaks the in-flight drip call within ~200 ms (not at its 6 s deadline, not never)");
    specie::walletd::clear_node_io_abort();
    specie::walletd::set_node_call_timeout_s(15);
    stop = true;
    ::shutdown(ls, SHUT_RDWR);
    ::close(ls);
    drip.join();
    fs::remove_all(ddir);
    if (wedged) {
      std::printf("\nFAILED: a node call never returned (the wedge) — %d failure(s)\n", g_fail);
      std::fflush(stdout);
      std::_Exit(1);
    }
  }

  {
    using specie::walletd::node_network_synced_from_info;
    auto info_ok = [] {
      UniValue u(UniValue::VOBJ);
      u.pushKV("initialblockdownload", false);
      u.pushKV("blocks", int64_t(100));
      u.pushKV("headers", int64_t(100));
      u.pushKV("chain", "regtest");
      return u;
    };
    const UniValue conns5(int64_t(5));
    {
      using specie::walletd::node_status_from_info;
      const auto ok = node_status_from_info(info_ok(), conns5);
      Check(ok.known && !ok.ibd && ok.blocks == 100 && ok.headers == 100 && ok.connections == 5,
            "a well-formed posture parses as known with every field");
      Check(ok.chain == "regtest", "the posture carries the node's chain name (getblockchaininfo.chain)");
      {
        UniValue nochain(UniValue::VOBJ);
        nochain.pushKV("initialblockdownload", false);
        nochain.pushKV("blocks", int64_t(100));
        nochain.pushKV("headers", int64_t(100));
        Check(!node_status_from_info(nochain, conns5).known, "a missing chain name -> known=false (fail closed)");
        UniValue badchain = info_ok();
        badchain.pushKV("chain", int64_t(3));
        Check(!node_status_from_info(badchain, conns5).known, "a non-string chain name -> known=false (fail closed)");
      }
      UniValue missing(UniValue::VOBJ);
      missing.pushKV("initialblockdownload", false);
      missing.pushKV("blocks", int64_t(100));
      Check(!node_status_from_info(missing, conns5).known, "a missing field -> known=false");
      UniValue wrong = info_ok();
      wrong.pushKV("blocks", "100");
      Check(!node_status_from_info(wrong, conns5).known, "a wrong-typed field -> known=false");
      Check(!node_status_from_info(UniValue(int64_t(1)), conns5).known, "a non-object info -> known=false");
      Check(!node_status_from_info(info_ok(), UniValue("5")).known, "a non-integer connection count -> known=false");
    }
    Check(node_network_synced_from_info(info_ok(), conns5, 3), "well-formed at-tip + 5 peers >= min 3 -> synced");
    {
      UniValue u(UniValue::VOBJ);
      u.pushKV("blocks", int64_t(100));
      u.pushKV("headers", int64_t(100));
      Check(!node_network_synced_from_info(u, conns5, 3), "missing initialblockdownload -> FAIL CLOSED");
    }
    {
      UniValue u(UniValue::VOBJ);
      u.pushKV("initialblockdownload", false);
      u.pushKV("headers", int64_t(100));
      Check(!node_network_synced_from_info(u, conns5, 3), "missing blocks -> FAIL CLOSED");
    }
    {
      UniValue u(UniValue::VOBJ);
      u.pushKV("initialblockdownload", false);
      u.pushKV("blocks", int64_t(100));
      Check(!node_network_synced_from_info(u, conns5, 3), "missing headers -> FAIL CLOSED");
    }
    Check(!node_network_synced_from_info(UniValue("nope"), conns5, 3), "non-object info -> FAIL CLOSED");
    Check(!node_network_synced_from_info(UniValue(UniValue::VNULL), conns5, 3), "null info -> FAIL CLOSED");
    {
      UniValue u(UniValue::VOBJ);
      u.pushKV("initialblockdownload", false);
      u.pushKV("blocks", std::string("oops"));
      u.pushKV("headers", int64_t(100));
      Check(!node_network_synced_from_info(u, conns5, 3), "wrong-typed 'blocks' (string) -> FAIL CLOSED");
    }
    Check(!node_network_synced_from_info(info_ok(), UniValue(std::string("lots")), 3),
          "non-integer getconnectioncount -> FAIL CLOSED");
    Check(!node_network_synced_from_info(info_ok(), UniValue(int64_t(2)), 3),
          "well-formed but 2 peers < min 3 -> not synced (the eclipse floor, end to end through the parse)");
  }

  {
    using specie::walletd::parse_tx_obj;
    const std::string W(96, '1');
    auto vin = [&](const std::string& owner, int64_t amt, bool with_leaf, int64_t leaf) {
      UniValue in(UniValue::VOBJ);
      in.pushKV("owner", owner);
      in.pushKV("salt", W);
      in.pushKV("amount", amt);
      if (with_leaf)
        in.pushKV("leaf_index", leaf);
      return in;
    };
    auto tx1 = [&](const UniValue& oneVin) {
      UniValue t(UniValue::VOBJ);
      t.pushKV("txid", W);
      UniValue v(UniValue::VARR);
      v.push_back(oneVin);
      t.pushKV("vin", v);
      t.pushKV("vout", UniValue(UniValue::VARR));
      return t;
    };
    auto threw = [&](const UniValue& t) {
      specie::wallet::WTx wt;
      try {
        parse_tx_obj(t, wt);
        return false;
      } catch (const std::exception&) {
        return true;
      }
    };

    {
      specie::wallet::WTx wt;
      bool ok = false;
      try {
        ok = parse_tx_obj(tx1(vin(W, 1000, true, 5)), wt);
      } catch (...) {
      }
      Check(ok && wt.inputs.size() == 1 && wt.inputs[0].leaf_index && *wt.inputs[0].leaf_index == 5,
            "a well-formed tx parses and preserves leaf_index");
    }
    {
      specie::wallet::WTx wt;
      bool ret = true, thr = false;
      UniValue notx(UniValue::VOBJ);
      try {
        ret = parse_tx_obj(notx, wt);
      } catch (...) {
        thr = true;
      }
      Check(!thr && !ret, "a non-tx object (no txid) returns false, not a throw");
    }

    {
      const auto good = tx1(vin(W, 1000, true, 5));
      const auto lookup = [&](const std::string&) { return good; };
      UniValue ids(UniValue::VARR);
      Check(specie::walletd::read_mempool(ids, lookup).empty(), "an empty mempool is available");
      ids.push_back(W);
      Check(specie::walletd::read_mempool(ids, lookup).size() == 1, "a complete listed transaction is retained");
      auto refused = [&](const UniValue& list, const auto& fetch) {
        try {
          (void)specie::walletd::read_mempool(list, fetch);
          return false;
        } catch (const std::exception&) {
          return true;
        }
      };
      Check(refused(UniValue(), lookup), "a malformed mempool listing is unavailable");
      UniValue no_inputs(UniValue::VOBJ);
      no_inputs.pushKV("txid", W);
      no_inputs.pushKV("vout", UniValue(UniValue::VARR));
      Check(refused(ids, [&](const std::string&) { return no_inputs; }), "a missing input array is unavailable");
      ids.push_back(std::string(96, '2'));
      Check(refused(ids, lookup), "a mismatched second transaction invalidates the entire mempool read");
      Check(refused(ids,
                    [&](const std::string& id) {
                      if (id != W)
                        throw std::runtime_error("listed transaction disappeared");
                      return good;
                    }),
            "a failed second lookup cannot return a partial mempool");
    }

    Check(threw(tx1(vin(W, -1, false, 0))), "negative amount -> throw (was: static_cast wrap to huge uint64)");
    Check(threw(tx1(vin(W, (int64_t(1) << 32), false, 0))), "amount > A_MAX -> throw");
    Check(threw(tx1(vin("zz", 1, false, 0))), "short/non-hex input owner -> throw (was: zeroed owner ingested)");
    Check(threw(tx1(vin(W, 1, true, int64_t(specie::wallet::LEAF_CAPACITY)))),
          "leaf_index == LEAF_CAPACITY -> throw (out of range)");
    Check(threw(tx1(vin(W, 1, true, (int64_t(1) << 32) + 5))),
          "leaf_index truncating mod 2^32 -> throw (was: undercounted fence -> LEAF REUSE)");
    Check(threw(tx1(vin(W, 1, true, -1))), "negative leaf_index -> throw");
    {
      UniValue t(UniValue::VOBJ);
      t.pushKV("txid", std::string("abcd"));
      t.pushKV("vin", UniValue(UniValue::VARR));
      t.pushKV("vout", UniValue(UniValue::VARR));
      Check(threw(t), "short txid -> throw (was: zeroed txid corrupts distinct-spend counting)");
    }
    {
      UniValue t(UniValue::VOBJ);
      t.pushKV("txid", W);
      t.pushKV("vin", UniValue(UniValue::VARR));
      UniValue vo(UniValue::VARR), o(UniValue::VOBJ);
      o.pushKV("amount", int64_t(5));
      o.pushKV("owner", std::string("nothex"));
      o.pushKV("salt", W);
      vo.push_back(o);
      t.pushKV("vout", vo);
      Check(threw(t), "non-hex output owner -> throw");
    }
  }

  {
    using specie::walletd::broadcast_disables_fee_check;
    auto wire = [](uint8_t version) { return std::vector<uint8_t>{version, 0, 0, 0, 0}; };
    Check(!broadcast_disables_fee_check(wire(1)), "v1 transfer KEEPS the fee check (node default ceiling)");
    Check(broadcast_disables_fee_check(wire(2)), "v2 BRIDGE_LOCK disables the fee check (a_lock false-positive)");
    Check(!broadcast_disables_fee_check(wire(3)), "v3 register KEEPS the fee check");
    Check(!broadcast_disables_fee_check({}), "empty wire -> keep the check (fail safe)");
    Check(specie::walletd::WALLET_TX_VERSION_BRIDGE_LOCK == specie::consensus::TX_VERSION_BRIDGE_LOCK,
          "wallet BRIDGE_LOCK version == node consensus constant (no hand-copy drift)");
  }

  {
    using specie::walletd::base_fee_from_header;
    auto header = [](UniValue fee) {
      UniValue h(UniValue::VOBJ);
      h.pushKV("basefee", fee);
      return h;
    };
    auto refused = [](const UniValue& h) {
      try {
        (void)base_fee_from_header(h);
        return false;
      } catch (const std::exception&) {
        return true;
      }
    };
    constexpr auto max_fee = specie::consensus::BASE_FEE_MAX;
    Check(base_fee_from_header(header(42)) == 42 && base_fee_from_header(header(0)) == 0 &&
              base_fee_from_header(header(max_fee)) == max_fee,
          "tip base fees include both zero and the consensus maximum");
    Check(refused(UniValue(UniValue::VOBJ)) && refused(UniValue()) && refused(UniValue("no header")),
          "missing fee or malformed header is refused");
    Check(refused(header(-1)) && refused(header(max_fee + 1)) && refused(header("0")) &&
              refused(header(UniValue(UniValue::VNUM, "1.5"))) && refused(header(UniValue())),
          "a fee must be an in-range JSON integer");
  }

  {
    using specie::walletd::verify_block_identity;
    const std::string H(64, 'a');
    const std::string OTHER(64, 'b');
    auto block = [](const std::string& hash, const UniValue& height, bool with_height) {
      UniValue b(UniValue::VOBJ);
      b.pushKV("hash", hash);
      if (with_height)
        b.pushKV("height", height);
      return b;
    };
    auto threw = [&](const UniValue& b, const std::string& want_hash, uint64_t want_h) {
      try {
        verify_block_identity(b, want_hash, want_h);
        return false;
      } catch (const std::exception&) {
        return true;
      }
    };
    Check(!threw(block(H, UniValue(int64_t(7)), true), H, 7), "block-identity: matching hash + height accepted");
    Check(threw(block(OTHER, UniValue(int64_t(7)), true), H, 7),
          "block-identity: WRONG hash -> throw (substituted block)");
    Check(threw(block(H, UniValue(int64_t(9)), true), H, 7),
          "block-identity: WRONG height -> throw (coins to wrong height / reorg evasion)");
    Check(threw(block(H, UniValue(int64_t(-1)), true), H, 7), "block-identity: negative height -> throw");
    Check(threw(block(H, UniValue(0), false), H, 7), "block-identity: MISSING height -> throw (getInt on null)");
    Check(threw(block(H, UniValue("seven"), true), H, 7), "block-identity: NON-NUMERIC height -> throw");
    Check(threw(block(std::string("zz"), UniValue(int64_t(7)), true), H, 7),
          "block-identity: non-hex served hash -> throw");
    Check(threw(UniValue("not-an-object"), H, 7), "block-identity: non-object getblock response -> throw");
  }

  const fs::path dir = fs::temp_directory_path() / ("specie-walletd-realchain-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  const int port = PickFreePort();

  auto node = specie::node::NodeContext::Create("regtest", dir);
  Check(node->Startup(), "NodeContext Startup (regtest)");

  specie::rpc::RpcServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  const bool rpc_up = specie::rpc::StartNodeRpcServer(*node, opts);
  Check(rpc_up, "node HTTP RPC server listening");
  if (!rpc_up) {
    std::printf("FATAL: RPC server failed to bind 127.0.0.1:%d (busy?) — clean fail\n", port);
    return 1;
  }

  const std::string cookie_path = (dir / ".cookie").string();
  for (int i = 0; i < 40; ++i) {
    std::ifstream f(cookie_path);
    if (f.good() && f.peek() != std::ifstream::traits_type::eof())
      break;
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }

  RealChainClient cli("127.0.0.1", port, cookie_path);

  bool ok = false;
  try {
    Check(cli.get_block_count() == 1, "get_block_count() == 1 (genesis-only count)");
    ok = true;
  } catch (const std::exception& e) {
    std::printf("  [FAIL] get_block_count threw: %s\n", e.what());
    ++g_fail;
  }

  if (ok) {
    Check(hex(cli.get_best_block_hash()).substr(0, 64) == node->BestBlockHashHex(), "get_best_block_hash matches node");

    Check(cli.get_base_fee() == 2, "get_base_fee() == 2 (genesis baseFee via getblockheader.basefee)");

    specie::wallet::Hash c{};
    c[0] = 0xDE;
    c[1] = 0xAD;
    Check(cli.get_coin(c).live == false, "get_coin(random).live == false");

    Check(cli.wait_for_new_block(200) == 0, "wait_for_new_block(200ms) returns tip 0");

    const uint64_t AMT = 50'000'000;
    specie::tx::Word owner{};
    owner[0] = 0xA1;
    specie::tx::Word salt = specie::tx::CoinbaseSalt(1, 0);
    specie::tx::Word cw{};
    Check(specie::tx::Commitment(AMT, owner, salt, cw), "compute coin commitment");
    specie::wallet::Hash ch{};
    std::copy(cw.begin(), cw.end(), ch.begin());
    Check(!cli.get_coin(ch).live, "coin not live before mint");
    Check(node->ConnectCoinbaseBlock({{AMT, owner}}) && node->Height() == 1, "mine coinbase to owner (height 1)");
    Check(cli.get_block_count() == 2, "get_block_count() == 2 after mint (count = height+1)");
    constexpr int REGTEST_MATURITY = 8;
    Check(!cli.get_coin(ch).live, "height-1 coinbase immature (not live yet)");
    for (int hh = 2; hh <= 1 + REGTEST_MATURITY; ++hh)
      Check(node->ConnectCoinbaseBlock({{AMT, owner}}) && node->Height() == hh,
            "mine coinbase to mature the height-1 coinbase");
    const auto mature = cli.get_block(1 + REGTEST_MATURITY);
    Check(mature.matured_slots.size() == 1, "raw block scan returns the slot assigned to the matured coinbase");
    Check(cli.get_coin(ch).live, "get_coin sees the matured coin live (over HTTP)");
    specie::wallet::WBlock blk0 = cli.get_block(0);
    specie::wallet::WBlock blk = cli.get_block(1);
    Check(blk.prev_hash == cli.get_block(0).hash && blk.prev_hash == cli.get_block_hash(0),
          "first block extends the actual genesis hash");
    specie::wallet::WBlock blk2 = cli.get_block(2);
    Check(blk.height == 1, "get_block(1) body-scan returns the block (height 1)");
    Check(blk0.hash != specie::wallet::Hash{} && blk.prev_hash == blk0.hash,
          "get_block(1).prev_hash links to get_block(0).hash");
    Check(blk2.prev_hash == blk.hash, "get_block(2).prev_hash links to get_block(1).hash");
    Check(blk.releases.empty(), "get_block(1) (ramp height) has empty releases");

    // Seed a funded bridge chain, commit its bridgeRoot in the next block, then connect a
    // post-ramp release block and verify RealChainClient::get_block parses releases[0].
    auto mkword = [](uint8_t seed) {
      specie::tx::Word w{};
      for (size_t i = 0; i < 12; ++i)
        w[i * 4] = static_cast<uint8_t>(seed + i);
      return w;
    };
    const specie::tx::Word chain_id = mkword(0x33);
    node->SeedBridgeForTest(chain_id, mkword(0x90), 500'000);
    Check(node->ConnectCoinbaseBlock({{AMT, owner}}) && node->Height() == 2 + REGTEST_MATURITY,
          "mine coinbase to commit seeded bridgeRoot");

    specie::tx::BlockRelease rel_req;
    rel_req.chain_id = chain_id;
    rel_req.gross = 100'000;
    rel_req.dest = mkword(0xD0);
    rel_req.nf = mkword(0x44);
    specie::tx::ReleaseWitness rel_w;
    rel_w.proof = std::vector<uint8_t>(256, 0xAB);
    rel_w.vk = std::vector<uint8_t>(64, 0xCD);
    for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
      rel_w.params[i] = mkword(static_cast<uint8_t>(0x51 + i));

    const auto rel_bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {rel_req}, {rel_w});
    Check(rel_bytes.has_value(), "assemble post-ramp release block template");
    if (rel_bytes) {
      const auto outcome = node->GrindAndSubmitTemplate(*rel_bytes);
      Check(outcome == specie::chainstate::BlockSubmitOutcome::CONNECTED, "submit post-ramp release block");
      const uint64_t rel_h = static_cast<uint64_t>(node->Height());
      specie::consensus::ReleaseEffect eff{};
      Check(specie::consensus::CheckRelease(rel_req, rel_h, eff) == specie::consensus::ReleaseGateError::Ok,
            "compute expected release effect");
      const specie::tx::Word expected_commit = specie::consensus::DeriveReleasedCoin(eff.net, rel_req.dest, rel_req.nf);
      const specie::wallet::WBlock rel_blk = cli.get_block(rel_h);
      Check(rel_blk.releases.size() == 1, "RealChainClient::get_block parses post-ramp release");
      if (rel_blk.releases.size() == 1) {
        const auto& got = rel_blk.releases[0];
        specie::tx::BlockBody accepted;
        int block_height = -1;
        Check(node->GetBlockBody(node->BestBlockHashHex(), accepted, block_height) && accepted.releases.size() == 1 &&
                  got.slot == accepted.releases.front().index,
              "release placement matches the accepted block");
        Check(got.amount == eff.net && got.gross == rel_req.gross && got.fee == eff.fee,
              "parsed release net/gross/fee match CheckRelease");
        Check(std::equal(got.owner.begin(), got.owner.end(), rel_req.dest.begin()) &&
                  std::equal(got.nf.begin(), got.nf.end(), rel_req.nf.begin()) &&
                  std::equal(got.chain_id.begin(), got.chain_id.end(), rel_req.chain_id.begin()),
              "parsed release owner/nf/chain_id match");
        specie::wallet::Hash got_commit{};
        Check(::specie_commit(got.amount, got.owner.data(), got.salt.data(), got_commit.data()) == 1 &&
                  std::equal(got_commit.begin(), got_commit.end(), expected_commit.begin()),
              "parsed release opening commits to DeriveReleasedCoin");
      }
    }

    bool bcast_rej = false;
    try {
      cli.broadcast(std::vector<uint8_t>{0, 1, 2, 3});
    } catch (const std::exception&) {
      bcast_rej = true;
    }
    Check(bcast_rej, "broadcast(garbage) rejected");

    RealChainClient bad("127.0.0.1", port, (dir / "nope.cookie").string());
    bool autherr = false;
    try {
      bad.get_block_count();
    } catch (const std::exception&) {
      autherr = true;
    }
    Check(autherr, "missing/bad cookie -> error");
    bool fee_unavailable = false;
    try {
      (void)bad.get_base_fee();
    } catch (const std::exception&) {
      fee_unavailable = true;
    }
    Check(fee_unavailable, "a failed node RPC cannot supply a zero base fee");
  }

  specie::rpc::StopNodeRpcServer();
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
