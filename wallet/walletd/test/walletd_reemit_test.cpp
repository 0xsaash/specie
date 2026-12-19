// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: re-emission of a transaction by re-signing it (wr:bind).
// The vault stores bindings, not wire bytes, so after a device-loss restore (or a crash between
// bind and persisting the wire) there is no .wire file to rebroadcast. rebroadcast therefore
// rebuilds the v1 wire from the binding and the coin tracker and signs it again.
// The test sends a payment, captures its wire, deletes the .wire file, rebroadcasts, and asserts
// the re-emitted wire equals the original bit for bit, so the digest matches and the signature
// verifies.

#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "node_tx.hpp"

#include "specie/wallet/abi.h"
#include "specie/wallet/address.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <unistd.h>

#include <array>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static bool Has(const std::string& s, const std::string& sub) {
  return s.find(sub) != std::string::npos;
}

static std::string Base64(const std::string& in) {
  static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  int val = 0, bits = -6;
  for (unsigned char c : in) {
    val = (val << 8) + c;
    bits += 8;
    while (bits >= 0) {
      out.push_back(T[(val >> bits) & 0x3f]);
      bits -= 6;
    }
  }
  if (bits > -6)
    out.push_back(T[((val << 8) >> (bits + 8)) & 0x3f]);
  while (out.size() % 4)
    out.push_back('=');
  return out;
}
static std::string ReadFile(const fs::path& p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

struct Resp {
  int code = 0;
  std::string body;
};
static void OnResp(evhttp_request* req, void* arg) {
  auto* r = static_cast<Resp*>(arg);
  if (!req) {
    r->code = -1;
    return;
  }
  r->code = evhttp_request_get_response_code(req);
  evbuffer* buf = evhttp_request_get_input_buffer(req);
  const size_t n = evbuffer_get_length(buf);
  r->body.resize(n);
  if (n)
    evbuffer_remove(buf, r->body.data(), n);
}
static Resp HttpPost(int port, const std::string& auth, const std::string& body) {
  Resp r;
  event_base* base = event_base_new();
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, "127.0.0.1", static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, 180);
  evhttp_request* req = evhttp_request_new(OnResp, &r);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", "127.0.0.1");
  evhttp_add_header(oh, "Authorization", ("Basic " + auth).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

struct RecordingChain : public ChainClient {
  std::string chain_name = "regtest";
  NodeStatus node_status() override { return {true, false, 19, 19, 1, chain_name}; }
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return 20; }
  Hash get_best_block_hash() override { return Hash{}; }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last = wire;
    ++n;
    Hash h{};
    h[0] = n;
    return h;
  }
  std::vector<uint8_t> last;
  uint8_t n = 0;
};

static Salt mksalt(uint8_t tag) {
  Salt s{};
  for (int b = 0; b < 48; ++b)
    s[b] = (b % 4 == 3) ? 0 : uint8_t((tag * 7 + b * 3 + 1) % 251);
  return s;
}
class CounterSalt : public SaltSource {
public:
  Salt next() override { return mksalt(uint8_t(0x40 + ctr_++)); }
  uint32_t ctr_ = 0;
};

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie-reemit-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  fs::create_directories(dir / "pending");
  const std::string PASS = "correct horse";
  std::array<uint8_t, 64> bip{};
  bip.fill(0x24);
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), bip.begin(), bip.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }

  RecordingChain chain;
  CoinTracker tracker;
  CounterSalt salts;

  WalletContext ctx;
  ctx.net = Network::Regtest;
  ctx.seed_path = (dir / "seed.enc").string();
  ctx.keys_dir = (dir / "keys").string();
  ctx.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
  ctx.binding_path = (dir / "bindings.dat").string();
  ctx.vault_path = (dir / "vault.bin").string();
  ctx.vault_location_path = (dir / "vault.location").string();
  ctx.vault_synced_path = (dir / "vault.synced").string();
  ctx.pending_dir = (dir / "pending").string();
  ctx.account = 0;
  ctx.chain = &chain;
  ctx.tracker = &tracker;
  ctx.salts = &salts;
  ctx.digest = specie::walletd::node_digest;
  ctx.serialize_signed = specie::walletd::node_serialize;

  std::string err;
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, bip, ce),
          "declare the wallet's creation before its first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "wallet_unlock");
  if (!ctx.km) {
    std::printf("FATAL: unlock: %s\n", err.c_str());
    return 1;
  }

  const OwnerRoot R = ctx.km->active_receive_address();
  const OwnerRoot R2 = ctx.km->generate(1);
  tracker.watch_owner(R);
  tracker.watch_owner(R2);
  WBlock b;
  b.height = 5;
  WTx t;
  t.coinbase = false;
  t.outputs = {{50'000'000, R, mksalt(0x01), 0}, {10'000'000, R2, mksalt(0x02), 1}};
  b.txs = {t};
  tracker.process_block(b);

  const int port = 20000 + static_cast<int>(::getpid() % 20000);
  specie::walletd::WalletServerOptions opts;
  opts.datadir = dir.string();
  opts.chaintype = "regtest";
  opts.port = port;
  Check(specie::walletd::StartWalletRpcServer(ctx, opts), "walletd RPC listening");
  std::string cookie;
  for (int i = 0; i < 40 && cookie.empty(); ++i) {
    const std::string c = ReadFile(dir / ".cookie");
    if (!c.empty())
      cookie = c;
    else
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
  }
  const std::string auth = Base64(cookie);
  auto call = [&](const std::string& m, const std::string& p) {
    return HttpPost(port, auth, R"({"jsonrpc":"2.0","id":1,"method":")" + m + R"(","params":)" + p + "}");
  };

  OwnerRoot dest{};
  dest[0] = 0x99;
  const std::string to = encode_address(Network::Regtest, dest);
  const std::string r1 = call("send", R"([")" + to + R"(",1000000])").body;
  Check(Has(r1, "\"txid\""), "send succeeds");
  const std::vector<uint8_t> original = chain.last;
  Check(!original.empty(), "captured the original broadcast wire");

  std::error_code ec;
  size_t removed = 0;
  for (const auto& e : fs::directory_iterator(dir / "pending", ec))
    if (e.path().extension() == ".wire") {
      fs::remove(e.path(), ec);
      ++removed;
    }
  Check(removed == 1, "dropped the local .wire (only the binding remains)");
  chain.last.clear();

  ctx.net = Network::Testnet;
  Check(Has(call("rebroadcast", "[]").body, "NODE_CHAIN_MISMATCH") && chain.last.empty(),
        "a node on another chain cannot receive a replay");
  chain.chain_name = "test";
  Check(Has(call("rebroadcast", "[]").body, "domain-not-applicable") && chain.last.empty(),
        "the stored binding remains available across a change of signing domain");
  ctx.net = Network::Regtest;
  chain.chain_name = "regtest";
  call("rebroadcast", "[]");
  const auto reemitted = chain.last;
  Check(reemitted == original, "re-emitted wire == original wire (byte-identical: dig matches, σ verifies)");

  {
    Hash funding{};
    specie_commit(50'000'000, R.data(), mksalt(0x01).data(), funding.data());
    WBlock sb;
    sb.height = 18;
    WTx st;
    st.txid = ctx.signer->bindings().begin()->second.dig;
    st.inputs.push_back(WInput{funding});
    sb.txs = {st};
    tracker.process_block(sb);
    chain.last.clear();
    Check(Has(call("rebroadcast", "[]").body, "\"status\":\"confirming\"") && chain.last.empty(),
          "a shallow inclusion already suppresses replay");
    tracker.disconnect_block(sb.height);
    call("rebroadcast", "[]");
    Check(chain.last == original, "disconnecting the inclusion makes replay available again");
    sb.height = 10;
    tracker.process_block(sb);
    chain.last.clear();
    const std::string rb2 = call("rebroadcast", "[]").body;
    Check(Has(rb2, "\"status\":\"confirmed\""), "deep-spent input -> rebroadcast reports confirmed (settled)");
    Check(chain.last.empty(), "a settled (deep-spent) spend is NOT re-broadcast — pruned, reorg-safe");
  }

  {
    std::string chain_id, dest;
    for (int i = 0; i < 12; ++i) {
      chain_id += "01000000";
      dest += "02000000";
    }

    auto field = [](const std::string& b, const std::string& k) -> std::string {
      const std::string pat = "\"" + k + "\":\"";
      auto p = b.find(pat);
      if (p == std::string::npos)
        return "";
      p += pat.size();
      return b.substr(p, b.find('"', p) - p);
    };
    chain.last.clear();
    const std::string prev =
        call("bridgelock", R"([1000000,")" + chain_id + R"(",1,")" + dest + R"(",null,null,null,true])").body;
    Check(Has(prev, "\"preview\":true") && !field(prev, "mint_commitment").empty(),
          "preview returns the mint_commitment");
    Check(chain.last.empty(), "a preview signs/broadcasts NOTHING (dry-run)");
    const std::string mc = field(prev, "mint_commitment");

    chain.last.clear();
    const std::string badpin = call("bridgelock",
                                    R"([1000000,")" + chain_id + R"(",1,")" + dest + R"(",null,null,null,false,")" +
                                        std::string(96, '0') + R"("])")
                                   .body;
    Check(Has(badpin, "BRIDGE_PREVIEW_MISMATCH"), "a WRONG mint_commitment pin is REFUSED");
    Check(chain.last.empty(), "nothing broadcast on a pin mismatch");

    const std::string lock_params =
        R"([1000000,")" + chain_id + R"(",1,")" + dest + R"(",null,null,null,false,")" + mc + R"("])";
    const std::string lr = call("bridgelock", lock_params).body;
    Check(Has(lr, "\"txid\""), "v2 bridge lock signs + broadcasts");
    Check(field(lr, "mint_commitment") == mc, "the confirmed lock binds exactly the previewed commitment");
    const std::vector<uint8_t> v2_original = chain.last;
    Check(!v2_original.empty(), "captured the v2 lock wire");

    std::error_code ec2;
    size_t rem2 = 0;
    for (const auto& e : fs::directory_iterator(dir / "pending", ec2))
      if (e.path().extension() == ".wire") {
        fs::remove(e.path(), ec2);
        ++rem2;
      }
    Check(rem2 == 1, "dropped the v2 .wire (only the v2 binding remains; v1 already settled)");
    chain.last.clear();

    const auto statuses = specie::walletd::outbound_payment_statuses(ctx, chain.get_block_count() - 1, std::nullopt);
    const auto row = statuses.find(field(lr, "txid"));
    Check(row != statuses.end() && row->second.resendable, "a v2 lock can be resent from its binding alone");
    call("rebroadcast", "[]");
    const std::vector<uint8_t> v2_reemitted = chain.last;
    Check(!v2_reemitted.empty(), "rebroadcast reconstructed the v2 lock wire (no .wire existed)");
    Check(v2_reemitted == v2_original,
          "v2 re-emitted wire == original (byte-identical: v2 dig matches, lock blob rebuilt from the binding)");
  }

  {
    std::string chain_id, dest;
    for (int i = 0; i < 12; ++i) {
      chain_id += "01000000";
      dest += "02000000";
    }
    chain.last.clear();
    const std::string over = R"([1000000,")" + chain_id + R"(",4294967296,")" + dest + R"(",null])";
    const std::string ro = call("bridgelock", over).body;
    Check(Has(ro, "mint_selector out of range"),
          "mint_selector == 2^32 is REJECTED (not truncated into the mint_commitment)");
    Check(chain.last.empty(), "nothing was signed or broadcast for the over-range mint_selector");

    const std::string neg = R"([1000000,")" + chain_id + R"(",-1,")" + dest + R"(",null])";
    const std::string rn = call("bridgelock", neg).body;
    Check(Has(rn, "mint_selector out of range"), "a negative mint_selector is REJECTED (not wrapped to a huge id)");
    Check(chain.last.empty(), "nothing was signed or broadcast for the negative mint_selector");

    chain.last.clear();
    const std::string fieldover = R"([1000000,")" + chain_id + R"(",2130706433,")" + dest + R"(",null])";
    const std::string rf = call("bridgelock", fieldover).body;
    Check(Has(rf, "field prime"), "mint_selector == P is REJECTED (field-element bound, not just uint32)");
    Check(chain.last.empty(), "nothing signed or broadcast for the field-over-range mint_selector");
  }

  specie::walletd::StopWalletRpcServer();
  specie::walletd::wallet_lock(ctx);
  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
