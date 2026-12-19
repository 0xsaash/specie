// Test: paying an invoice uses the invoice's salt so the commitment matches the receiver's.
// decodeinvoice returns the invoice salt; buildtx and send take a `salt` parameter, validate it
// (48 bytes and the commit succeeds), use it as the payment output's salt, and return the commitment
// it opens. Without it the payer would derive its own salt and produce a different commitment from
// the one the receiver precomputed, so owner-scan finds the funds but reconciliation never does.
// Also covers the review pin (expected_txid) and restart and rescan behavior over one datadir.
#include "wallet_state_files.hpp"
#include "regtest_chain_client.hpp"
#include "wallet_rpc.hpp"
#include "node_tx.hpp"
#include "specie/wallet/abi.h"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/coin_tracker.h"
#include "specie/wallet/salt_source.h"
#include <rpc/protocol.h>
#include <tx/transaction.hpp>
#include <rpc/request.h>
#include <rpc/server.h>
#include <univalue.h>
#include <unistd.h>
#include <any>
#include <array>
#include <cstdio>
#include <filesystem>
#include <string>
#include <vector>
namespace sfs = std::filesystem;
using namespace specie::wallet;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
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
static std::vector<unsigned char> ParseHexStr(const std::string& h) {
  std::vector<unsigned char> v;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back(uint8_t(std::stoul(h.substr(i, 2), nullptr, 16)));
  return v;
}
static std::string hx(const std::array<uint8_t, 48>& a) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (auto b : a) {
    s += d[b >> 4];
    s += d[b & 15];
  }
  return s;
}

struct FakeChain : public ChainClient {
  uint64_t count = 200;
  std::optional<Hash> live_invoice;
  int broadcasts = 0;
  std::vector<uint8_t> last_wire;
  bool fail_next_broadcast = false;
  NodeStatus node_status() override { return {true, false, int64_t(count - 1), int64_t(count - 1), 1, "regtest"}; }
  uint64_t get_base_fee() override { return 0; }
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }
  uint64_t get_block_count() override { return count; }
  Hash get_best_block_hash() override {
    Hash h{};
    h[0] = 0x13;
    return h;
  }
  WBlock get_block(uint64_t h) override {
    WBlock b;
    b.height = h;
    return b;
  }
  CoinStatus get_coin(const Hash& c) override { return {live_invoice == c, 0}; }
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    last_wire = wire;
    if (fail_next_broadcast) {
      fail_next_broadcast = false;
      throw std::runtime_error("node: connection reset");
    }
    Hash h{};
    h[0] = uint8_t(++broadcasts);
    return h;
  }
  std::vector<WTx> get_mempool() override { return {}; }
};
struct Rpc {
  CRPCTable table;
  Rpc() {
    specie::walletd::RegisterWalletRpc(table);
    SetRPCWarmupFinished();
  }
  UniValue call(WalletContext& ctx, const char* method, UniValue params, std::string& err) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = std::move(params);
    req.context = std::any(static_cast<WalletContext*>(&ctx));
    err.clear();
    try {
      return table.execute(req);
    } catch (const UniValue& e) {
      err = e["message"].isStr() ? e["message"].get_str() : e.write();
    } catch (const std::exception& e) {
      err = std::string("std::exception: ") + e.what();
    }
    return UniValue();
  }
};

int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  const sfs::path dir = sfs::temp_directory_path() / ("specie_wd_invsalt_" + std::to_string(::getpid()));
  sfs::remove_all(dir);
  sfs::create_directories(dir / "keys");
  std::array<uint8_t, 64> seed{};
  seed.fill(0x57);
  const std::string PASS = "correct horse";
  {
    std::vector<uint8_t> payload{'S'};
    payload.insert(payload.end(), seed.begin(), seed.end());
    at_rest_write((dir / "seed.enc").string(), PASS, payload);
  }
  FakeChain chain;
  CoinTracker tracker;
  CounterSalt salts;
  auto configure = [&](WalletContext& c, CoinTracker& t) {
    c.net = Network::Regtest;
    c.seed_path = (dir / "seed.enc").string();
    c.keys_dir = (dir / "keys").string();
    c.binding_path = (dir / "bindings.dat").string();
    c.used_path = (dir / "used.dat").string();
    c.invoices_path = (dir / "invoices.dat").string();
    c.pending_dir = (dir / "pending").string();
    c.highwater_path = (dir / "keys" / "highwater").string();
    c.vault_path = (dir / "vault.bin").string();
    c.vault_location_path = (dir / "vault.location").string();
    c.vault_synced_path = (dir / "vault.synced").string();
    c.origin_fresh_path = (dir / "keys" / "origin.fresh").string();
    c.account = 0;
    c.chain = &chain;
    c.tracker = &t;
    c.salts = &salts;
    c.digest = specie::walletd::node_digest;
    c.serialize_signed = specie::walletd::node_serialize;
  };
  WalletContext ctx;
  configure(ctx, tracker);

  std::string err;
  {
    std::string ce;
    Check(specie::walletd::declare_wallet_creation(ctx, seed, ce),
          "declare the wallet's creation before the first unlock");
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err) && ctx.km && ctx.signer, "unlock (keygen)");
  if (!ctx.km) {
    std::printf("FATAL: %s\n", err.c_str());
    return 1;
  }
  const OwnerRoot R0 = ctx.km->active_receive_address();
  const OwnerRoot R1 = ctx.km->generate(1);
  tracker.watch_owner(R0);
  tracker.watch_owner(R1);
  Hash cB, cC, cD;
  {
    WBlock b;
    b.height = 5;
    WTx t;
    t.outputs = {{50'000'000, R1, mksalt(2), 0}, {50'000'000, R1, mksalt(3), 1}, {50'000'000, R1, mksalt(4), 2}};
    b.txs = {t};
    tracker.process_block(b);
    for (const auto& c : tracker.coins()) {
      if (c.salt == mksalt(2))
        cB = c.commitment;
      if (c.salt == mksalt(3))
        cC = c.commitment;
      if (c.salt == mksalt(4))
        cD = c.commitment;
    }
  }
  Rpc rpc;
  std::string e;
  const int64_t AMT = 1'000'000;

  std::printf("\nthe invoice's salt is carried into the payment output and commits to the invoice's commitment\n");
  UniValue inv;
  {
    UniValue p(UniValue::VARR);
    p.push_back(AMT);
    inv = rpc.call(ctx, "createinvoice", std::move(p), e);
  }
  Check(e.empty() && inv["salt"].isStr() && inv["commitment"].isStr(),
        "createinvoice returns (address, salt, commitment)");
  const std::string addr = inv["address"].get_str(), salt = inv["salt"].get_str(),
                    commitment = inv["commitment"].get_str();
  {
    UniValue p(UniValue::VARR);
    p.push_back(inv["uri"].get_str());
    const UniValue d = rpc.call(ctx, "decodeinvoice", std::move(p), e);
    Check(e.empty() && d["salt"].get_str() == salt && d["address"].get_str() == addr,
          "decodeinvoice(uri) hands back the SAME salt + address the UI will carry");
  }
  auto build_with = [&](WalletContext& c,
                        const Hash& coin,
                        const std::string& the_salt,
                        const char* method,
                        bool with_salt,
                        const std::string& pin = "") {
    UniValue p(UniValue::VARR);
    p.push_back(addr);
    p.push_back(AMT);
    UniValue arr(UniValue::VARR);
    arr.push_back(hx(coin));
    p.push_back(arr);
    p.push_back(UniValue());
    if (std::string(method) == "send") {
      p.push_back(UniValue());
      p.push_back(pin.empty() ? UniValue() : UniValue(pin));
    }
    p.push_back(with_salt ? UniValue(the_salt) : UniValue());
    return rpc.call(c, method, std::move(p), e);
  };
  auto build = [&](const char* method, bool with_salt, const std::string& pin = "") {
    UniValue p(UniValue::VARR);
    p.push_back(addr);
    p.push_back(AMT);
    UniValue arr(UniValue::VARR);
    arr.push_back(hx(cB));
    p.push_back(arr);
    p.push_back(UniValue());
    if (std::string(method) == "send") {
      p.push_back(UniValue());
      p.push_back(pin.empty() ? UniValue() : UniValue(pin));
    }
    p.push_back(with_salt ? UniValue(salt) : UniValue());
    return rpc.call(ctx, method, std::move(p), e);
  };
  {
    const std::string noncanonical = "0100007f" + std::string(88, '0');
    UniValue p(UniValue::VARR);
    p.push_back("specie:" + addr + "?amount=1&salt=" + noncanonical);
    rpc.call(ctx, "decodeinvoice", std::move(p), e);
    Check(e.find("INVOICE_SALT_INVALID") != std::string::npos, "invoice decoding requires a canonical salt");
    build_with(ctx, cB, noncanonical, "send", true);
    Check(e.find("INVOICE_SALT_INVALID") != std::string::npos && ctx.signer->bindings().empty(),
          "a noncanonical invoice salt is refused before binding");
  }
  const UniValue pv = build("buildtx", true);
  Check(e.empty() && pv["invoice_commitment"].isStr() && pv["invoice_commitment"].get_str() == commitment,
        "buildtx with the invoice salt reports invoice_commitment == the invoice's precomputed commitment");
  Check(e.empty() && pv["rawHex"].get_str().find(salt) != std::string::npos,
        "... and the payment output carries that salt (rawHex)");
  const std::string pin_salted = e.empty() ? pv["txidPreview"].get_str() : "";
  const UniValue pv0 = build("buildtx", false);
  Check(e.empty() && !pv0.exists("invoice_commitment") && pv0["rawHex"].get_str().find(salt) == std::string::npos,
        "without a salt the derived recipient salt is used (no invoice_commitment, invoice salt absent)");
  Check(e.empty() && pv0["txidPreview"].get_str() != pin_salted,
        "the review pin DIFFERS with vs without the salt — the pin covers the opening");

  std::printf(
      "\n(before the disconnect checkpoint, while the coin is still spendable) a malformed salt is refused before anything is built\n");
  auto try_salt = [&](const std::string& s) {
    UniValue p(UniValue::VARR);
    p.push_back(addr);
    p.push_back(AMT);
    p.push_back(UniValue());
    p.push_back(UniValue());
    p.push_back(s);
    rpc.call(ctx, "buildtx", std::move(p), e);
    return e;
  };
  Check(try_salt("abcd").find("INVOICE_SALT_INVALID") != std::string::npos, "a short salt -> INVOICE_SALT_INVALID");
  Check(try_salt(std::string(96, 'z')).find("INVOICE_SALT_INVALID") != std::string::npos,
        "non-hex -> INVOICE_SALT_INVALID");
  Check(try_salt(std::string(96, 'f')).find("INVOICE_SALT_INVALID") != std::string::npos, "noncanonical salt refused");
  Check(try_salt(std::string(96, '3')).empty(),
        "any canonical 48-byte salt is accepted — the daemon cannot detect a salt minted for another invoice");

  std::printf(
      "\nthe pin refuses a send that dropped the salt; the salted send is accepted and its output opens the invoice\n");
  const UniValue bad = build("send", false, pin_salted);
  Check(!e.empty() && e.find("TX_PREVIEW_MISMATCH") != std::string::npos && chain.broadcasts == 0,
        "send WITHOUT the salt against the salted preview's pin is REFUSED (TX_PREVIEW_MISMATCH), nothing broadcast");
  Hash external{};
  const auto opening = ParseHexStr(commitment);
  std::copy(opening.begin(), opening.end(), external.begin());
  chain.live_invoice = external;
  (void)build("send", true, pin_salted);
  Check(e.find("INVOICE_ALREADY_PAID") != std::string::npos && chain.broadcasts == 0 && ctx.paid_invoices.empty(),
        "a live invoice paid by another wallet is refused before signing or recording payment");
  chain.live_invoice.reset();
  {
    Salt fixed{};
    const auto bytes = ParseHexStr(salt);
    std::copy(bytes.begin(), bytes.end(), fixed.begin());
    WBlock owned;
    owned.height = 6;
    WTx credit;
    credit.outputs = {{uint64_t(AMT), R0, fixed, 18}};
    owned.txs = {credit};
    tracker.process_block(owned);
    (void)build("send", true, pin_salted);
    Check(e.find("INVOICE_ALREADY_PAID") != std::string::npos && chain.broadcasts == 0 && ctx.paid_invoices.empty(),
          "a built output colliding with an owned live slot is refused before signing");
    tracker.disconnect_block(6);
  }
  const UniValue ok = build("send", true, pin_salted);
  if (!e.empty())
    std::printf("send: %s\n", e.c_str());
  Check(e.empty() && ok["txid"].isStr() && chain.broadcasts == 1,
        "send WITH the salt against the same pin is accepted and broadcast");
  Check(e.empty() && ok["invoice_commitment"].isStr() && ok["invoice_commitment"].get_str() == commitment,
        "... and reports the invoice commitment it paid");
  if (ctx.last_built_tx) {
    const auto& o = ctx.last_built_tx->outputs[0];
    Hash c{};
    const bool ok_c = specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data()) == SPECIE_SIG_VALID;
    Check(
        ok_c && hx(c) == commitment && hx(o.salt) == salt && o.owner == R0,
        "the SIGNED tx's output 0 = (invoice amount, invoice owner, invoice salt) and commits to the invoice's commitment");
  } else
    Check(false, "last_built_tx recorded");

  std::printf(
      "\n[] paying the SAME invoice again with a DIFFERENT input set is refused — at preview, at send, and after a restart\n");
  (void)build_with(ctx, cC, salt, "buildtx", true);
  Check(!e.empty() && e.find("INVOICE_ALREADY_PAID") != std::string::npos,
        "buildtx for the same invoice (coin C) -> INVOICE_ALREADY_PAID");
  (void)build_with(ctx, cC, salt, "send", true);
  Check(!e.empty() && e.find("INVOICE_ALREADY_PAID") != std::string::npos && chain.broadcasts == 1,
        "send for the same invoice (coin C) -> INVOICE_ALREADY_PAID, nothing broadcast");
  Check(sfs::exists(ctx.invoices_path), "invoices.dat is on disk (durable)");
  specie::walletd::wallet_lock(ctx);
  {
    CoinTracker tracker2;
    WalletContext c2;
    configure(c2, tracker2);
    Check(specie::walletd::wallet_unlock(c2, PASS, err) && c2.paid_invoices.count(specie::wallet::Hash{}) == 0 &&
              c2.paid_invoices.size() >= 1,
          "after a restart the paid-invoice set is loaded from invoices.dat");
    tracker2.watch_owner(R0);
    tracker2.watch_owner(R1);
    {
      WBlock b;
      b.height = 5;
      WTx t;
      t.outputs = {{50'000'000, R1, mksalt(3), 1}};
      b.txs = {t};
      tracker2.process_block(b);
    }
    (void)build_with(c2, cC, salt, "send", true);
    Check(!e.empty() && e.find("INVOICE_ALREADY_PAID") != std::string::npos && chain.broadcasts == 1,
          "... and the re-pay is STILL refused after the restart");
    specie::walletd::wallet_lock(c2);
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err), "re-unlock the original context");
  UniValue inv2;
  {
    UniValue p(UniValue::VARR);
    p.push_back(AMT);
    inv2 = rpc.call(ctx, "createinvoice", std::move(p), e);
  }
  const std::string salt2 = inv2["salt"].get_str();
  (void)build_with(ctx, cC, salt2, "send", true);
  Check(e.empty() && chain.broadcasts == 2, "a FRESH invoice (new salt) is payable with coin C");

  std::printf(
      "\n[] the record precedes the broadcast — a broadcast that throws leaves the invoice consumed (fail closed)\n");
  UniValue inv3;
  {
    UniValue p(UniValue::VARR);
    p.push_back(AMT);
    inv3 = rpc.call(ctx, "createinvoice", std::move(p), e);
  }
  const std::string salt3 = inv3["salt"].get_str();
  chain.fail_next_broadcast = true;
  (void)build_with(ctx, cD, salt3, "send", true);
  Check(!e.empty() && chain.broadcasts == 2, "precondition: the broadcast threw (nothing reached the node)");
  Check(ctx.paid_invoices.size() == 3,
        "the invoice was recorded as paid BEFORE the broadcast attempt (the signature may have propagated)");
  specie::walletd::wallet_lock(ctx);
  {
    CoinTracker t3;
    WalletContext c3;
    configure(c3, t3);
    Check(specie::walletd::wallet_unlock(c3, PASS, err) && c3.paid_invoices.size() == 3,
          "... durably (a restart still sees it) — the remedy is a fresh invoice, never a re-pay");
    specie::walletd::wallet_lock(c3);
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err), "re-unlock");

  std::printf(
      "\n[] receiver policy: a second on-chain payment to a paid commitment is credited by instance and reported\n");
  {
    const std::vector<unsigned char> sb = ParseHexStr(salt);
    Salt s1{};
    std::copy(sb.begin(), sb.end(), s1.begin());
    WBlock b;
    b.height = 9;
    WTx t1;
    t1.txid[0] = 0xA1;
    t1.outputs = {{uint64_t(AMT), R0, s1}};
    WTx t2;
    t2.txid[0] = 0xB2;
    t2.outputs = {{uint64_t(AMT), R0, s1}};
    b.txs = {t1, t2};
    const size_t before = tracker.coins().size();
    tracker.process_block(b);
    Hash ic{};
    {
      const std::vector<unsigned char> cb = ParseHexStr(commitment);
      std::copy(cb.begin(), cb.end(), ic.begin());
    }
    Check(tracker.coins().size() == before + 2, "two payments to one commitment create two tracked coins");
    Check(tracker.duplicate_sightings(ic) == 1, "... and it is DETECTED (one extra txid recorded for the commitment)");
    tracker.process_block(b);
    Check(tracker.duplicate_sightings(ic) == 1, "re-processing the block (rescan) does not double count");
    const UniValue h = rpc.call(ctx, "gethistory", UniValue(UniValue::VARR), e);
    bool reported = false;
    if (e.empty() && h.isArray())
      for (size_t i = 0; i < h.size(); ++i)
        if (h[i].exists("duplicate_payments") && h[i]["duplicate_payments"].getInt<int64_t>() == 1)
          reported = true;
    Check(reported, "gethistory reports duplicate_payments=1 on the received coin");
    const UniValue gi = rpc.call(ctx, "getinfo", UniValue(UniValue::VARR), e);
    Check(e.empty() && gi["duplicate_commitments"].getInt<int64_t>() == 1, "getinfo reports duplicate_commitments=1");
  }

  std::printf(
      "\n[] a paid-invoice record LOST after signing (crash window) is recovered from the bindings; a rebroadcast reconstruction records it too\n");
  Hash inv_c{};
  {
    const std::vector<unsigned char> cb = ParseHexStr(commitment);
    std::copy(cb.begin(), cb.end(), inv_c.begin());
  }
  const std::string paid_txid = ok["txid"].isStr() ? ok["txid"].get_str() : "";
  sfs::remove(ctx.invoices_path);
  specie::walletd::wallet_lock(ctx);
  {
    CoinTracker t4;
    WalletContext c4;
    configure(c4, t4);
    Check(specie::walletd::wallet_unlock(c4, PASS, err) && c4.paid_invoices.count(inv_c) == 1,
          "with invoices.dat GONE, the restart recovers the paid commitment from the binding's replay outputs");
    t4.watch_owner(R0);
    t4.watch_owner(R1);
    {
      WBlock b;
      b.height = 5;
      WTx t;
      t.outputs = {{50'000'000, R1, mksalt(2), 0}, {50'000'000, R1, mksalt(3), 1}, {50'000'000, R1, mksalt(4), 2}};
      b.txs = {t};
      t4.process_block(b);
    }
    (void)build_with(c4, cB, salt, "buildtx", true);
    Check(!e.empty() && e.find("INVOICE_ALREADY_PAID") != std::string::npos, "... so the re-pay is refused");
    c4.paid_invoices.erase(inv_c);
    specie::walletd::persist_invoices(c4);
    sfs::remove_all(dir / "pending");
    sfs::create_directories(dir / "pending");
    {
      UniValue p(UniValue::VARR);
      p.push_back(paid_txid);
      const UniValue rb = rpc.call(c4, "rebroadcast", std::move(p), e);
      Check(e.empty(), "precondition: rebroadcast reconstructed the payment from its binding (no wire on disk)");
      if (!e.empty())
        std::printf("    rebroadcast: %s\n", e.substr(0, 160).c_str());
    }
    Check(c4.paid_invoices.count(inv_c) == 1,
          "the reconstruction recorded the payment's commitment BEFORE re-sending it");
    specie::walletd::wallet_lock(c4);
  }
  Check(specie::walletd::wallet_unlock(ctx, PASS, err), "re-unlock");

  std::printf("\n[] a duplicate sighting orphaned by a reorg is undone\n");
  {
    Hash ic{};
    {
      const std::vector<unsigned char> cb = ParseHexStr(commitment);
      std::copy(cb.begin(), cb.end(), ic.begin());
    }
    Check(tracker.duplicate_sightings(ic) == 1, "precondition: the duplicate (block 9) is still reported");
    tracker.disconnect_block(9);
    Check(tracker.duplicate_sightings(ic) == 0 && tracker.duplicate_commitments() == 0,
          "disconnecting block 9 removes the duplicate sighting (getinfo count back to 0)");
    const UniValue gi = rpc.call(ctx, "getinfo", UniValue(UniValue::VARR), e);
    Check(e.empty() && gi["duplicate_commitments"].getInt<int64_t>() == 0, "... getinfo agrees");
  }

  std::printf("\n[] a duplicate sighting OLDER than the reorg window does not survive the deep-reorg full rescan\n");
  {
    struct ReorgChain : public specie::wallet::test::RegtestChainClient {
      uint64_t count = 2101;
      uint8_t fork = 0;
      OwnerRoot owner{};
      Salt salt{};
      uint64_t amt = 0;
      Hash hash_at(uint64_t h) const {
        Hash x{};
        x[0] = uint8_t(h);
        x[1] = uint8_t(h >> 8);
        x[2] = uint8_t(h >> 16);
        x[3] = fork;
        x[47] = 0xD2;
        return x;
      }
      uint64_t get_base_fee() override { return 0; }
      bool node_network_synced() override { return true; }
      uint64_t node_prune_height() override { return 0; }
      uint64_t get_block_count() override { return count; }
      Hash get_best_block_hash() override { return hash_at(count - 1); }
      WBlock get_block(uint64_t h) override {
        WBlock b;
        b.height = h;
        b.hash = hash_at(h);
        b.prev_hash = h ? hash_at(h - 1) : Hash{};
        if (h == 9 && fork == 0) {
          WTx t1;
          t1.txid[0] = 0xA1;
          t1.outputs = {{amt, owner, salt}};
          WTx t2;
          t2.txid[0] = 0xB2;
          t2.outputs = {{amt, owner, salt}};
          b.txs = {t1, t2};
        }
        return b;
      }
      CoinStatus get_coin(const Hash&) override { return CoinStatus{}; }
      Hash broadcast(const std::vector<uint8_t>&) override { return Hash{}; }
      std::vector<WTx> get_mempool() override { return {}; }
    } rc;
    {
      const std::vector<unsigned char> sb = ParseHexStr(salt);
      std::copy(sb.begin(), sb.end(), rc.salt.begin());
    }
    rc.owner = R0;
    rc.amt = uint64_t(AMT);
    Hash ic{};
    {
      const std::vector<unsigned char> cb = ParseHexStr(commitment);
      std::copy(cb.begin(), cb.end(), ic.begin());
    }
    CoinTracker t5;
    t5.watch_owner(R0);
    const uint64_t tip0 = t5.sync(rc);
    Check(
        tip0 == 2100 && t5.duplicate_sightings(ic) == 1,
        "precondition: synced to 2100 on fork 0; the height-9 duplicate is reported and lies OUTSIDE the 2016-block reorg window");
    rc.fork = 1;
    rc.count = 2102;
    const uint64_t tip1 = t5.sync(rc);
    Check(tip1 == 2101, "precondition: the deep reorg forced a full rescan to the new tip");
    Check(
        t5.duplicate_sightings(ic) == 0 && t5.duplicate_commitments() == 0,
        "the pre-window duplicate is GONE after the full rescan (fork 1 never carried it) — the fallback clears sightings it could not disconnect");
  }

  {
    WTx funding;
    const auto opening = mksalt(44);
    funding.outputs = {{5000000, R1, opening, 3}, {5000000, R1, opening, 7}};
    WBlock b;
    b.height = 10;
    b.txs = {funding};
    tracker.process_block(b);
    Hash twin{};
    specie_commit(5000000, R1.data(), opening.data(), twin.data());
    int before = chain.broadcasts;
    (void)build_with(ctx, twin, "", "send", false);
    if (!e.empty())
      std::printf("twin send: %s\n", e.c_str());
    Check(e.empty() && chain.broadcasts == before + 1 && ctx.last_built_tx && ctx.last_built_tx->inputs.size() == 2 &&
              ctx.last_built_tx->inputs[0].coin.slot != ctx.last_built_tx->inputs[1].coin.slot,
          "selecting one commitment spends both distinct slots in one signed transaction");
  }

  {
    WTx funding;
    const auto opening = mksalt(46);
    const uint64_t value = uint64_t(A_MAX) - 1;
    funding.outputs = {{value, R1, opening, 11}, {value, R1, opening, 17}};
    WBlock b;
    b.height = 11;
    b.txs = {funding};
    tracker.process_block(b);
    Hash twin{};
    specie_commit(value, R1.data(), opening.data(), twin.data());
    const auto before = chain.broadcasts;
    Check(specie::walletd::wallet_sync_tick(ctx, 0) && chain.broadcasts == before + 1 && ctx.used_coins.count(twin) &&
              ctx.pending_spends.count(twin),
          "background sync sweeps the confirmed twin group into a fresh wallet output");
    specie::tx::SpecieTransaction sweep;
    Check(specie::tx::Deserialize(chain.last_wire, sweep) && sweep.inputs.size() == 2 &&
              sweep.inputs[0].index != sweep.inputs[1].index && sweep.outputs.size() == 2 &&
              sweep.outputs[0].salt != sweep.outputs[1].salt && sweep.outputs[0].amount <= uint64_t(A_MAX) &&
              sweep.outputs[1].amount <= uint64_t(A_MAX),
          "the wire names both live slots and gives the two bounded self outputs distinct openings");
    Check(specie::walletd::wallet_sync_tick(ctx, 0) && chain.broadcasts == before + 1,
          "another sync leaves the in-flight sweep alone");
  }

  std::printf(
      "\n[] importing a DIFFERENT seed after invoice payments removes invoices.dat and the wallet still unlocks\n");
  Check(sfs::exists(ctx.invoices_path) && !ctx.paid_invoices.empty(),
        "precondition: invoices.dat present with entries under the OLD seed");
  {
    const std::string other = bip39_generate(128);
    std::string ie;
    const bool okr = specie::walletd::restore_from_mnemonic(ctx, other, PASS, ie, true, true);
    if (!okr)
      std::printf("    import error: %s\n", ie.substr(0, 200).c_str());
    Check(okr && ie.empty(), "a different-seed import succeeds");
    Check(!sfs::exists(ctx.invoices_path) && ctx.paid_invoices.empty(),
          "invoices.dat is gone and the in-memory set is empty (a foreign-MAC file would have bricked every unlock)");
    specie::walletd::wallet_lock(ctx);
    std::string ue;
    Check(specie::walletd::wallet_unlock(ctx, PASS, ue) && ctx.km,
          "... and the new seed unlocks (was: load_invoices MAC failure -> unlock refused)");
    if (!ctx.km)
      std::printf("    unlock error: %s\n", ue.substr(0, 200).c_str());
  }

  sfs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
