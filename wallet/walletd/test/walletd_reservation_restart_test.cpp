// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Restart after a durable binding but before the separate used-coin record is written.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include "wallet_spend.hpp"
#include <future>
#include <util/strencodings.h>
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/wallet_mac.h"

using namespace specie::walletd;

struct FundingChain : FakeChain {
  WBlock funding;
  WBlock get_block(uint64_t height) override {
    return height == funding.height ? funding : FakeChain::get_block(height);
  }
};

static void fund(Device& device, FundingChain& chain) {
  chain.funding.height = 5;
  WTx credit;
  credit.outputs = {{50'000'000, device.ctx.km->active_receive_address(), mksalt(17), 0}};
  chain.funding.txs = {credit};
  device.tracker.process_block(chain.funding);
}

static void check_restart(const sfs::path& dir, FundingChain& chain, Rpc& rpc) {
  Device original;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  original.setup("original", dir, seed, chain, rpc, "primary");
  Check(original.unlock(), "open the original wallet");
  if (!original.ctx.signer)
    return;

  fund(original, chain);

  const auto salt = mksalt(28);
  OwnerRoot recipient{};
  recipient[0] = 0x99;
  Hash invoice{};
  Check(specie_commit(1'000'000, recipient.data(), salt.data(), invoice.data()) == SPECIE_SIG_VALID,
        "derive the fixed invoice commitment");
  UniValue payment(UniValue::VARR);
  payment.push_back(encode_address(Network::Regtest, recipient));
  payment.push_back(int64_t(1'000'000));
  for (int i = 0; i < 4; ++i)
    payment.push_back(NullUniValue);
  payment.push_back(hex(std::vector<uint8_t>(salt.begin(), salt.end())));
  original.ctx.signer->set_freshness([] { return false; });
  std::string err;
  (void)rpc.call(original.ctx, "send", payment, err);
  Check(err.find("freshness gate") != std::string::npos && original.ctx.signer->size() == 0 &&
            !original.ctx.paid_invoices.count(invoice) && original.ctx.used_coins.empty() && chain.broadcasts == 0,
        "refusal before reservation leaves the invoice payable and the input available");
  original.restart();
  if (!original.ctx.signer)
    return;

  // The key file is an ordinary file. Opening a child beneath it must fail even as root.
  original.ctx.used_path = (dir / "seed.enc" / "used.dat").string();
  Tx reserved;
  original.ctx.digest = [&](const Tx& tx) {
    reserved = tx;
    return node_digest(tx);
  };
  (void)rpc.call(original.ctx, "send", payment, err);
  Check(err.find("atomic_file: open temp") != std::string::npos, "the interrupted payment reports a storage failure");
  Check(chain.broadcasts == 0 && original.ctx.signer->size() == 1 && !sfs::exists(dir / "used.dat"),
        "the reservation reached disk before the freeze cache or a broadcast");
  if (reserved.inputs.size() != 1 || original.ctx.signer->size() != 1)
    return;
  const auto digest = node_digest(reserved);
  original.lock();

  Device replacement;
  replacement.reopen("restarted", dir, chain, rpc, "primary");
  Check(replacement.unlock(), "reopen the same installation");
  if (!replacement.ctx.signer)
    return;
  auto& w = replacement.ctx;
  sync_logged(w);
  const auto& coin = reserved.inputs.front().coin;
  Check(!w.used_coins.count(coin.commitment) && coin_bound_in_replay(w, coin.commitment),
        "only the binding journal records the input reservation");
  Check(w.km->locate_owner(reserved.outputs.back().owner).has_value(),
        "change is already recorded after a crash between reservation and signing");
  Check(w.paid_invoices.count(invoice), "the committed invoice remains reserved after restart");
  const auto before = w.signer->next_leaf_for(0, 0);
  Tx different = reserved;
  different.outputs.front().salt = mksalt(39);
  bool refused = false;
  try {
    (void)PreparedSpend::sign(w, different, SpendKind::Payment, chain.count - 1, false);
  } catch (const UniValue& e) {
    refused = e["message"].get_str().starts_with("COIN_FROZEN");
  }
  Check(refused && w.signer->size() == 1 && w.signer->next_leaf_for(0, 0) == before,
        "the signing service preserves the original reservation across restart");
  UniValue replay(UniValue::VARR);
  replay.push_back(hex(std::vector<uint8_t>(digest.begin(), digest.end())));
  const auto result = rpc.call(w, "rebroadcast", std::move(replay), err);
  Check(err.empty() && result.isArray() && result.size() == 1 && result[0]["status"].get_str() == "resent" &&
            chain.broadcasts == 1 && w.signer->next_leaf_for(0, 0) == before,
        "the original payment still replays without allocating a leaf: " + err);
}

static UniValue identified_payment(const std::string& id, int64_t amount = 1'000'000) {
  OwnerRoot recipient{};
  recipient[0] = 0x99;
  UniValue params(UniValue::VARR);
  params.push_back(encode_address(Network::Regtest, recipient));
  params.push_back(amount);
  while (params.size() < 7)
    params.push_back(NullUniValue);
  params.push_back(id);
  return params;
}

static UniValue status_by_id(Rpc& rpc, WalletContext& w, const std::string& id, std::string& error) {
  UniValue args(UniValue::VARR);
  args.push_back(id);
  return rpc.call(w, "getpaymentstatus", args, error);
}

static void check_identified_invoice(const sfs::path& dir, Rpc& rpc) {
  FundingChain chain;
  Device wallet;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  wallet.setup("invoice", dir, seed, chain, rpc, "primary");
  if (!wallet.unlock()) {
    Check(false, "open wallet for identified invoice");
    return;
  }
  fund(wallet, chain);
  const auto salt = mksalt(28);
  const auto salt_hex = hex(std::vector<uint8_t>(salt.begin(), salt.end()));
  auto args = [&](bool retry, const std::string& fee) {
    auto params = identified_payment("salted");
    UniValue out(UniValue::VARR);
    for (size_t i = 0; i < params.size(); ++i) {
      if (i == 1 && retry)
        out.push_back(UniValue(UniValue::VNUM, "1e6"));
      else if (i == 3)
        out.push_back(UniValue(UniValue::VNUM, fee));
      else if (i == 6)
        out.push_back(retry ? salt_hex : ToUpper(salt_hex));
      else
        out.push_back(params[i]);
    }
    return out;
  };
  std::string err;
  const auto paid = rpc.call(wallet.ctx, "send", args(false, "50000"), err);
  if (!err.empty() || !paid["invoice_commitment"].isStr()) {
    Check(false, "pay an identified salted invoice: " + err);
    return;
  }
  wallet.restart();
  if (!wallet.ctx.signer)
    return;
  const auto replay = rpc.call(wallet.ctx, "send", args(true, "50000.0"), err);
  Check(err.empty() && replay["txid"].isStr() && replay["txid"].get_str() == paid["txid"].get_str() &&
            replay["invoice_commitment"].isStr() &&
            replay["invoice_commitment"].get_str() == paid["invoice_commitment"].get_str() && chain.broadcasts == 1,
        "equivalent hex and whole-unit spellings retrieve the same invoice after restart: " + err);
  (void)rpc.call(wallet.ctx, "send", args(true, "50001"), err);
  Check(err.find("PAYMENT_ID_CONFLICT") != std::string::npos, "a genuinely different fee still conflicts");
  (void)rpc.call(wallet.ctx, "send", args(true, "50000.01"), err);
  Check(err.find("whole units") != std::string::npos && wallet.ctx.signer->size() == 1 && chain.broadcasts == 1,
        "fractional units cannot round into a previously authorized fee");
}

static void check_payment_requests(const sfs::path& dir, Rpc& rpc) {
  FundingChain chain;
  Device original;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  original.setup("original", dir, seed, chain, rpc, "primary");
  Check(original.unlock(), "open the wallet before two requests");
  if (!original.ctx.signer)
    return;
  fund(original, chain);
  auto submit = [&]() {
    std::string error;
    const auto reply = rpc.call(original.ctx, "send", identified_payment("invoice-42"), error);
    return std::pair{reply, error};
  };
  std::promise<void> start;
  auto gate = start.get_future().share();
  auto concurrent = std::async(std::launch::async, [&] {
    gate.wait();
    return submit();
  });
  start.set_value();
  const auto [first, e1] = submit();
  const auto [second, e2] = concurrent.get();
  if (!e1.empty() || !e2.empty() || !first.isObject() || !second.isObject()) {
    Check(false, "both ID requests completed: " + e1 + " " + e2);
    return;
  }
  const auto txid = first["txid"].get_str();
  Check(txid == second["txid"].get_str() && first["payment_id"].get_str() == "invoice-42" &&
            second["payment_id"].get_str() == "invoice-42" && chain.broadcasts == 1 && original.ctx.signer->size() == 1,
        "concurrent identical requests produce one payment and one broadcast");
  original.restart();
  if (!original.ctx.signer)
    return;
  const auto [retry, e3] = submit();
  Check(e3.empty() && retry["status"].get_str() == "recorded" && retry["txid"].get_str() == txid &&
            chain.broadcasts == 1,
        "an identical retry after restart retrieves the stored payment");
  std::string err;
  (void)rpc.call(original.ctx, "send", identified_payment("invoice-42", 1'000'001), err);
  Check(err.find("PAYMENT_ID_CONFLICT") != std::string::npos && original.ctx.signer->size() == 1 &&
            chain.broadcasts == 1,
        "an existing ID cannot authorize a different amount");
  for (size_t arg = 2; arg <= 6; ++arg) {
    auto params = identified_payment("invoice-42");
    UniValue changed(UniValue::VARR);
    for (size_t i = 0; i < params.size(); ++i) {
      if (i != arg)
        changed.push_back(params[i]);
      else if (arg == 2) {
        UniValue coins(UniValue::VARR);
        coins.push_back(std::string(96, '0'));
        changed.push_back(coins);
      } else if (arg == 3)
        changed.push_back(int64_t(1500));
      else if (arg == 4)
        changed.push_back(true);
      else
        changed.push_back(std::string(96, '0'));
    }
    (void)rpc.call(original.ctx, "send", changed, err);
    Check(err.find("PAYMENT_ID_CONFLICT") != std::string::npos && chain.broadcasts == 1,
          "changing send parameter " + std::to_string(arg) + " is refused");
  }
  auto& w = original.ctx;
  Check(status_by_id(rpc, w, "never-used", err).isNull() && err.find("PAYMENT_ID_UNKNOWN") != std::string::npos,
        "an unknown ID has no local reservation");
  auto* connected = w.chain;
  w.chain = nullptr;
  const auto offline = status_by_id(rpc, w, "invoice-42", err);
  w.chain = connected;
  Check(err.empty() && offline["status"].get_str() == "recorded" && offline["txid"].get_str() == txid,
        "offline lookup returns only the durable reservation");

  auto inclusion = chain.count;
  WBlock confirmed;
  confirmed.height = inclusion;
  WTx spend;
  const auto binding = w.signer->bindings().begin()->second;
  spend.txid = binding.dig;
  WInput input;
  input.commitment = binding.replay.inputs.front();
  input.owner = original.ctx.km->active_receive_address();
  input.leaf_index = 0;
  spend.inputs.push_back(input);
  confirmed.txs.push_back(spend);
  sync_logged(w);
  original.tracker.process_block(confirmed);
  ++chain.count;
  const auto mined = status_by_id(rpc, w, "invoice-42", err);
  Check(err.empty() && mined["status"].get_str() == "confirming" &&
            mined["height"].getInt<int64_t>() == int64_t(inclusion),
        "identified payment reflects its active-chain inclusion");
  CoinTracker unwatched;
  w.tracker = &unwatched;
  const auto saved_count = chain.count;
  for (const auto count : {saved_count, binding.replay.expiry_height + 1}) {
    chain.count = count;
    const auto incomplete = status_by_id(rpc, w, "invoice-42", err);
    Check(err.empty() && incomplete["status"].get_str() == "recorded" && incomplete["txid"].get_str() == txid,
          "an unwatched input provides no negative confirmation evidence, even after expiry");
  }
  chain.count = saved_count;
  w.tracker = &original.tracker;
  --chain.count;
  original.tracker.disconnect_block(inclusion);
  const auto removed = status_by_id(rpc, w, "invoice-42", err);
  Check(err.empty() && removed["status"].get_str() == "unobserved" && removed["txid"].get_str() == txid &&
            !removed.exists("height") && chain.broadcasts == 1 && w.signer->size() == 1,
        "a reorg clears confirmation without authorizing another payment");
  (void)rpc.call(original.ctx, "send", identified_payment(""), err);
  Check(err.find("PAYMENT_ID_INVALID") != std::string::npos, "empty payment IDs are refused");
  // The recovered view has one authenticated old payment but cannot prove it has every old ID.
  w.recovered_height = 1;
  persist_recovered(w);
  persist_fence_applied(w);
  original.restart();
  if (!w.signer)
    return;
  const auto known = rpc.call(w, "send", identified_payment("invoice-42"), err);
  Check(err.empty() && known.isObject() && known["txid"].get_str() == txid && chain.broadcasts == 1,
        "an ordinary restore can retrieve a known request");
  (void)status_by_id(rpc, w, "unseen", err);
  Check(err.find("PAYMENT_ID_HISTORY_INCOMPLETE") != std::string::npos,
        "a restored wallet distinguishes a missing payment record from a fresh unused ID");
  (void)rpc.call(w, "send", identified_payment("unseen"), err);
  Check(err.find("PAYMENT_ID_HISTORY_INCOMPLETE") != std::string::npos && w.signer->size() == 1 &&
            chain.broadcasts == 1,
        "a settled recovery cannot issue a new payment against incomplete ID history");
}

// The node accepted the first submission, but the client never received its reply.
struct LostReplyChain : FundingChain {
  std::vector<std::vector<uint8_t>> submissions;
  Hash broadcast(const std::vector<uint8_t>& wire) override {
    submissions.push_back(wire);
    if (submissions.size() == 1)
      throw std::runtime_error("connection closed before reply");
    if (submissions.back() == submissions.front())
      throw std::runtime_error("txn-already-in-mempool");
    throw std::runtime_error("unexpected different transaction");
  }
};

static void check_lost_reply(const sfs::path& dir, Rpc& rpc) {
  LostReplyChain chain;
  Device original;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  original.setup("original", dir, seed, chain, rpc, "primary");
  Check(original.unlock(), "open the wallet before submission");
  if (!original.ctx.signer)
    return;
  fund(original, chain);
  std::string err;
  (void)rpc.call(original.ctx, "send", identified_payment("lost-node-ack"), err);
  Check(err.find("connection closed before reply") != std::string::npos && chain.submissions.size() == 1,
        "the node received the payment before the reply was lost");
  original.lock();

  Device restarted;
  restarted.reopen("restarted", dir, chain, rpc, "primary");
  Check(restarted.unlock(), "reopen after the lost node reply");
  if (!restarted.ctx.signer)
    return;
  auto& w = restarted.ctx;
  const auto pending = rpc.call(w, "listpending", UniValue(UniValue::VARR), err);
  if (!pending.isArray() || pending.size() != 1) {
    Check(false, "the pending payment is discoverable after restart: " + err);
    return;
  }
  const auto txid = pending[0]["txid"].get_str();
  const auto retry = rpc.call(w, "send", identified_payment("lost-node-ack"), err);
  Check(err.empty() && retry.isObject() && retry["txid"].get_str() == txid && retry["status"].get_str() == "recorded" &&
            chain.submissions.size() == 1,
        "an identified retry after a lost reply returns the original payment without a second submission");
  const auto observed = status_by_id(rpc, w, "lost-node-ack", err);
  Check(err.empty() && observed.isObject() && observed["txid"].get_str() == txid &&
            observed["status"].get_str() == "unobserved" && chain.submissions.size() == 1,
        "an unobserved payment remains identifiable after a lost reply and restart");
  const auto balance = rpc.call(w, "getbalance", UniValue(UniValue::VARR), err);
  Check(err.empty() && balance.isObject() && balance["available_units"].getInt<int64_t>() == 0,
        "the reserved input stays out of the available balance");
  const auto cursor = w.signer->next_leaf_for(0, 0);
  UniValue replay(UniValue::VARR);
  replay.push_back(txid);
  const auto result = rpc.call(w, "rebroadcast", std::move(replay), err);
  Check(err.empty() && result.isArray() && result.size() == 1 && result[0]["txid"].get_str() == txid &&
            result[0]["status"].get_str() == "pending" && chain.submissions.size() == 2 &&
            chain.submissions[0] == chain.submissions[1] && w.signer->size() == 1 &&
            w.signer->next_leaf_for(0, 0) == cursor,
        "the node recognizes the identical payment and the wallet preserves its one reservation");
  const auto change = w.signer->bindings().begin()->second.replay.outputs.back();
  WBlock mined;
  mined.height = chain.count;
  WTx spend;
  spend.outputs = {{change.amount, change.owner, change.salt}};
  mined.txs = {spend};
  restarted.tracker.process_block(mined);
  const auto coins = restarted.tracker.coins();
  Check(std::any_of(coins.begin(),
                    coins.end(),
                    [&](const Coin& coin) { return coin.owner == change.owner && coin.amount == change.amount; }),
        "a restarted wallet recognizes change from a payment whose node reply was lost");
}

static void check_imported_invoice(const sfs::path& dir, Rpc& rpc, bool manual) {
  FundingChain chain;
  Device wallet;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  wallet.setup("wallet", dir, seed, chain, rpc, "primary");
  if (!wallet.unlock()) {
    Check(false, "open a wallet to receive an authenticated payment record");
    return;
  }
  fund(wallet, chain);
  // A prior client paid this invoice with a different input. There is still a
  // spendable coin in this wallet, and the node has no live invoice output.
  auto saved = Vault::open(wallet.ctx.vault_key, wallet.ctx.vault_scope(), wallet.own_blob());
  if (!saved) {
    Check(false, "read the configured writer snapshot");
    return;
  }
  OwnerRoot recipient{};
  recipient[0] = 0x99;
  const auto salt = mksalt(28);
  Binding old;
  old.dig[0] = 7;
  Hash input{};
  input[0] = 8;
  old.replay.inputs = {input};
  old.replay.outputs = {{1'000'000, recipient, salt}, {5'000, recipient, mksalt(33)}};
  old.replay.expiry_height = 30;
  saved->bindings.emplace(Path{0, 0, 4}, old);
  ++saved->writer->sequence;
  const auto blob = Vault::seal(wallet.ctx.vault_key, wallet.ctx.vault_scope(), *saved);
  std::string err;
  if (manual) {
    Check(wallet.import_blob(blob, err) == 1, "manual import added the paid invoice binding: " + err);
  } else {
    atomic_write(wallet.ctx.vault_path, blob);
  }
  UniValue args(UniValue::VARR);
  args.push_back(encode_address(Network::Regtest, recipient));
  args.push_back(int64_t(1'000'000));
  while (args.size() < 6)
    args.push_back(NullUniValue);
  args.push_back(hex(std::vector<uint8_t>(salt.begin(), salt.end())));
  (void)rpc.call(wallet.ctx, "send", args, err);
  Check(err.find("INVOICE_ALREADY_PAID") != std::string::npos && wallet.ctx.signer->size() == 1 &&
            chain.broadcasts == 0,
        std::string(manual ? "manual import" : "replica refresh") + " protects the paid invoice before a restart");
}

static void check_invoice_file(const sfs::path& dir, Rpc& rpc) {
  FundingChain chain;
  Device wallet;
  std::array<uint8_t, 64> seed{};
  seed.fill(0x5A);
  wallet.setup("wallet", dir, seed, chain, rpc, "primary");
  if (!wallet.unlock()) {
    Check(false, "open a wallet for the paid invoice record");
    return;
  }
  auto& w = wallet.ctx;
  Hash known{};
  known[0] = 9;
  w.paid_invoices.insert(known);
  persist_invoices(w);
  std::vector<uint8_t> raw;
  if (!read_file(w.invoices_path, raw) || !wallet_mac_verify_strip(raw, marker_seed_for(w))) {
    Check(false, "read the authenticated invoice record");
    return;
  }
  for (bool duplicate : {false, true}) {
    auto changed = raw;
    if (duplicate) {
      changed[8] = 2;
      changed.insert(changed.end(), known.begin(), known.end());
    } else {
      changed.push_back(1);
    }
    wallet_mac_append(changed, marker_seed_for(w));
    atomic_write(w.invoices_path, changed);
    bool refused = false;
    try {
      load_invoices(w);
    } catch (const std::runtime_error&) {
      refused = true;
    }
    Check(refused && w.paid_invoices == std::set<Hash>{known},
          "an ambiguous authenticated invoice file cannot replace the last known set");
  }
}

int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-reservation-restart-" + std::to_string(::getpid()));
  FundingChain chain;
  Rpc rpc;
  check_restart(dir / "reservation", chain, rpc);
  check_lost_reply(dir / "reply", rpc);
  check_invoice_file(dir / "invoice-file", rpc);
  check_identified_invoice(dir / "identified-invoice", rpc);
  check_payment_requests(dir / "requests", rpc);
  check_imported_invoice(dir / "manual-invoice", rpc, true);
  check_imported_invoice(dir / "refresh-invoice", rpc, false);
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
