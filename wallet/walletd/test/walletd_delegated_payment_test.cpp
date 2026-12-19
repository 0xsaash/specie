// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Payment-ID retries and delegated limits through the registered send handler.
#include "bbox_harness.hpp"
#include "wallet_scan.hpp"
#include "wallet_server.hpp"
#include <future>

using namespace specie::walletd;
namespace {
struct Chain : FakeChain {
  WBlock credit, inclusion;
  WBlock get_block(uint64_t h) override {
    if (h == credit.height)
      return credit;
    return h == inclusion.height ? inclusion : FakeChain::get_block(h);
  }
};

void exercise(const sfs::path& dir) {
  Chain chain;
  Rpc rpc;
  Bip39Seed seed{};
  seed.fill(0x67);
  Device wallet;
  wallet.setup("payer", dir, seed, chain, rpc, "primary");
  if (!wallet.unlock())
    throw std::runtime_error("could not open payer");
  const auto owner = wallet.ctx.km->active_root();
  WTx funds;
  for (uint8_t i = 1; i < 5; ++i)
    funds.outputs.push_back({50'000'000, owner, mksalt(i), i});
  chain.credit.height = 5;
  chain.credit.txs = {funds};
  wallet.tracker.rewind_scan();
  sync_logged(wallet.ctx);
  UniValue args(UniValue::VARR);
  args.push_back(encode_address(Network::Regtest, mksalt(51)));
  args.push_back(int64_t(1'000'000));
  std::string err;
  const auto preview = rpc.call(wallet.ctx, "buildtx", args, err);
  if (!err.empty())
    throw std::runtime_error(err);
  const auto debit = uint64_t(1'000'000) + std::stoull(preview["fee"].get_str());
  wallet.ctx.delegated_limits = DelegatedLimits{debit, debit, 3600};
  auto request = [&](const std::string& id, bool arm = false, int64_t amount = 1'000'000) {
    UniValue params(UniValue::VARR);
    params.push_back(args[0]);
    params.push_back(amount);
    params.push_back(UniValue{});
    params.push_back(UniValue{});
    params.push_back(arm);
    params.push_back(UniValue{});
    params.push_back(UniValue{});
    params.push_back(id);
    return params;
  };
  auto send = [&](Device& d, UniValue params, std::string& error) {
    return rpc.call(d.ctx, "send", std::move(params), error, std::string(delegated_user));
  };
  Check(send(wallet, args, err).isNull() && err.find("DELEGATED_PAYMENT_REQUIRED") != err.npos,
        "an agent must identify each payment");
  Check(send(wallet, request("override", true), err).isNull() && err.find("DELEGATED_PAYMENT_REQUIRED") != err.npos,
        "a delegate cannot arm a recovery override");
  auto race = [&](const std::string& id) {
    std::string error;
    auto result = send(wallet, request(id), error);
    return std::pair{result, error};
  };
  auto first = std::async(std::launch::async, race, "work-a");
  auto second = std::async(std::launch::async, race, "work-b");
  auto a = first.get(), b = second.get();
  const bool a_won = a.first.isObject();
  const auto& accepted = a_won ? a : b;
  const auto& rejected = a_won ? b : a;
  if (!accepted.first.isObject() || rejected.second.find("DELEGATED_WINDOW_LIMIT") == err.npos)
    throw std::runtime_error("concurrent payment results: " + a.second + " / " + b.second);
  const auto id = a_won ? "work-a" : "work-b";
  const auto txid = accepted.first["txid"].get_str();
  Check(chain.broadcasts == 1 && wallet.ctx.signer->size() == 1, "concurrent requests spend the budget once");
  const auto bindings = wallet.ctx.signer->bindings();
  const auto& saved = bindings.begin()->second;
  Check(saved.request->charge->units == debit, "the charge includes the actual fee ceiling");
  wallet.lock();
  Device reopened;
  reopened.reopen("payer", dir, chain, rpc, "primary");
  reopened.ctx.delegated_limits = DelegatedLimits{debit, debit, 3600};
  if (!reopened.unlock())
    throw std::runtime_error("could not reopen payer");
  auto retry = [&] {
    const auto result = send(reopened, request(id), err);
    return err.empty() && result["status"].get_str() == "recorded" && result["txid"].get_str() == txid;
  };
  Check(retry(), "a retry after restart returns the original payment ID receipt");
  auto changed = request(id, false, 1'000'001);
  Check(send(reopened, changed, err).isNull() && err.find("PAYMENT_ID_CONFLICT") != err.npos,
        "changed terms under a reserved ID refuse");
  WTx mined;
  mined.txid = saved.dig;
  mined.inputs = {{saved.replay.inputs.front(), owner, bindings.begin()->first.leaf, saved.input_slots.front()}};
  chain.inclusion.height = chain.count++;
  chain.inclusion.hash = mksalt(79);
  chain.inclusion.txs = {mined};
  sync_logged(reopened.ctx);
  UniValue lookup(UniValue::VARR);
  lookup.push_back(id);
  auto status = [&] {
    return rpc.call(reopened.ctx, "getpaymentstatus", lookup, err, std::string(delegated_user))["status"].get_str();
  };
  Check(status() == "confirming" && retry(), "inclusion keeps the original payment receipt");
  chain.inclusion = {};
  sync_logged(reopened.ctx);
  Check(status() == "unobserved", "the wallet observed the inclusion disconnect");
  Check(retry() && send(reopened, request("after-reorg"), err).isNull() &&
            err.find("DELEGATED_WINDOW_LIMIT") != err.npos && chain.broadcasts == 1,
        "a reorg cannot renew the allowance or duplicate a debit");
}
}
int main() {
  const auto dir = sfs::temp_directory_path() / ("specie-delegated-rpc-" + std::to_string(getpid()));
  try {
    exercise(dir);
  } catch (const std::exception& e) {
    Check(false, e.what());
  }
  sfs::remove_all(dir);
  return g_fail ? 1 : 0;
}
