// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Serialize RPC handlers, background synchronization, and idle locking.
#include "wallet_rpc_context.hpp"

#include "wallet_log.hpp"
#include "wallet_rpc.hpp"
#include "wallet_scan.hpp"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <univalue.h>

#include <algorithm>
#include <exception>

namespace specie::walletd {
namespace {
std::mutex g_wallet_mtx;
std::chrono::steady_clock::time_point g_last_activity = std::chrono::steady_clock::now();

}

RpcTrace::RpcTrace(const JSONRPCRequest& req)
    : lk_(g_wallet_mtx), method(req.strMethod), t0(std::chrono::steady_clock::now()) {
  wlog(LogLevel::Debug, "rpc", "<- " + method);
}
RpcTrace::~RpcTrace() {
  const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
  const bool failed = std::uncaught_exceptions() > 0;
  wlog(LogLevel::Debug, "rpc", method + (failed ? " FAILED (" : " ok (") + std::to_string(ms) + "ms)");
}
void RpcTrace::wait_without_wallet_lock(const std::function<void()>& wait) {
  lk_.unlock();
  try {
    wait();
  } catch (...) {
    lk_.lock();
    throw;
  }
  lk_.lock();
}

WalletContext& EnsureWalletContext(const std::any& context) {
  if (context.has_value()) {
    if (auto** p = std::any_cast<WalletContext*>(&const_cast<std::any&>(context))) {
      if (*p)
        return **p;
    }
  }
  throw JSONRPCError(RPC_INTERNAL_ERROR, "Wallet context not available");
}

void require_unlocked(WalletContext& w) {
  if (!w.km)
    throw JSONRPCError(RPC_WALLET_UNLOCK_NEEDED, "wallet is locked; call walletunlock");
}

void require_keys(WalletContext& w) {
  require_unlocked(w);
  note_wallet_activity();
}

bool armed_recovery_risk(const JSONRPCRequest& req, size_t idx) {
  return req.params.size() > idx && !req.params[idx].isNull() && req.params[idx].get_bool();
}

void note_wallet_activity() {
  g_last_activity = std::chrono::steady_clock::now();
}

void wallet_idle_lock_tick(WalletContext& w, int64_t idle_ms) {
  std::unique_lock<std::mutex> lk(g_wallet_mtx, std::try_to_lock);
  if (!lk.owns_lock() || !w.km)
    return;
  const auto idle =
      std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - g_last_activity).count();
  if (idle < idle_ms)
    return;
  wallet_lock(w);
  wlog(LogLevel::Info, "lock", "auto-locked after idle (" + std::to_string(idle / 1000) + "s)");
}

bool wallet_sync_tick(WalletContext& w, int64_t interval_ms) {
  const auto now = std::chrono::steady_clock::now();
  if (now < w.sync_tick_next)
    return false;
  std::unique_lock<std::mutex> lk(g_wallet_mtx, std::try_to_lock);
  if (!lk.owns_lock())
    return false;
  if (!w.chain || !w.tracker)
    return false;
  w.sync_tick_next = now + std::chrono::milliseconds(interval_ms);
  const uint64_t before = w.highwater.last_scanned_height;
  try {
    const uint64_t reached = sync_logged(w, SYNC_TICK_BUDGET);
    const uint64_t node_count = w.tracker->last_node_count();
    const bool capped = node_count > 0 && reached < node_count - 1;
    if (capped)
      w.sync_tick_next = std::chrono::steady_clock::now() +
                         std::chrono::milliseconds(std::min<int64_t>(interval_ms, SYNC_TICK_CATCHUP_GAP_MS));
    if (!capped) {
      try {
        sweep_ready_twins(w, reached);
      } catch (const UniValue& err) {
        wlog(LogLevel::Debug, "sweep", err.write());
      }
    }
    if (reached > before + 100)
      wlog(LogLevel::Info,
           "sync",
           "catch-up: scanned " + std::to_string(before) + " -> " + std::to_string(reached) + " (" +
               std::to_string(reached - before) + " blocks this tick" + (capped ? "; more to do" : "") + ")");
  } catch (const std::exception& e) {
    w.sync_tick_next = now + std::chrono::milliseconds(SYNC_TICK_BACKOFF_MS);
    wlog(LogLevel::Debug, "sync", std::string("tick: node unavailable, backing off: ") + e.what());
  }
  return true;
}
}
