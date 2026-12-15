// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// KernelNotifications: the node's concrete kernel::Notifications.
//
// The ChainstateManager raises fatalError() on unrecoverable conditions (network expiry, no common
// ancestor, connect/disconnect commit failure). This class logs the error, latches it, and requests
// a clean shutdown through a hook injected at init (wired to the g_shutdown SignalInterrupt).
// The blockTip, headerTip, progress and warning methods keep the base no-op defaults.
// With no hook set (standalone use, tests) fatalError only logs and latches; it never exits.

#ifndef SPECIE_CHAINSTATE_KERNEL_NOTIFICATIONS_HPP
#define SPECIE_CHAINSTATE_KERNEL_NOTIFICATIONS_HPP

#include <kernel/notifications_interface.h>
#include <util/translation.h>

#include <atomic>
#include <functional>
#include <mutex>
#include <string>

namespace specie::node {

class KernelNotifications final : public kernel::Notifications {
public:
  // Installs the callback that requests a clean node shutdown; unset means log-only.
  void SetShutdownRequest(std::function<void()> fn) { m_shutdown_request = std::move(fn); }

  // Invokes the shutdown hook, if set; used by fatalError and the stop RPC.
  void RequestShutdown() const {
    if (m_shutdown_request)
      m_shutdown_request();
  }

  void fatalError(const bilingual_str& message) override;

  bool HadFatalError() const { return m_fatal.load(std::memory_order_acquire); }
  std::string FatalMessage() const {
    std::lock_guard<std::mutex> l(m_mutex);
    return m_message;
  }

  // Test only: sets or clears the fatal flag without touching state or requesting shutdown.
  void TestSetFatal(bool f) { m_fatal.store(f, std::memory_order_release); }

private:
  std::atomic<bool> m_fatal{false};
  mutable std::mutex m_mutex;
  std::string m_message;
  std::function<void()> m_shutdown_request;
};

}

#endif
