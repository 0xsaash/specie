// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements KernelNotifications::fatalError for the node.
//
// A fatal error records its message, sets the latched fatal flag, logs it, and then requests a
// clean shutdown through the hook installed by the application.

#include <chainstate/kernel_notifications.hpp>

#include <logging.h>

namespace specie::node {

// Latches the fatal flag and message, logs the error, and requests shutdown.
void KernelNotifications::fatalError(const bilingual_str& message) {
  {
    std::lock_guard<std::mutex> l(m_mutex);
    m_message = message.original;
  }
  m_fatal.store(true, std::memory_order_release);
  LogError("*** FATAL: %s\n", message.original);
  RequestShutdown();
}

}
