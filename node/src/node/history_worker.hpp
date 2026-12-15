// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Background thread that drives the history service toward the node's latest captured tip.
// Notify() sets a single pending flag (O(1), safe under cs_main), so bursts of notifications
// collapse into one drive toward the newest target.
// A drive returns a typed DriveResult. Transient failures retry with a short capped backoff that a
// new Notify or Stop wakes early. Persistent failures (store fault, capacity exceeded) use a longer
// escalating cooldown that only Stop interrupts, so new blocks cannot cause a rebuild loop; retries
// continue at the cap, so freeing disk space restores service.
// Stop() wakes waits and raises a cancel flag polled in the heavy pre-publication scans; a drive may
// still finish one load, one comparison, up to two persist passes and GC first. Stop the worker
// before destroying the service, store or captured ancestry.
#ifndef SPECIE_NODE_HISTORY_WORKER_HPP
#define SPECIE_NODE_HISTORY_WORKER_HPP

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <functional>
#include <mutex>
#include <thread>

namespace specie::node {

// Outcome of one drive step, so retry policy depends on the fault kind rather than a count.
enum class DriveResult {
  Applied,
  Transient,
  RecoveryFault,
  CapacityExceeded,
};

class HistoryWorker {
public:
  // Drives the service one step toward the latest captured target; must not throw.
  using DriveOnce = std::function<DriveResult(const std::atomic<bool>& cancel)>;

  // Called at the start and end of a persistent-fault episode, never per retry.
  using FaultObserver = std::function<void(bool recovered, uint64_t consecutive, DriveResult last)>;

  HistoryWorker(DriveOnce drive,
                std::chrono::milliseconds backoff_base = std::chrono::milliseconds(50),
                std::chrono::milliseconds backoff_cap = std::chrono::milliseconds(5000),
                std::chrono::milliseconds fault_base = std::chrono::milliseconds(1000),
                std::chrono::milliseconds fault_cap = std::chrono::milliseconds(60000),
                FaultObserver on_fault = nullptr)
      : m_drive(std::move(drive)), m_backoff_base(backoff_base), m_backoff_cap(backoff_cap), m_fault_base(fault_base),
        m_fault_cap(fault_cap), m_on_fault(std::move(on_fault)) {}
  ~HistoryWorker() { Stop(); }
  HistoryWorker(const HistoryWorker&) = delete;
  HistoryWorker& operator=(const HistoryWorker&) = delete;

  void Start() {
    std::lock_guard<std::mutex> lk(m_mtx);
    if (m_running)
      return;
    m_running = true;
    m_stop = false;
    m_cancel.store(false);
    m_thread = std::thread([this] { Loop(); });
  }

  // Marks work pending and wakes the worker; O(1).
  void Notify() {
    {
      std::lock_guard<std::mutex> lk(m_mtx);
      m_pending = true;
    }
    m_cv.notify_one();
  }

  // Interrupts any wait or backoff, cancels an in-flight drive and joins; idempotent.
  void Stop() {
    std::thread t;
    {
      std::lock_guard<std::mutex> lk(m_mtx);
      if (!m_running)
        return;
      m_stop = true;
      m_cancel.store(true);
      t = std::move(m_thread);
      m_running = false;
    }
    m_cv.notify_all();
    if (t.joinable())
      t.join();
  }

  uint64_t DrivesAttempted() const { return m_drives_attempted.load(); }
  uint64_t DrivesSucceeded() const { return m_drives_succeeded.load(); }
  // Back-to-back persistent failures, reset by any successful drive.
  uint64_t ConsecutiveFaults() const { return m_consecutive_faults.load(); }

private:
  void Loop() {
    for (;;) {
      {
        std::unique_lock<std::mutex> lk(m_mtx);
        m_cv.wait(lk, [this] { return m_pending || m_stop; });
        if (m_stop)
          return;
        m_pending = false;
      }
      std::chrono::milliseconds transient_backoff = m_backoff_base;
      std::chrono::milliseconds fault_cooldown = m_fault_base;
      for (;;) {
        DriveResult r;
        m_drives_attempted.fetch_add(1);
        try {
          r = m_drive(m_cancel);
        } catch (...) {
          r = DriveResult::RecoveryFault;
        }
        if (m_cancel.load())
          return;

        if (r == DriveResult::Applied) {
          m_drives_succeeded.fetch_add(1);
          OnApplied();
          break;
        }

        if (r == DriveResult::Transient) {
          std::unique_lock<std::mutex> lk(m_mtx);
          if (m_cv.wait_for(lk, transient_backoff, [this] { return m_stop || m_pending; })) {
            if (m_stop)
              return;
            m_pending = false;
          }
          transient_backoff = std::min(transient_backoff * 2, m_backoff_cap);
          continue;
        }

        OnPersistentFault(r);
        {
          std::unique_lock<std::mutex> lk(m_mtx);
          if (m_cv.wait_for(lk, fault_cooldown, [this] { return m_stop; }))
            return;
        }
        fault_cooldown = std::min(fault_cooldown * 2, m_fault_cap);
      }
    }
  }

  void OnPersistentFault(DriveResult r) {
    const uint64_t n = m_consecutive_faults.fetch_add(1) + 1;
    if (!m_fault_logged) {
      m_fault_logged = true;
      if (m_on_fault)
        m_on_fault(false, n, r);
    }
  }
  void OnApplied() {
    if (m_fault_logged && m_on_fault)
      m_on_fault(true, m_consecutive_faults.load(), DriveResult::Applied);
    m_consecutive_faults.store(0);
    m_fault_logged = false;
  }

  DriveOnce m_drive;
  const std::chrono::milliseconds m_backoff_base;
  const std::chrono::milliseconds m_backoff_cap;
  const std::chrono::milliseconds m_fault_base;
  const std::chrono::milliseconds m_fault_cap;
  FaultObserver m_on_fault;

  mutable std::mutex m_mtx;
  std::condition_variable m_cv;
  bool m_pending = false;
  bool m_stop = false;
  bool m_running = false;
  std::atomic<bool> m_cancel{false};
  std::thread m_thread;
  std::atomic<uint64_t> m_drives_attempted{0};
  std::atomic<uint64_t> m_drives_succeeded{0};
  std::atomic<uint64_t> m_consecutive_faults{0};
  bool m_fault_logged = false;
};

}

#endif
