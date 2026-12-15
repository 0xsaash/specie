// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of DriveToTarget, the producer state machine declared in producer_driver.hpp.
// It loops while coverage is below the target, assembling, folding and committing one height at a
// time, with count- and wall-clock-bounded retries so a failing daemon or a racing tip yields
// instead of spinning.

#include <consensus/fold/producer_driver.hpp>

namespace specie::consensus::fold {

DriveResult DriveToTarget(ProducerEnv& env,
                          IStatelessFold& fold,
                          DriveTrace& trace,
                          int max_reissue,
                          std::chrono::steady_clock::duration retry_budget) {
  using Clock = std::chrono::steady_clock;
  const bool time_bounded = retry_budget > Clock::duration::zero();
  int stale_streak = 0;
  int regress_streak = 0;

  int64_t budget_height = -1;
  Clock::time_point retry_deadline{};
  bool first_attempt_used = false;

  while (env.Cov() < env.Target()) {
    if (env.Cancelled())
      return DriveResult::Cancelled;
    const int64_t H = env.Cov() + 1;

    if (time_bounded && H != budget_height) {
      budget_height = H;
      retry_deadline = Clock::now() + retry_budget;
      first_attempt_used = false;
    }
    fold.SetRecoveryDeadline(time_bounded ? retry_deadline : Clock::time_point::max());

    std::vector<uint8_t> block_wire, witness_bundle, prev_agg;
    trace.assembled.push_back(H);
    if (!env.Assemble(H, block_wire, witness_bundle, prev_agg)) {
      if (++stale_streak > max_reissue)
        return DriveResult::Yielded;
      continue;
    }
    stale_streak = 0;

    if (H > 1 && prev_agg.empty()) {
      if (++regress_streak > max_reissue)
        return DriveResult::Yielded;
      continue;
    }
    regress_streak = 0;

    bool advanced_or_reassemble = false;
    for (int attempt = 0; attempt <= max_reissue && !advanced_or_reassemble; ++attempt) {
      if (env.Cancelled())
        return DriveResult::Cancelled;
      if (time_bounded && first_attempt_used && Clock::now() >= retry_deadline)
        break;
      first_attempt_used = true;
      std::vector<uint8_t> agg;
      const auto fold_t0 = Clock::now();
      const int32_t rc = fold.Fold(prev_agg, block_wire, witness_bundle, agg);
      const int64_t fold_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - fold_t0).count();
      trace.folded.push_back(H);

      switch (ClassifyFold(rc)) {
      case FoldDisposition::Success: {
        bool written = false;
        for (int w = 0; w <= max_reissue; ++w) {
          if (env.Commit(H, block_wire, agg)) {
            written = true;
            break;
          }
        }
        if (!written)
          return DriveResult::SystemError;
        trace.committed.push_back(H);
        trace.committed_ms.push_back(fold_ms);
        env.NoteProveSample(H, fold_ms);
        advanced_or_reassemble = true;
        break;
      }
      case FoldDisposition::Transient:
        break;
      case FoldDisposition::BundleDecode:
        if (!env.Reconcile(H))
          return DriveResult::Stalled;
        advanced_or_reassemble = true;
        break;
      case FoldDisposition::Permanent:
        return DriveResult::Halted;
      }
    }
    if (!advanced_or_reassemble)
      return DriveResult::SystemError;
  }
  return DriveResult::ReachedTarget;
}

}
