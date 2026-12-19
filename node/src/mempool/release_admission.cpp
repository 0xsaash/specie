// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseAdmission implementation: screening, FRI verify, and atomic pool commit.
// Screening rejects malformed or oversized wire, mixed chain ids, failed self-cert,
// and tip-dependent faults (ramp height, registration, replay, reserve, fee/headroom).
// The worker verifies the batch proof with no chain lock held, then rechecks the tip
// and inserts under the exclusive lock. A stale-tip proof reject MUST not be cached
// or penalized; local verifier faults are discarded without a peer penalty.
// Proof rejects 3, 5 and 7 are tip-dependent; 1, 4, 6 and 9 are permanent (20, or 50 for 4).
// The worker drains the RPC queue before the P2P queue.

#include <mempool/release_admission.hpp>

#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/registry_tree.hpp>
#include <ledger/ledger_abi.h>
#include <ledger/word_codec.h>

#include <array>
#include <cstring>
#include <limits>
#include <set>

namespace specie::mempool {

namespace {

uint32_t ReadU32LE(const uint8_t* p) {
  return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8) | (static_cast<uint32_t>(p[2]) << 16) |
         (static_cast<uint32_t>(p[3]) << 24);
}

bool CheckParamWordsSelfCert(const tx::Word& chain_id, const std::array<tx::Word, tx::pw::COUNT>& params) {
  const auto& cfg = params[tx::pw::CFG];
  const uint32_t env_ver = ReadU32LE(cfg.data());
  if (env_ver != 1u)
    return false;
  for (std::size_t i = 8; i < cfg.size(); ++i) {
    if (cfg[i] != 0)
      return false;
  }

  std::vector<specie_core::W12> pw_w12;
  pw_w12.reserve(tx::pw::COUNT);
  for (const auto& w : params) {
    pw_w12.push_back(specie::ledger::WordFromBytes(w.data()));
  }
  const specie_core::W12 derived = specie_core::RegistryTree::chain_id_fold(pw_w12);
  const specie_core::W12 expected = specie::ledger::WordFromBytes(chain_id.data());
  return derived == expected;
}

const char* AbiVerdictName(int32_t rc) {
  switch (rc) {
  case 0:
    return "Foldable";
  case 1:
    return "Malformed";
  case 3:
    return "ParamMismatch";
  case 4:
    return "ProofOrVkRejected";
  case 5:
    return "PiUnbound";
  case 6:
    return "AmountRange";
  case 7:
    return "BelowFloor";
  case 9:
    return "AmountLimitExceeded";
  default:
    return (rc < 0) ? "VerifierUnavailable" : "Rejected";
  }
}

}

bool BoundedRejectCache::Lookup(const tx::BatchId& id, ReleaseAdmissionResult* out) {
  const auto it = m_map.find(id);
  if (it == m_map.end())
    return false;
  m_order.splice(m_order.begin(), m_order, it->second);
  if (out)
    *out = it->second->res;
  return true;
}

void BoundedRejectCache::Insert(const tx::BatchId& id, const ReleaseAdmissionResult& res) {
  if (m_cap == 0)
    return;
  const auto it = m_map.find(id);
  if (it != m_map.end()) {
    it->second->res = res;
    m_order.splice(m_order.begin(), m_order, it->second);
    return;
  }
  if (m_order.size() >= m_cap) {
    const tx::BatchId victim = m_order.back().id;
    m_map.erase(victim);
    m_order.pop_back();
  }
  m_order.push_front(Entry{id, res});
  m_map.emplace(id, m_order.begin());
}

ReleaseAdmission::ReleaseAdmission(ReleaseAdmissionEnv env, uint64_t min_release_batch_fee)
    : m_env(std::move(env)), m_min_fee(min_release_batch_fee) {}

ReleaseAdmission::~ReleaseAdmission() {
  Stop();
}

void ReleaseAdmission::Start() {
  std::lock_guard<std::mutex> lk(m_mu);
  if (m_running)
    return;
  m_stop = false;
  m_running = true;
  m_worker = std::thread([this]() { WorkerLoop(); });
}

void ReleaseAdmission::Stop() {
  std::thread to_join;
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (!m_running)
      return;
    m_stop = true;
    m_cv.notify_all();
    to_join = std::move(m_worker);
    m_running = false;
  }
  if (to_join.joinable())
    to_join.join();

  std::lock_guard<std::mutex> lk(m_mu);
  ReleaseAdmissionResult stopped;
  stopped.local_fault = true;
  stopped.stage = "shutdown";
  stopped.verdict = "admission worker stopped";
  for (auto& [id, waiters] : m_pending) {
    for (auto& w : waiters) {
      std::lock_guard<std::mutex> wlk(w->mu);
      if (!w->done) {
        w->done = true;
        w->result = stopped;
        w->cv.notify_all();
      }
    }
  }
  m_pending.clear();
  m_rpc_queue.clear();
  m_p2p_queue.clear();
}

void ReleaseAdmission::SetMinReleaseBatchFee(uint64_t fee) {
  std::lock_guard<std::mutex> lk(m_mu);
  m_min_fee = fee;
}

uint64_t ReleaseAdmission::MinReleaseBatchFee() const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_min_fee;
}

void ReleaseAdmission::OnTipChanged() {
  std::lock_guard<std::mutex> lk(m_mu);
  m_tip_reject.Clear();
}

bool ReleaseAdmission::IsKnownRejectedOrPending(const tx::BatchId& id) const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_pending.count(id) != 0 || m_perm_reject.Contains(id) || m_tip_reject.Contains(id);
}

bool ReleaseAdmission::IsPendingVerify(const tx::BatchId& id) const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_pending.count(id) != 0;
}

bool ReleaseAdmission::IsPermanentRejected(const tx::BatchId& id) const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_perm_reject.Contains(id);
}

bool ReleaseAdmission::IsTipRejected(const tx::BatchId& id) const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_tip_reject.Contains(id);
}

std::size_t ReleaseAdmission::P2pQueueSize() const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_p2p_queue.size();
}

std::size_t ReleaseAdmission::RpcQueueSize() const {
  std::lock_guard<std::mutex> lk(m_mu);
  return m_rpc_queue.size();
}

ReleaseAdmissionResult ReleaseAdmission::RunPhaseA(std::span<const uint8_t> raw_bytes,
                                                   bool dry_run,
                                                   PendingJob& out_job) const {
  ReleaseAdmissionResult res;
  res.stage = "decode";

  if (raw_bytes.size() > tx::MAX_RELEASE_BATCH_WIRE_BYTES) {
    res.permanent_reject = true;
    res.peer_penalty = 20;
    res.abi_rc = 1;
    res.verdict = "OversizedBatch";
    return res;
  }

  res.batch_id = tx::ComputeBatchId(raw_bytes);
  tx::ReleaseBatch parsed;
  if (!tx::DeserializeUnplaced(raw_bytes, parsed)) {
    res.permanent_reject = true;
    res.peer_penalty = 20;
    res.abi_rc = 1;
    res.verdict = "Malformed";
    return res;
  }

  res.b_cnt = static_cast<uint32_t>(parsed.records.size());
  res.chain_id = parsed.records[0].chain_id;

  res.stage = "phase_a";
  for (const auto& rec : parsed.records) {
    if (rec.chain_id != res.chain_id) {
      res.permanent_reject = true;
      res.peer_penalty = 20;
      res.abi_rc = 1;
      res.verdict = "MixedChainId";
      return res;
    }
  }

  if (!CheckParamWordsSelfCert(res.chain_id, parsed.witness.params)) {
    res.permanent_reject = true;
    res.peer_penalty = 20;
    res.abi_rc = 3;
    res.verdict = "ParamSelfCertFailed";
    return res;
  }

  std::set<tx::Word> seen_nfs;
  unsigned __int128 sum_gross_128 = 0;
  for (const auto& rec : parsed.records) {
    if (rec.gross > static_cast<uint64_t>(std::numeric_limits<uint32_t>::max())) {
      res.permanent_reject = true;
      res.peer_penalty = 20;
      res.abi_rc = 6;
      res.verdict = "AmountRange";
      return res;
    }
    if (rec.gross > static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS)) {
      res.permanent_reject = true;
      res.peer_penalty = 20;
      res.abi_rc = 9;
      res.verdict = "AmountLimitExceeded";
      return res;
    }
    if (!seen_nfs.insert(rec.nf).second) {
      res.permanent_reject = true;
      res.peer_penalty = 20;
      res.abi_rc = 1;
      res.verdict = "DuplicateNullifierInBatch";
      return res;
    }
    sum_gross_128 += static_cast<unsigned __int128>(rec.gross);
  }
  const uint64_t total_gross = static_cast<uint64_t>(sum_gross_128);
  res.total_gross = total_gross;

  const uint64_t min_fee = MinReleaseBatchFee();

  bool env_ok = false;
  bool passed_phase_a = false;
  if (m_env.with_tip_lock) {
    env_ok = m_env.with_tip_lock(
        [&](const uint256& tip_hash, uint64_t tip_height, const chainstate::BridgeState& bridge, ReleaseMempool& pool) {
          const uint64_t next_height = tip_height + 1;
          res.tip_hash = tip_hash;
          res.height = next_height;

          if (!dry_run && pool.Contains(res.batch_id)) {
            const auto existing = pool.GetEntry(res.batch_id);
            res.accepted = true;
            res.already_in_pool = true;
            res.stage = "admitted";
            res.verdict = "AlreadyInPool";
            if (existing)
              res.total_fee = existing->total_fee;
            return;
          }

          if (next_height <= static_cast<uint64_t>(specie::consensus::AGG_LAG)) {
            res.tip_reject = true;
            res.verdict = "ReleaseAtRampHeight";
            return;
          }
          if (!bridge.IsRegistered(res.chain_id)) {
            res.tip_reject = true;
            res.verdict = "NotRegistered";
            return;
          }
          const auto rw = bridge.RegWordsFor(res.chain_id);
          const auto anc = bridge.AnchorFor(res.chain_id);
          if (!rw || !anc) {
            res.local_fault = true;
            res.abi_rc = -1;
            res.verdict = "LocalRegistrationMetadataMissing";
            return;
          }
          if (parsed.witness.params[tx::pw::BURN_CONTRACT] != rw->burn_contract ||
              parsed.witness.params[tx::pw::RELEASE_VK_COMMIT] != rw->vk_commit) {
            res.tip_reject = true;
            res.abi_rc = 3;
            res.verdict = "ParamMismatch";
            return;
          }

          uint64_t total_fee = 0;
          if (dry_run)
            res.items.reserve(parsed.records.size());
          for (const auto& rec : parsed.records) {
            tx::BlockRelease tmp{};
            tmp.chain_id = rec.chain_id;
            tmp.gross = rec.gross;
            tmp.dest = rec.dest;
            tmp.nf = rec.nf;
            specie::consensus::ReleaseEffect eff{};
            const auto gate = specie::consensus::CheckRelease(tmp, next_height, eff);
            if (gate != specie::consensus::ReleaseGateError::Ok) {
              if (gate == specie::consensus::ReleaseGateError::BelowFee) {
                res.tip_reject = true;
                res.abi_rc = 7;
                res.verdict = "BelowFloor";
              } else if (gate == specie::consensus::ReleaseGateError::AmountRange) {
                res.permanent_reject = true;
                res.peer_penalty = 20;
                res.abi_rc = 6;
                res.verdict = "AmountRange";
              } else {
                res.permanent_reject = true;
                res.peer_penalty = 20;
                res.abi_rc = 9;
                res.verdict = "AmountLimitExceeded";
              }
              return;
            }
            total_fee += eff.fee;
            if (dry_run) {
              res.items.push_back({rec.gross, eff.fee, eff.net, rec.dest, rec.nf});
            }
          }
          res.total_fee = total_fee;

          for (const auto& rec : parsed.records) {
            if (bridge.IsNullifierSpent(res.chain_id, rec.nf)) {
              res.tip_reject = true;
              res.verdict = "ReplayedNullifier";
              return;
            }
          }
          if (sum_gross_128 > static_cast<unsigned __int128>(bridge.Balance(res.chain_id))) {
            res.tip_reject = true;
            res.verdict = "ReserveUnderflow";
            return;
          }

          if (!dry_run) {
            const auto headroom = pool.CheckHeadroom(parsed, total_fee, min_fee);
            if (headroom != ReleasePoolInsertResult::Admitted) {
              res.tip_reject = true;
              if (headroom == ReleasePoolInsertResult::FeeTooLow) {
                res.verdict = "FeeTooLow";
              } else if (headroom == ReleasePoolInsertResult::ConflictLowerFee) {
                res.verdict = "ConflictLowerFee";
              } else {
                res.verdict = "PoolFull";
              }
              return;
            }
          }

          out_job.batch_id = res.batch_id;
          out_job.raw_bytes.assign(raw_bytes.begin(), raw_bytes.end());
          out_job.batch = std::move(parsed);
          out_job.chain_id = res.chain_id;
          out_job.total_gross = total_gross;
          out_job.total_fee = total_fee;
          out_job.snap_tip_hash = tip_hash;
          out_job.snap_tip_height = tip_height;
          out_job.reg_words = *rw;
          out_job.live_anchor = *anc;
          passed_phase_a = true;
        });
  }

  if (!env_ok) {
    res.local_fault = true;
    res.abi_rc = -1;
    res.verdict = "NodeNotReady";
    return res;
  }

  if (passed_phase_a) {
    res.accepted = true;
    res.verdict = "PhaseAOk";
  }
  return res;
}

int32_t ReleaseAdmission::RunPhaseB(consensus::fold::ReleaseVerifier& verifier,
                                    uint32_t network_id,
                                    uint64_t next_height,
                                    const tx::ReleaseBatch& batch,
                                    const chainstate::BridgeState::RegWords& reg_words,
                                    const tx::Word& live_anchor) {
  const auto abi_releases = tx::EncodeAbiReleases(batch.records);
  std::array<uint8_t, tx::pw::COUNT * 48> params{};
  for (std::size_t k = 0; k < tx::pw::COUNT; ++k) {
    std::memcpy(params.data() + k * 48, batch.witness.params[k].data(), 48);
  }
  return verifier.VerifyBatch(network_id,
                              next_height,
                              abi_releases,
                              batch.witness.proof,
                              batch.witness.vk,
                              params,
                              reg_words.vk_commit,
                              reg_words.burn_contract,
                              live_anchor);
}

bool ReleaseAdmission::SubmitFromP2p(std::span<const uint8_t> raw_bytes,
                                     int64_t peer_id,
                                     ReleaseAdmissionResult* phase_a_out) {
  const tx::BatchId id =
      (raw_bytes.size() <= tx::MAX_RELEASE_BATCH_WIRE_BYTES) ? tx::ComputeBatchId(raw_bytes) : tx::BatchId{};

  if (raw_bytes.size() <= tx::MAX_RELEASE_BATCH_WIRE_BYTES) {
    std::lock_guard<std::mutex> lk(m_mu);
    if (m_pending.count(id) != 0) {
      if (phase_a_out) {
        phase_a_out->batch_id = id;
        phase_a_out->stage = "cache";
        phase_a_out->verdict = "PendingVerify";
      }
      return false;
    }
    ReleaseAdmissionResult cached;
    if (m_perm_reject.Lookup(id, &cached) || m_tip_reject.Lookup(id, &cached)) {
      if (phase_a_out)
        *phase_a_out = cached;
      return false;
    }
  }

  PendingJob job;
  ReleaseAdmissionResult res = RunPhaseA(raw_bytes, false, job);
  if (!res.accepted || res.already_in_pool) {
    if (!res.already_in_pool && !res.local_fault && raw_bytes.size() <= tx::MAX_RELEASE_BATCH_WIRE_BYTES) {
      std::lock_guard<std::mutex> lk(m_mu);
      if (res.permanent_reject)
        m_perm_reject.Insert(res.batch_id, res);
      else if (res.tip_reject)
        m_tip_reject.Insert(res.batch_id, res);
    }
    if (res.peer_penalty > 0 && peer_id >= 0 && m_env.on_peer_penalty) {
      m_env.on_peer_penalty(peer_id, res.peer_penalty, res.verdict);
    }
    if (phase_a_out)
      *phase_a_out = res;
    return false;
  }

  job.source_peer_id = peer_id;
  job.is_p2p = true;

  bool enqueued = false;
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (m_running && !m_stop && m_pending.count(job.batch_id) == 0 && m_p2p_queue.size() < MAX_P2P_VERIFY_QUEUE) {
      m_pending.emplace(job.batch_id, std::vector<std::shared_ptr<RpcWaiter>>{});
      m_p2p_queue.push_back(std::move(job));
      m_cv.notify_one();
      enqueued = true;
    }
  }
  if (phase_a_out)
    *phase_a_out = res;
  return enqueued;
}

ReleaseAdmissionResult ReleaseAdmission::SubmitFromRpc(std::span<const uint8_t> raw_bytes,
                                                       std::chrono::milliseconds wait_timeout) {
  if (raw_bytes.size() > tx::MAX_RELEASE_BATCH_WIRE_BYTES) {
    ReleaseAdmissionResult r;
    r.permanent_reject = true;
    r.abi_rc = 1;
    r.stage = "decode";
    r.verdict = "OversizedBatch";
    return r;
  }

  const tx::BatchId id = tx::ComputeBatchId(raw_bytes);

  {
    std::optional<ReleaseAdmissionResult> dup;
    if (m_env.with_tip_lock) {
      m_env.with_tip_lock(
          [&](const uint256& tip_hash, uint64_t tip_height, const chainstate::BridgeState&, ReleaseMempool& pool) {
            if (const auto e = pool.GetEntry(id)) {
              ReleaseAdmissionResult r;
              r.accepted = true;
              r.already_in_pool = true;
              r.stage = "admitted";
              r.verdict = "AlreadyInPool";
              r.batch_id = e->batch_id;
              r.chain_id = e->chain_id;
              r.b_cnt = static_cast<uint32_t>(e->batch.records.size());
              r.total_gross = e->total_gross;
              r.total_fee = e->total_fee;
              r.tip_hash = tip_hash;
              r.height = tip_height + 1;
              dup = std::move(r);
            }
          });
    }
    if (dup)
      return *dup;
  }

  std::shared_ptr<RpcWaiter> attach_waiter;
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (auto it = m_pending.find(id); it != m_pending.end()) {
      attach_waiter = std::make_shared<RpcWaiter>();
      it->second.push_back(attach_waiter);
    } else {
      ReleaseAdmissionResult cached;
      if (m_perm_reject.Lookup(id, &cached) || m_tip_reject.Lookup(id, &cached)) {
        cached.stage = "cache";
        return cached;
      }
      if (m_rpc_queue.size() >= MAX_RPC_VERIFY_QUEUE) {
        ReleaseAdmissionResult full;
        full.local_fault = true;
        full.stage = "queue_full";
        full.verdict = "RpcVerifyQueueFull";
        full.batch_id = id;
        return full;
      }
    }
  }

  if (attach_waiter) {
    const auto inflight_wait = std::min(wait_timeout, std::chrono::milliseconds(RPC_INFLIGHT_WAIT_MS));
    std::unique_lock<std::mutex> wlk(attach_waiter->mu);
    if (attach_waiter->cv.wait_for(wlk, inflight_wait, [&]() { return attach_waiter->done; })) {
      return attach_waiter->result;
    }
    ReleaseAdmissionResult busy;
    busy.local_fault = true;
    busy.stage = "busy";
    busy.verdict = "PendingVerifyTimeout";
    busy.batch_id = id;
    return busy;
  }

  PendingJob job;
  ReleaseAdmissionResult res = RunPhaseA(raw_bytes, false, job);
  if (!res.accepted || res.already_in_pool) {
    if (!res.already_in_pool && !res.local_fault) {
      std::lock_guard<std::mutex> lk(m_mu);
      if (res.permanent_reject)
        m_perm_reject.Insert(res.batch_id, res);
      else if (res.tip_reject)
        m_tip_reject.Insert(res.batch_id, res);
    }
    return res;
  }

  job.source_peer_id = -1;
  job.is_p2p = false;

  auto waiter = std::make_shared<RpcWaiter>();
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (!m_running || m_stop) {
      ReleaseAdmissionResult stopped;
      stopped.local_fault = true;
      stopped.stage = "shutdown";
      stopped.verdict = "AdmissionWorkerNotRunning";
      stopped.batch_id = id;
      return stopped;
    }
    if (auto it = m_pending.find(id); it != m_pending.end()) {
      it->second.push_back(waiter);
    } else {
      if (m_rpc_queue.size() >= MAX_RPC_VERIFY_QUEUE) {
        ReleaseAdmissionResult full;
        full.local_fault = true;
        full.stage = "queue_full";
        full.verdict = "RpcVerifyQueueFull";
        full.batch_id = id;
        return full;
      }
      m_pending[id].push_back(waiter);
      m_rpc_queue.push_back(std::move(job));
      m_cv.notify_one();
    }
  }

  std::unique_lock<std::mutex> wlk(waiter->mu);
  if (waiter->cv.wait_for(wlk, wait_timeout, [&]() { return waiter->done; })) {
    return waiter->result;
  }
  ReleaseAdmissionResult busy;
  busy.local_fault = true;
  busy.stage = "busy";
  busy.verdict = "VerifyWaitTimeout";
  busy.batch_id = id;
  return busy;
}

bool ReleaseAdmission::SubmitFromReorg(const tx::ReleaseBatch& batch) {
  const auto raw = tx::SerializeUnplaced(batch);
  PendingJob job;
  const auto res = RunPhaseA(raw, false, job);
  if (!res.accepted || res.already_in_pool)
    return false;
  job.source_peer_id = -1;
  job.is_p2p = false;
  std::lock_guard<std::mutex> lk(m_mu);
  if (!m_running || m_stop || m_pending.count(job.batch_id) != 0)
    return false;
  if (m_rpc_queue.size() < MAX_RPC_VERIFY_QUEUE) {
    m_pending.emplace(job.batch_id, std::vector<std::shared_ptr<RpcWaiter>>{});
    m_rpc_queue.push_back(std::move(job));
    m_cv.notify_one();
    return true;
  }
  if (m_p2p_queue.size() < MAX_P2P_VERIFY_QUEUE) {
    m_pending.emplace(job.batch_id, std::vector<std::shared_ptr<RpcWaiter>>{});
    m_p2p_queue.push_back(std::move(job));
    m_cv.notify_one();
    return true;
  }
  return false;
}

ReleaseAdmissionResult ReleaseAdmission::DryRunVerify(std::span<const uint8_t> raw_bytes) const {
  PendingJob job;
  ReleaseAdmissionResult res = RunPhaseA(raw_bytes, true, job);
  if (!res.accepted)
    return res;

  auto* verifier = m_env.get_verifier ? m_env.get_verifier() : nullptr;
  if (!verifier) {
    res.accepted = false;
    res.local_fault = true;
    res.abi_rc = consensus::fold::RELEASE_VERIFIER_UNAVAILABLE;
    res.stage = "phase_b";
    res.verdict = "VerifierUnavailable";
    return res;
  }

  const int32_t rc =
      RunPhaseB(*verifier, m_env.network_id, job.snap_tip_height + 1, job.batch, job.reg_words, job.live_anchor);
  res.abi_rc = rc;
  if (rc == 0) {
    res.accepted = true;
    res.stage = "phase_b";
    res.verdict = "Foldable";
  } else if (rc < 0) {
    res.accepted = false;
    res.local_fault = true;
    res.stage = "phase_b";
    res.verdict = AbiVerdictName(rc);
  } else {
    res.accepted = false;
    res.stage = "phase_b";
    res.verdict = AbiVerdictName(rc);
    res.tip_reject = (rc == 3 || rc == 5 || rc == 7);
    res.permanent_reject = !res.tip_reject;
  }
  return res;
}

void ReleaseAdmission::WorkerLoop() {
  for (;;) {
    PendingJob job;
    {
      std::unique_lock<std::mutex> lk(m_mu);
      m_cv.wait(lk, [&]() { return m_stop || !m_rpc_queue.empty() || !m_p2p_queue.empty(); });
      if (m_stop && m_rpc_queue.empty() && m_p2p_queue.empty())
        return;
      if (!m_rpc_queue.empty()) {
        job = std::move(m_rpc_queue.front());
        m_rpc_queue.pop_front();
      } else {
        job = std::move(m_p2p_queue.front());
        m_p2p_queue.pop_front();
      }
    }
    ProcessJob(std::move(job));
  }
}

void ReleaseAdmission::CompleteWaitersLocked(const tx::BatchId& id, const ReleaseAdmissionResult& res) {
  const auto it = m_pending.find(id);
  if (it == m_pending.end())
    return;
  auto waiters = std::move(it->second);
  m_pending.erase(it);
  for (auto& w : waiters) {
    std::lock_guard<std::mutex> wlk(w->mu);
    if (!w->done) {
      w->done = true;
      w->result = res;
      w->cv.notify_all();
    }
  }
}

void ReleaseAdmission::ProcessJob(PendingJob job) {
  ReleaseAdmissionResult res;
  res.batch_id = job.batch_id;
  res.chain_id = job.chain_id;
  res.b_cnt = static_cast<uint32_t>(job.batch.records.size());
  res.total_gross = job.total_gross;
  res.total_fee = job.total_fee;
  res.tip_hash = job.snap_tip_hash;
  res.height = job.snap_tip_height + 1;

  auto* verifier = m_env.get_verifier ? m_env.get_verifier() : nullptr;
  if (!verifier) {
    res.local_fault = true;
    res.abi_rc = consensus::fold::RELEASE_VERIFIER_UNAVAILABLE;
    res.stage = "phase_b";
    res.verdict = "VerifierUnavailable";
    {
      std::lock_guard<std::mutex> lk(m_mu);
      CompleteWaitersLocked(job.batch_id, res);
    }
    if (job.is_p2p && m_env.on_p2p_finished)
      m_env.on_p2p_finished(job.batch_id, false);
    return;
  }

  int32_t rc =
      RunPhaseB(*verifier, m_env.network_id, job.snap_tip_height + 1, job.batch, job.reg_words, job.live_anchor);

  bool retried_anchor = false;
  bool newly_admitted = false;
  int penalty_to_apply = 0;
  std::string penalty_reason;

  for (;;) {
    res.abi_rc = rc;
    if (rc < 0) {
      res.local_fault = true;
      res.stage = "phase_b";
      res.verdict = AbiVerdictName(rc);
      break;
    }

    const uint64_t min_fee = MinReleaseBatchFee();
    const int64_t now_ts = m_env.now_unix ? m_env.now_unix() : 0;

    bool need_anchor_reverify = false;
    uint64_t reverify_height = 0;
    tx::Word reverify_anchor{};
    chainstate::BridgeState::RegWords reverify_rw{};
    uint256 reverify_tip_hash{};
    uint64_t reverify_tip_height = 0;

    const bool lock_ok = m_env.with_tip_lock && m_env.with_tip_lock([&](const uint256& cur_tip_hash,
                                                                        uint64_t cur_tip_height,
                                                                        const chainstate::BridgeState& bridge,
                                                                        ReleaseMempool& pool) {
      const bool stale_tip = (cur_tip_hash != job.snap_tip_hash);
      res.tip_hash = cur_tip_hash;
      res.height = cur_tip_height + 1;

      if (rc > 0) {
        res.stage = "phase_b";
        res.verdict = AbiVerdictName(rc);
        if (stale_tip) {
          res.permanent_reject = false;
          res.tip_reject = false;
          res.peer_penalty = 0;
          return;
        }
        if (rc == 3 || rc == 5 || rc == 7) {
          res.tip_reject = true;
          res.peer_penalty = 0;
        } else {
          res.permanent_reject = true;
          res.peer_penalty = (rc == 4) ? 50 : 20;
        }
        return;
      }

      if (const auto existing = pool.GetEntry(job.batch_id)) {
        res.accepted = true;
        res.already_in_pool = true;
        res.total_fee = existing->total_fee;
        res.stage = "admitted";
        res.verdict = "AlreadyInPool";
        return;
      }

      const uint64_t next_h = cur_tip_height + 1;
      if (next_h <= static_cast<uint64_t>(specie::consensus::AGG_LAG)) {
        res.tip_reject = true;
        res.stage = "phase_c";
        res.verdict = "ReleaseAtRampHeight";
        return;
      }
      if (!bridge.IsRegistered(job.chain_id)) {
        res.tip_reject = true;
        res.stage = "phase_c";
        res.verdict = "NotRegistered";
        return;
      }
      const auto cur_rw = bridge.RegWordsFor(job.chain_id);
      const auto cur_anc = bridge.AnchorFor(job.chain_id);
      if (!cur_rw || !cur_anc) {
        res.local_fault = true;
        res.stage = "phase_c";
        res.verdict = "LocalRegistrationMetadataMissing";
        return;
      }
      if (!(*cur_rw == job.reg_words)) {
        res.tip_reject = true;
        res.stage = "phase_c";
        res.verdict = "RegWordsChanged";
        return;
      }
      if (!(*cur_anc == job.live_anchor)) {
        if (!retried_anchor) {
          need_anchor_reverify = true;
          reverify_height = next_h;
          reverify_anchor = *cur_anc;
          reverify_rw = *cur_rw;
          reverify_tip_hash = cur_tip_hash;
          reverify_tip_height = cur_tip_height;
          return;
        }
        res.tip_reject = true;
        res.stage = "phase_c";
        res.verdict = "AnchorChanged";
        return;
      }

      uint64_t cur_total_fee = 0;
      for (const auto& rec : job.batch.records) {
        if (bridge.IsNullifierSpent(job.chain_id, rec.nf)) {
          res.tip_reject = true;
          res.stage = "phase_c";
          res.verdict = "ReplayedNullifier";
          return;
        }
        tx::BlockRelease tmp{};
        tmp.chain_id = rec.chain_id;
        tmp.gross = rec.gross;
        tmp.dest = rec.dest;
        tmp.nf = rec.nf;
        specie::consensus::ReleaseEffect eff{};
        if (specie::consensus::CheckRelease(tmp, next_h, eff) != specie::consensus::ReleaseGateError::Ok) {
          res.tip_reject = true;
          res.abi_rc = 7;
          res.stage = "phase_c";
          res.verdict = "BelowFloor";
          return;
        }
        cur_total_fee += eff.fee;
      }
      if (job.total_gross > bridge.Balance(job.chain_id)) {
        res.tip_reject = true;
        res.stage = "phase_c";
        res.verdict = "ReserveUnderflow";
        return;
      }
      res.total_fee = cur_total_fee;

      ReleaseMempoolEntry entry;
      entry.batch_id = job.batch_id;
      entry.raw_bytes = job.raw_bytes;
      entry.batch = job.batch;
      entry.chain_id = job.chain_id;
      entry.total_gross = job.total_gross;
      entry.total_fee = cur_total_fee;
      entry.reg_words = *cur_rw;
      entry.anchor = *cur_anc;
      entry.admission_tip_hash = cur_tip_hash;
      entry.admission_time = now_ts;

      const auto ins = pool.InsertAtomic(std::move(entry), min_fee);
      if (ins == ReleasePoolInsertResult::Admitted) {
        res.accepted = true;
        res.already_in_pool = false;
        res.stage = "admitted";
        res.verdict = "Admitted";
        newly_admitted = true;
      } else if (ins == ReleasePoolInsertResult::Duplicate) {
        res.accepted = true;
        res.already_in_pool = true;
        res.stage = "admitted";
        res.verdict = "AlreadyInPool";
      } else {
        res.tip_reject = true;
        res.stage = "phase_c";
        if (ins == ReleasePoolInsertResult::FeeTooLow)
          res.verdict = "FeeTooLow";
        else if (ins == ReleasePoolInsertResult::ConflictLowerFee)
          res.verdict = "ConflictLowerFee";
        else
          res.verdict = "PoolFull";
      }
    });

    if (!lock_ok) {
      res.local_fault = true;
      res.stage = "phase_c";
      res.verdict = "NodeNotReady";
      break;
    }

    if (need_anchor_reverify) {
      retried_anchor = true;
      job.live_anchor = reverify_anchor;
      job.reg_words = reverify_rw;
      job.snap_tip_hash = reverify_tip_hash;
      job.snap_tip_height = reverify_tip_height;
      rc = RunPhaseB(*verifier, m_env.network_id, reverify_height, job.batch, job.reg_words, job.live_anchor);
      continue;
    }

    if (res.peer_penalty > 0) {
      penalty_to_apply = res.peer_penalty;
      penalty_reason = res.verdict;
    }
    break;
  }

  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (!res.accepted && !res.local_fault) {
      if (res.permanent_reject) {
        m_perm_reject.Insert(job.batch_id, res);
      } else if (res.tip_reject) {
        m_tip_reject.Insert(job.batch_id, res);
      }
    }
    CompleteWaitersLocked(job.batch_id, res);
  }

  if (newly_admitted && m_env.on_admitted) {
    m_env.on_admitted(job.batch_id, job.source_peer_id);
  }
  if (penalty_to_apply > 0 && job.source_peer_id >= 0 && m_env.on_peer_penalty) {
    m_env.on_peer_penalty(job.source_peer_id, penalty_to_apply, penalty_reason);
  }
  if (job.is_p2p && m_env.on_p2p_finished) {
    m_env.on_p2p_finished(job.batch_id, newly_admitted);
  }
}

}
