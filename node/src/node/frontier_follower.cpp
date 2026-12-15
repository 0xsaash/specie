// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of FrontierFollower: a durable trailing CoinState plus the FrontierState
// reconcile logic behind a thread-safe drive/serve API.
//
// The follower persists a checkpoint (height and top-block hash) next to its coin state, so a restart
// resumes at the block the engine actually landed on; the hash lets a later reorg revert from the
// durable journal. leveldb (via CoinState) is confined to this file; the header only forward-declares.

#include <node/frontier_follower.hpp>

#include <ledger/coin_state.hpp>
#include <util/fs_helpers.h>

#include <utility>

#include <cstdio>
#include <fstream>
#include <string>

#include <system_error>
namespace specie::node {

namespace {
std::filesystem::path HeightPath(const std::filesystem::path& statedir) {
  return statedir / "frontier_height";
}

int64_t ReadCheckpoint(const std::filesystem::path& statedir, uint256& hash_out) {
  hash_out = uint256();
  std::ifstream f(HeightPath(statedir));
  if (!f)
    return 0;
  int64_t h = 0;
  if (!(f >> h) || h < 0)
    return 0;
  std::string hex;
  if (f >> hex) {
    if (auto p = uint256::FromHex(hex))
      hash_out = *p;
  }
  return h;
}

void WriteCheckpoint(const std::filesystem::path& statedir, int64_t h, const uint256& hash) {
  const std::filesystem::path path = HeightPath(statedir);
  const std::string tmp = path.string() + ".tmp";
  {
    std::ofstream f(tmp, std::ios::trunc);
    if (!f)
      return;
    f << h << " " << hash.GetHex() << "\n";
    f.flush();
    if (!f) {
      f.close();
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
  }
  {
    FILE* fp = std::fopen(tmp.c_str(), "rb");
    if (!fp) {
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
    if (!FileCommit(fp)) {
      std::fclose(fp);
      std::error_code ig;
      std::filesystem::remove(tmp, ig);
      return;
    }
    std::fclose(fp);
  }
  std::error_code ec;
  std::filesystem::rename(tmp, path, ec);
  if (ec) {
    std::error_code ig;
    std::filesystem::remove(tmp, ig);
    return;
  }
  DirectoryCommit(statedir);
}
}

FrontierFollower::FrontierFollower(std::filesystem::path statedir,
                                   int64_t lag,
                                   ChainReads reads,
                                   leveldb::Env* testing_env)
    : m_statedir(std::move(statedir)), m_lag(lag), m_testing_env(testing_env) {
  m_adapter.r = std::move(reads);
  uint256 restored_hash;
  const int64_t restored = ReadCheckpoint(m_statedir, restored_hash);
  m_trailing = OpenTrailing();
  const std::filesystem::path dir = m_statedir;
  m_state = std::make_unique<FrontierState>(*m_trailing,
                                            m_adapter,
                                            m_adapter,
                                            lag,
                                            restored,
                                            restored_hash,
                                            [dir](int64_t h, const uint256& hash) { WriteCheckpoint(dir, h, hash); });
  if (m_trailing->FailedOpen()) {
    std::fprintf(stderr,
                 "FrontierFollower: trailing engine FAILED TO OPEN at %s — follower unavailable "
                 "(getfrontierinfo reports healthy:false). Rebuild: delete the frontier state dir and resync.\n",
                 m_statedir.string().c_str());
    m_unavailable = true;
  }
}

FrontierFollower::~FrontierFollower() = default;

std::unique_ptr<specie::ledger::CoinState> FrontierFollower::OpenTrailing() {
  if (m_testing_env)
    return std::make_unique<specie::ledger::CoinState>(m_statedir,
                                                       static_cast<int>(specie::consensus::TREE_DEPTH),
                                                       m_testing_env);
  return std::make_unique<specie::ledger::CoinState>(m_statedir);
}

void FrontierFollower::Rebuild() {
  m_state.reset();
  m_trailing.reset();
  std::error_code ec;
  std::filesystem::remove_all(m_statedir, ec);
  m_trailing = OpenTrailing();
  const std::filesystem::path dir = m_statedir;
  m_state = std::make_unique<FrontierState>(*m_trailing,
                                            m_adapter,
                                            m_adapter,
                                            m_lag,
                                            0,
                                            uint256(),
                                            [dir](int64_t h, const uint256& hash) { WriteCheckpoint(dir, h, hash); });
  m_state->OnTipAdvanced();
}

// A storage fault that surfaces as a throw latches the follower unavailable; it never escapes
// into the main-chain path that drives it.
void FrontierFollower::DriveGuarded(const std::function<void()>& step) {
  if (m_unavailable)
    return;
  try {
    step();
    if (m_state->NeedsRebuild()) {
      Rebuild();
      if (m_trailing->FailedOpen())
        m_unavailable = true;
    }
  } catch (const std::exception& e) {
    std::fprintf(stderr,
                 "FrontierFollower: drive threw (%s) — latching unavailable; the follower stops serving "
                 "but the main-chain path continues.\n",
                 e.what());
    m_unavailable = true;
  } catch (...) {
    std::fprintf(stderr, "FrontierFollower: drive threw (unknown) — latching unavailable.\n");
    m_unavailable = true;
  }
}

void FrontierFollower::OnConnect() {
  std::lock_guard<std::mutex> lk(m_mtx);
  DriveGuarded([this] { m_state->OnTipAdvanced(); });
}

void FrontierFollower::OnReorg(int64_t fork_height) {
  std::lock_guard<std::mutex> lk(m_mtx);
  DriveGuarded([this, fork_height] {
    m_state->OnReorg(fork_height);
    m_state->OnTipAdvanced();
  });
}

bool FrontierFollower::Prove(const uint8_t* commitment48, MembershipProof& out) const {
  std::lock_guard<std::mutex> lk(m_mtx);
  if (m_unavailable || !m_state)
    return false;
  try {
    return m_state->Prove(commitment48, out);
  } catch (const std::exception&) {
    m_unavailable = true;
    return false;
  }
}

FrontierFollower::ProofOutcome FrontierFollower::ServeMembership(const uint8_t* commitment48,
                                                                 MembershipProof& out,
                                                                 int64_t& height_out) const {
  std::lock_guard<std::mutex> lk(m_mtx);
  if (m_unavailable || !m_state || m_state->State() != FrontierState::Health::Ok)
    return ProofOutcome::Stalled;
  height_out = m_state->Height();
  try {
    m_state->Prove(commitment48, out);
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FrontierFollower::ServeMembership: proof threw (%s) — reporting Stalled.\n", e.what());
    m_unavailable = true;
    return ProofOutcome::Stalled;
  }
  if (out.corrupt)
    return ProofOutcome::Corrupt;
  return ProofOutcome::Ok;
}

FrontierFollower::StatusSnapshot FrontierFollower::GetStatus() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  StatusSnapshot s;
  if (!m_state)
    return s;
  s.healthy = !m_unavailable && m_state->State() == FrontierState::Health::Ok;
  s.height = m_state->Height();
  s.blocked_at = m_state->BlockedAt();
  s.blocked_rounds = m_state->BlockedRounds();
  if (s.healthy) {
    try {
      s.root = m_trailing->Root();
      s.has_root = true;
    } catch (const std::exception& e) {
      std::fprintf(stderr,
                   "FrontierFollower::GetStatus: root read threw (%s) — reporting healthy:false, no root.\n",
                   e.what());
      m_unavailable = true;
      s.healthy = false;
      s.has_root = false;
    }
  }
  return s;
}

int64_t FrontierFollower::Height() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  return m_state ? m_state->Height() : 0;
}

int64_t FrontierFollower::BlockedAt() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  return m_state ? m_state->BlockedAt() : -1;
}
uint64_t FrontierFollower::BlockedRounds() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  return m_state ? m_state->BlockedRounds() : 0;
}
bool FrontierFollower::Healthy() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  return !m_unavailable && m_state && m_state->State() == FrontierState::Health::Ok;
}

Word FrontierFollower::Root() const {
  std::lock_guard<std::mutex> lk(m_mtx);
  return m_trailing->Root();
}

}
