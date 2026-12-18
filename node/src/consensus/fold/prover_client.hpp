// Copyright (c) 2026 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//
// ProverClient: the out-of-process aggregate prover seam (rule:aggproof). It spawns the
// `specie-proverd` daemon, which links the Rust prover exactly once and holds the fold-prover handle,
// and forwards prove, verify, version and status requests over a UNIX socket. The fold is stateless:
// the node supplies each witness bundle and the daemon holds no chain state. This translation unit
// links no fold code, so witness generation runs outside the node's address space and mining cannot
// disturb it. Verification goes over a separate `.verify` socket; a plain validator instead links
// the in-process verifier. The live producer drives this through `NodeFoldClient`.
#ifndef SPECIE_CONSENSUS_FOLD_PROVER_CLIENT_HPP
#define SPECIE_CONSENSUS_FOLD_PROVER_CLIENT_HPP

#include "consensus/fold/aggregate_verifier.hpp"

#include <atomic>
#include <chrono>
#include <cstdint>
#include <memory>
#include <mutex>
#include <span>
#include <string>
#include <vector>

namespace specie::consensus::fold {

// The daemon is unreachable, dropped mid-prove, timed out or shutting down; the caller logs and skips.
inline constexpr int32_t PRODUCER_UNAVAILABLE = -1;

// Opcode of the stateless, node-fed prove request.
inline constexpr uint8_t OP_PROVE_BUNDLE = 0x09;
// Opcode that asks the daemon for its fold protocol version.
inline constexpr uint8_t OP_PROTO_VERSION = 0x0A;
// Fold protocol version the node speaks; a daemon reporting any other version is refused.
inline constexpr uint32_t kFoldProtocolVersion = 3;

// Socket receive timeout for a single OP_PROVE_BUNDLE IPC call (seconds).
inline constexpr int kProveTimeoutSecs = 1800;

// Build the little-endian OP_PROVE_BUNDLE payload: lengths and bytes, then the load class.
inline std::vector<uint8_t> BuildProveBundleRequest(std::span<const uint8_t> prev_agg,
                                                    std::span<const uint8_t> header,
                                                    std::span<const uint8_t> body,
                                                    std::span<const uint8_t> bundle,
                                                    uint64_t load_class) {
  auto u32 = [](std::vector<uint8_t>& b, uint32_t v) {
    for (int i = 0; i < 4; ++i)
      b.push_back(uint8_t((v >> (8 * i)) & 0xff));
  };
  auto u64 = [](std::vector<uint8_t>& b, uint64_t v) {
    for (int i = 0; i < 8; ++i)
      b.push_back(uint8_t((v >> (8 * i)) & 0xff));
  };
  auto bytes = [](std::vector<uint8_t>& b, std::span<const uint8_t> s) { b.insert(b.end(), s.begin(), s.end()); };
  std::vector<uint8_t> p;
  p.push_back(OP_PROVE_BUNDLE);
  u32(p, uint32_t(prev_agg.size()));
  bytes(p, prev_agg);
  bytes(p, header);
  u32(p, uint32_t(body.size()));
  bytes(p, body);
  u32(p, uint32_t(bundle.size()));
  bytes(p, bundle);
  u64(p, load_class);
  return p;
}

// A connection to one `specie-proverd` process; requests are serialized under an internal mutex.
class ProverClient {
public:
  // Spawn the daemon and connect once it binds its socket; `ok()` is false on failure.
  ProverClient(uint32_t network_id, uint32_t fri_mode, uint32_t ring_depth);
  ~ProverClient();
  ProverClient(const ProverClient&) = delete;
  ProverClient& operator=(const ProverClient&) = delete;

  bool ok() const { return m_ok; }
  // The daemon's ring depth, fixed at spawn; callers decode witness bundles against it.
  uint32_t RingDepth() const { return m_ring_depth; }
  // A producer must not use a daemon it does not own: its state may be at another height or on an
  // invalidated branch, and folding onto it would produce an aggregate against stale state.
  // False when connected to an operator-managed daemon this client neither spawned nor manages.
  bool owns_daemon() const { return m_owns_daemon; }

  // The spawned daemon's pid, or -1; for diagnostics and tests only.
  long daemon_pid() const {
    std::lock_guard<std::mutex> lk(m_pid_mu);
    return m_pid;
  }

  // Interrupt any in-flight prove within seconds at node shutdown; idempotent, final.
  void BeginShutdown();

  // Stateful fold call kept only for the reconnect regression test; no production caller.
  int32_t Prove(std::span<const uint8_t> prev_agg,
                std::span<const uint8_t> header,
                std::span<const uint8_t> body,
                uint32_t load_class,
                std::span<const uint8_t> groot,
                std::span<const uint8_t> gid,
                std::vector<uint8_t>& out_agg);

  // Prove one block from a node-supplied bundle; returns the signed fold status code.
  int32_t ProveBundle(
      std::span<const uint8_t> prev_agg,
      std::span<const uint8_t> header,
      std::span<const uint8_t> body,
      std::span<const uint8_t> bundle,
      uint64_t load_class,
      std::vector<uint8_t>& out_agg,
      std::chrono::steady_clock::time_point recovery_deadline = std::chrono::steady_clock::time_point::max());
  // Query the daemon's fold protocol version; false if it is down or does not know the opcode.
  bool ProtoVersion(uint32_t& out_version);
  // True iff the daemon's protocol version matches; a producer must refuse to start otherwise.
  bool PreflightProtoVersion(uint32_t& got, uint32_t& want);
  // Verify an aggregate in the daemon with its baked verifying key.
  int32_t Verify(uint32_t rules_version,
                 std::span<const uint8_t> header,
                 uint64_t height,
                 std::span<const uint8_t> cum_work_be,
                 std::span<const uint8_t> groot,
                 std::span<const uint8_t> gid,
                 std::span<const uint8_t> agg);

  // True iff the daemon's baked VK digest matches the node's pinned fold VK (production FRI only).
  bool PreflightVkDigest(std::string& got_hex, std::string& want_hex);

private:
  bool Request(int fd,
               const std::vector<uint8_t>& payload,
               int32_t& rc,
               std::vector<uint8_t>* out_data,
               bool* timed_out = nullptr);
  bool RequestResilient(int& fd,
                        const std::string& path,
                        const std::vector<uint8_t>& payload,
                        int32_t& rc,
                        std::vector<uint8_t>* out_data,
                        bool retry_after_reconnect,
                        bool* timed_out = nullptr);
  void ConnectVerifySocket();
  bool CheckVerifyVk(int fd);
  bool WriteAll(int fd, const uint8_t* p, size_t n);
  bool ReadAll(int fd, uint8_t* p, size_t n, bool* timed_out = nullptr);

  long SpawnDaemonProcess();
  bool IsOwnedDaemonDead();
  void RestartOwnedDaemon(std::chrono::steady_clock::time_point recovery_deadline);

public:
  // Create a private 0700 directory with an unguessable name for the daemon's sockets.
  static std::string MakePrivateSockDir();

private:
  std::string m_sock_path;
  std::string m_sock_dir;
  int m_sock{-1};
  // Required, not an optimisation: ops on one connection run in order, so a shared socket would
  // queue a verify behind a prove of minutes. If it cannot be attached, `ok()` is false.
  int m_verify_sock{-1};
  std::mutex m_verify_mu;
  long m_pid{-1};
  long m_monitor_pid{-1};
  // Guards the daemon pid lifecycle. Deliberately not `m_mu`, which a prove holds throughout, so
  // shutdown can interrupt a prove; never held across a respawn's bake wait.
  mutable std::mutex m_pid_mu;
  uint32_t m_network_id{0};
  uint32_t m_fri_mode{0};
  uint32_t m_ring_depth{0};
  bool m_ok{false};
  bool m_owns_daemon{true};
  std::atomic<bool> m_shutting_down{false};
  std::mutex m_sock_teardown_mu;
  std::atomic<int> m_prove_ctr{0};
  std::mutex m_mu;
};

// Spawn a daemon client; check `ok()` before use.
std::shared_ptr<ProverClient> MakeProverDaemonClient(uint32_t network_id, uint32_t fri_mode, uint32_t ring_depth);

// A verifier that forwards every call to the daemon, so the node links no fold code.
std::unique_ptr<AggregateVerifier> MakeVerifierClient(std::shared_ptr<ProverClient> client);

// Bounded reap of a spawned daemon with SIGTERM then SIGKILL; -1 if still unreaped.
int reap_owned_daemon(long pid, int grace_secs, int sigterm_grace_secs);

#if defined(__APPLE__)
// macOS: block until the node process exits, then SIGKILL the daemon.
void WatchParentThenKillDaemon(pid_t watch_pid, pid_t kill_pid);
#endif

}

#endif
