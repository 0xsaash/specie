// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ProverClient implementation: spawns (or connects to) the specie-proverd daemon and talks to it
// over a framed UNIX-socket protocol. It links no fold code.
// Socket timeouts keep a hung daemon from wedging the node: verification, which runs under the
// main validation lock, has a tight bound, and proving, which runs off-lock, a generous one.

#include "consensus/fold/prover_client.hpp"
#include "consensus/fold/fold_vk.hpp"
#include "consensus/fold/proverd_profile.hpp"
#include "consensus/consensus_constants.h"

#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include <fcntl.h>
#include <poll.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#include <csignal>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#if defined(__APPLE__)
#include <sys/event.h>
#endif

#ifndef SPECIE_PROVERD_PATH
#define SPECIE_PROVERD_PATH ""
#endif
#ifndef SPECIE_PROVERD_PROFILES
#define SPECIE_PROVERD_PROFILES ""
#endif

namespace specie::consensus::fold {

namespace {
void put_u32(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back(uint8_t((v >> (8 * i)) & 0xff));
}
void put_u64(std::vector<uint8_t>& b, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    b.push_back(uint8_t((v >> (8 * i)) & 0xff));
}
void put_bytes(std::vector<uint8_t>& b, std::span<const uint8_t> s) {
  b.insert(b.end(), s.begin(), s.end());
}
uint32_t rd_u32(const uint8_t* p) {
  return uint32_t(p[0]) | uint32_t(p[1]) << 8 | uint32_t(p[2]) << 16 | uint32_t(p[3]) << 24;
}

// SPECIE_PROVERD names a binary outright. Otherwise, when the build compiled more than one CPU
// profile of the daemon, pick one for this CPU (proverd_profile.hpp); the choice is made and logged
// once per process.
const char* daemon_path() {
  if (const char* e = std::getenv("SPECIE_PROVERD"); e && *e)
    return e;
  const auto table = ParseProfileTable(SPECIE_PROVERD_PROFILES);
  if (table.empty())
    return SPECIE_PROVERD_PATH;
  static const std::string chosen = [&] {
    const char* req = std::getenv("SPECIE_PROVERD_PROFILE");
    const ProfileChoice c = ChooseProfile(DetectCpu(), table, req ? req : "");
    if (c.profile.empty())
      std::fprintf(stderr, "ProverClient: no specie-proverd to run: %s\n", c.why.c_str());
    else
      std::fprintf(stderr,
                   "ProverClient: specie-proverd profile %s (%s): %s\n",
                   c.profile.c_str(),
                   c.why.c_str(),
                   c.path.c_str());
    return c.path;
  }();
  return chosen.c_str();
}
const char* daemon_socket() {
  if (const char* e = std::getenv("SPECIE_PROVERD_SOCKET"); e && *e)
    return e;
  return nullptr;
}

constexpr int kProveTimeoutMaxSecs = 3 * 3600;
constexpr int kVerifyTimeoutSecs = 60;
constexpr int kShutdownGraceSecs = 3;
constexpr int kSigtermGraceSecs = 2;

constexpr uint32_t kMaxResponseBytes = 1u << 20;

void set_socket_timeout(int fd, int secs, bool env_may_lengthen = false) {
  if (const char* e = std::getenv("SPECIE_PROVERD_TIMEOUT_SECS"); e && *e) {
    const int v = std::atoi(e);
    if (v > 0 && (v < secs || env_may_lengthen))
      secs = (v > kProveTimeoutMaxSecs) ? kProveTimeoutMaxSecs : v;
  }
  struct timeval tv{};
  tv.tv_sec = secs;
  tv.tv_usec = 0;
  ::setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
  ::setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
}

std::chrono::steady_clock::time_point sock_deadline(int fd, int optname) {
  struct timeval tv{};
  socklen_t tl = sizeof tv;
  if (::getsockopt(fd, SOL_SOCKET, optname, &tv, &tl) != 0 || (tv.tv_sec == 0 && tv.tv_usec == 0))
    return std::chrono::steady_clock::time_point::max();
  return std::chrono::steady_clock::now() + std::chrono::seconds(tv.tv_sec) + std::chrono::microseconds(tv.tv_usec);
}

constexpr int kConnectTimeoutMs = 2000;

int connect_unix(const char* path, int timeout_secs, bool env_may_lengthen = false) {
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(kConnectTimeoutMs);
  for (;;) {
    const int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0)
      return -1;
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::strncpy(addr.sun_path, path, sizeof addr.sun_path - 1);
    const int fl = ::fcntl(fd, F_GETFL, 0);
    if (fl >= 0)
      ::fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    auto finish = [&](int f) {
      if (fl >= 0)
        ::fcntl(f, F_SETFL, fl);
      set_socket_timeout(f, timeout_secs, env_may_lengthen);
      return f;
    };
    if (::connect(fd, reinterpret_cast<sockaddr*>(&addr), sizeof addr) == 0)
      return finish(fd);
    const int e = errno;
    if (e == EINPROGRESS) {
      const long ms =
          std::chrono::duration_cast<std::chrono::milliseconds>(deadline - std::chrono::steady_clock::now()).count();
      struct pollfd pfd{};
      pfd.fd = fd;
      pfd.events = POLLOUT;
      if (ms > 0 && ::poll(&pfd, 1, int(ms)) > 0) {
        int soerr = 0;
        socklen_t sl = sizeof soerr;
        if (::getsockopt(fd, SOL_SOCKET, SO_ERROR, &soerr, &sl) == 0 && soerr == 0)
          return finish(fd);
      }
      ::close(fd);
      return -1;
    }
    ::close(fd);
    if (e == EAGAIN && std::chrono::steady_clock::now() < deadline) {
      ::usleep(5000);
      continue;
    }
    return -1;
  }
}
}

std::string ProverClient::MakePrivateSockDir() {
  const char* base = std::getenv("XDG_RUNTIME_DIR");
  std::string tmpl = (base && *base ? std::string(base) : std::string("/tmp")) + "/specie-proverd-XXXXXX";
  std::vector<char> buf(tmpl.begin(), tmpl.end());
  buf.push_back('\0');
  if (!::mkdtemp(buf.data())) {
    std::perror("ProverClient mkdtemp");
    return {};
  }
  return std::string(buf.data());
}

ProverClient::ProverClient(uint32_t network_id, uint32_t fri_mode, uint32_t ring_depth) {
  m_ring_depth = ring_depth;
  m_network_id = network_id;
  m_fri_mode = fri_mode;
  if (const char* sock = daemon_socket()) {
    m_owns_daemon = false;
    m_sock_path = sock;
    const int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) {
      std::perror("ProverClient socket");
      return;
    }
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::strncpy(addr.sun_path, m_sock_path.c_str(), sizeof addr.sun_path - 1);
    if (::connect(fd, reinterpret_cast<sockaddr*>(&addr), sizeof addr) != 0) {
      std::fprintf(stderr,
                   "ProverClient: specie-proverd not reachable at %s: %s\n",
                   m_sock_path.c_str(),
                   std::strerror(errno));
      ::close(fd);
      return;
    }
    set_socket_timeout(fd, kProveTimeoutSecs, true);
    m_sock = fd;
    m_ok = true;
    ConnectVerifySocket();
    return;
  }

  if (const char* path = daemon_path(); !path || !*path) {
    std::fprintf(
        stderr,
        "ProverClient: no specie-proverd path (SPECIE_PROVERD, SPECIE_PROVERD_PROFILE or the build's profiles)\n");
    return;
  }

  m_sock_dir = MakePrivateSockDir();
  if (m_sock_dir.empty()) {
    std::fprintf(stderr, "ProverClient: could not create a private socket dir\n");
    return;
  }
  m_sock_path = m_sock_dir + "/s.sock";

  if (SpawnDaemonProcess() < 0)
    return;

  const auto bake_deadline = std::chrono::steady_clock::now() + std::chrono::hours(3);
  while (std::chrono::steady_clock::now() < bake_deadline) {
    int st = 0;
    if (waitpid(static_cast<pid_t>(m_pid), &st, WNOHANG) == static_cast<pid_t>(m_pid)) {
      std::fprintf(stderr, "ProverClient: specie-proverd exited during bake\n");
      m_pid = -1;
      return;
    }
    const int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) {
      std::perror("ProverClient socket");
      return;
    }
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::strncpy(addr.sun_path, m_sock_path.c_str(), sizeof addr.sun_path - 1);
    if (::connect(fd, reinterpret_cast<sockaddr*>(&addr), sizeof addr) == 0) {
      set_socket_timeout(fd, kProveTimeoutSecs, true);
      m_sock = fd;
      break;
    }
    ::close(fd);
    ::usleep(500000);
  }
  if (m_sock < 0) {
    std::fprintf(stderr, "ProverClient: specie-proverd never bound %s\n", m_sock_path.c_str());
    return;
  }
  m_ok = true;
  ConnectVerifySocket();
}

long ProverClient::SpawnDaemonProcess() {
  const char* path = daemon_path();
  if (!path || !*path) {
    std::fprintf(
        stderr,
        "ProverClient: no specie-proverd path (SPECIE_PROVERD, SPECIE_PROVERD_PROFILE or the build's profiles)\n");
    return -1;
  }

  const pid_t parent_before_fork = ::getpid();
  const pid_t pid = fork();
  if (pid < 0) {
    std::perror("ProverClient fork");
    return -1;
  }
  if (pid == 0) {
#ifdef __linux__
    ::prctl(PR_SET_PDEATHSIG, SIGKILL);
    if (::getppid() != parent_before_fork)
      _exit(127);
#endif
    char net[16], fri[16], depth[16];
    std::snprintf(net, sizeof net, "%u", m_network_id);
    std::snprintf(fri, sizeof fri, "%u", m_fri_mode);
    std::snprintf(depth, sizeof depth, "%u", m_ring_depth);
    execl(path, path, m_sock_path.c_str(), net, fri, depth, static_cast<char*>(nullptr));
    std::fprintf(stderr, "ProverClient: execl(%s) failed: %s\n", path, std::strerror(errno));
    _exit(127);
  }
  m_pid = pid;

#if defined(__APPLE__)
  const pid_t mon = ::fork();
  if (mon == 0) {
    if (::getppid() != parent_before_fork) {
      ::kill(pid, SIGKILL);
      _exit(0);
    }
    WatchParentThenKillDaemon(parent_before_fork, pid);
    _exit(0);
  }
  if (mon > 0)
    m_monitor_pid = mon;
  else
    std::perror("ProverClient: macOS parent-death monitor fork");
#endif

  return pid;
}

bool ProverClient::IsOwnedDaemonDead() {
  if (!m_owns_daemon)
    return false;
  std::lock_guard<std::mutex> lk(m_pid_mu);
  if (m_shutting_down.load(std::memory_order_acquire))
    return false;
  if (m_pid <= 0)
    return true;
  int st = 0;
  const pid_t w = ::waitpid(static_cast<pid_t>(m_pid), &st, WNOHANG);
  if (w == static_cast<pid_t>(m_pid) || (w < 0 && errno == ECHILD)) {
    m_pid = -1;
    return true;
  }
  return false;
}

void ProverClient::RestartOwnedDaemon(std::chrono::steady_clock::time_point recovery_deadline) {
  if (!m_owns_daemon)
    return;

  {
    std::lock_guard<std::mutex> lk(m_pid_mu);
    if (m_shutting_down.load(std::memory_order_acquire))
      return;
    if (m_pid > 0) {
      reap_owned_daemon(m_pid, 0, kSigtermGraceSecs);
      m_pid = -1;
    }
#if defined(__APPLE__)
    if (m_monitor_pid > 0) {
      ::kill(static_cast<pid_t>(m_monitor_pid), SIGKILL);
      int mst = 0;
      ::waitpid(static_cast<pid_t>(m_monitor_pid), &mst, 0);
      m_monitor_pid = -1;
    }
#endif
    SpawnDaemonProcess();
    if (m_shutting_down.load(std::memory_order_acquire) && m_pid > 0) {
      reap_owned_daemon(m_pid, 0, kSigtermGraceSecs);
      m_pid = -1;
    }
    if (m_pid <= 0)
      return;
  }

  {
    std::lock_guard<std::mutex> lk(m_sock_teardown_mu);
    if (m_sock >= 0) {
      ::close(m_sock);
      m_sock = -1;
    }
  }

  const auto bake_cap = std::chrono::steady_clock::now() + std::chrono::hours(3);
  const auto bake_deadline = (recovery_deadline < bake_cap) ? recovery_deadline : bake_cap;
  while (std::chrono::steady_clock::now() < bake_deadline) {
    if (m_shutting_down.load(std::memory_order_acquire))
      return;
    {
      std::lock_guard<std::mutex> lk(m_pid_mu);
      if (m_shutting_down.load(std::memory_order_acquire) || m_pid <= 0)
        return;
      int st = 0;
      if (::waitpid(static_cast<pid_t>(m_pid), &st, WNOHANG) == static_cast<pid_t>(m_pid)) {
        m_pid = -1;
        return;
      }
    }
    const int fd = connect_unix(m_sock_path.c_str(), kProveTimeoutSecs, true);
    if (fd >= 0) {
      std::lock_guard<std::mutex> lk(m_sock_teardown_mu);
      if (m_shutting_down.load(std::memory_order_acquire)) {
        ::close(fd);
        return;
      }
      m_sock = fd;
      return;
    }
    ::usleep(250000);
  }
}

void ProverClient::ConnectVerifySocket() {
  const std::string vp = m_sock_path + ".verify";
  for (int i = 0; i < 20 && m_verify_sock < 0; ++i) {
    m_verify_sock = connect_unix(vp.c_str(), kVerifyTimeoutSecs);
    if (m_verify_sock < 0)
      ::usleep(100000);
  }
  if (m_verify_sock < 0) {
    std::fprintf(stderr,
                 "ProverClient: FATAL — no verify socket at %s. specie-proverd must serve a "
                 "dedicated verify connection; without it VERIFY serialises behind PROVE and the "
                 "node cannot serve blocks while producing.\n",
                 vp.c_str());
    m_ok = false;
  } else if (!CheckVerifyVk(m_verify_sock)) {
    std::fprintf(stderr,
                 "ProverClient: FATAL — the verify daemon's baked VK does not match the node's "
                 "pinned fold VK (ruleset %u, ring_depth %u). Refusing to verify aggregates "
                 "against an unpinned / wrong-circuit verifier.\n",
                 static_cast<unsigned>(specie::consensus::RULES_VERSION),
                 m_ring_depth);
    ::close(m_verify_sock);
    m_verify_sock = -1;
    m_ok = false;
  }
}

#if defined(__APPLE__)
void WatchParentThenKillDaemon(pid_t watch_pid, pid_t kill_pid) {
  const int kq = ::kqueue();
  struct kevent ev;
  EV_SET(&ev, watch_pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, nullptr);
  if (kq < 0 || ::kevent(kq, &ev, 1, nullptr, 0, nullptr) < 0) {
    ::kill(kill_pid, SIGKILL);
    return;
  }
  struct kevent out;
  ::kevent(kq, nullptr, 0, &out, 1, nullptr);
  ::kill(kill_pid, SIGKILL);
}
#endif

int reap_owned_daemon(long pid, int grace_secs, int sigterm_grace_secs) {
  if (pid <= 0)
    return -1;
  const pid_t p = static_cast<pid_t>(pid);
  int st = 0;
  auto reap_within = [&](std::chrono::milliseconds budget) -> bool {
    const auto deadline = std::chrono::steady_clock::now() + budget;
    for (;;) {
      const pid_t r = ::waitpid(p, &st, WNOHANG);
      if (r == p)
        return true;
      if (r < 0) {
        if (errno == EINTR)
          continue;
        return true;
      }
      if (std::chrono::steady_clock::now() >= deadline)
        return false;
      ::usleep(20000);
    }
  };
  if (reap_within(std::chrono::seconds(grace_secs)))
    return st;
  ::kill(p, SIGTERM);
  if (reap_within(std::chrono::seconds(sigterm_grace_secs)))
    return st;
  ::kill(p, SIGKILL);
  if (reap_within(std::chrono::seconds(sigterm_grace_secs)))
    return st;
  std::fprintf(stderr,
               "ProverClient: specie-proverd (pid %ld) did not exit after SIGKILL — leaving it to the OS\n",
               pid);
  return -1;
}

void ProverClient::BeginShutdown() {
  m_shutting_down.store(true, std::memory_order_release);
  if (m_owns_daemon) {
    std::lock_guard<std::mutex> lk(m_pid_mu);
    if (m_pid > 0) {
      reap_owned_daemon(m_pid, 0, kSigtermGraceSecs);
      m_pid = -1;
    }
  } else {
    std::lock_guard<std::mutex> lk(m_sock_teardown_mu);
    if (m_sock >= 0)
      ::shutdown(m_sock, SHUT_RDWR);
    if (m_verify_sock >= 0)
      ::shutdown(m_verify_sock, SHUT_RDWR);
  }
}

ProverClient::~ProverClient() {
  if (m_sock >= 0) {
    if (m_owns_daemon && !m_shutting_down.load(std::memory_order_acquire)) {
      set_socket_timeout(m_sock, kShutdownGraceSecs);
      std::vector<uint8_t> shutdown_op{0x04};
      int32_t rc = 0;
      Request(m_sock, shutdown_op, rc, nullptr);
    }
    ::close(m_sock);
  }
  if (m_verify_sock >= 0)
    ::close(m_verify_sock);
  if (m_owns_daemon) {
    std::lock_guard<std::mutex> lk(m_pid_mu);
    if (m_pid > 0)
      reap_owned_daemon(m_pid, kShutdownGraceSecs, kSigtermGraceSecs);
#if defined(__APPLE__)
    if (m_monitor_pid > 0) {
      ::kill(static_cast<pid_t>(m_monitor_pid), SIGKILL);
      int mst = 0;
      ::waitpid(static_cast<pid_t>(m_monitor_pid), &mst, 0);
    }
#endif
    if (!m_sock_path.empty()) {
      ::unlink(m_sock_path.c_str());
      ::unlink((m_sock_path + ".verify").c_str());
    }
    if (!m_sock_dir.empty())
      ::rmdir(m_sock_dir.c_str());
  }
}

bool ProverClient::WriteAll(int fd, const uint8_t* p, size_t n) {
  const auto deadline = sock_deadline(fd, SO_SNDTIMEO);
  while (n > 0) {
    if (std::chrono::steady_clock::now() >= deadline)
      return false;
    const ssize_t w = ::write(fd, p, n);
    if (w <= 0) {
      if (w < 0 && errno == EINTR)
        continue;
      return false;
    }
    p += w;
    n -= size_t(w);
  }
  return true;
}

bool ProverClient::ReadAll(int fd, uint8_t* p, size_t n, bool* timed_out) {
  const auto deadline = sock_deadline(fd, SO_RCVTIMEO);
  while (n > 0) {
    if (std::chrono::steady_clock::now() >= deadline) {
      if (timed_out)
        *timed_out = true;
      return false;
    }
    const ssize_t r = ::read(fd, p, n);
    if (r <= 0) {
      if (r < 0 && errno == EINTR)
        continue;
      if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && timed_out)
        *timed_out = true;
      return false;
    }
    p += r;
    n -= size_t(r);
  }
  return true;
}

bool ProverClient::Request(int fd,
                           const std::vector<uint8_t>& payload,
                           int32_t& rc,
                           std::vector<uint8_t>* out_data,
                           bool* timed_out) {
  uint8_t lenb[4];
  const uint32_t len = uint32_t(payload.size());
  for (int i = 0; i < 4; ++i)
    lenb[i] = uint8_t((len >> (8 * i)) & 0xff);
  if (!WriteAll(fd, lenb, 4) || !WriteAll(fd, payload.data(), payload.size()))
    return false;

  uint8_t rlenb[4];
  if (!ReadAll(fd, rlenb, 4, timed_out))
    return false;
  const uint32_t rlen = rd_u32(rlenb);
  if (rlen < 8 || rlen > kMaxResponseBytes)
    return false;
  std::vector<uint8_t> resp(rlen);
  if (!ReadAll(fd, resp.data(), rlen, timed_out))
    return false;
  rc = int32_t(rd_u32(resp.data()));
  const uint32_t data_len = rd_u32(resp.data() + 4);
  if (data_len > rlen - 8)
    return false;
  if (out_data)
    out_data->assign(resp.begin() + 8, resp.begin() + 8 + data_len);
  return true;
}

bool ProverClient::RequestResilient(int& fd,
                                    const std::string& path,
                                    const std::vector<uint8_t>& payload,
                                    int32_t& rc,
                                    std::vector<uint8_t>* out_data,
                                    bool retry_after_reconnect,
                                    bool* timed_out) {
  if (fd >= 0 && Request(fd, payload, rc, out_data, timed_out))
    return true;

  if (m_shutting_down.load(std::memory_order_acquire))
    return false;

  const bool is_verify = path.size() >= 7 && path.compare(path.size() - 7, 7, ".verify") == 0;

  {
    std::lock_guard<std::mutex> lk(m_sock_teardown_mu);
    if (m_shutting_down.load(std::memory_order_acquire)) {
      if (fd >= 0) {
        ::close(fd);
        fd = -1;
      }
      return false;
    }
    if (fd >= 0) {
      ::close(fd);
      fd = -1;
    }
  }

  const int new_fd = connect_unix(path.c_str(), is_verify ? kVerifyTimeoutSecs : kProveTimeoutSecs, !is_verify);
  if (new_fd < 0)
    return false;
  if (is_verify && !CheckVerifyVk(new_fd)) {
    ::close(new_fd);
    return false;
  }

  {
    std::lock_guard<std::mutex> lk(m_sock_teardown_mu);
    if (m_shutting_down.load(std::memory_order_acquire)) {
      ::close(new_fd);
      return false;
    }
    fd = new_fd;
  }

  if (!retry_after_reconnect)
    return false;
  return Request(fd, payload, rc, out_data);
}

int32_t ProverClient::Prove(std::span<const uint8_t> prev_agg,
                            std::span<const uint8_t> header,
                            std::span<const uint8_t> body,
                            uint32_t load_class,
                            std::span<const uint8_t> groot,
                            std::span<const uint8_t> gid,
                            std::vector<uint8_t>& out_agg) {
  std::lock_guard<std::mutex> lk(m_mu);
  if (!m_ok)
    return PRODUCER_UNAVAILABLE;
  const int h = ++m_prove_ctr;
  if (const char* dd = std::getenv("SPECIE_FOLD_DUMP3"); dd && h <= 3) {
    const std::string D = dd, s = std::to_string(h);
    auto wf = [&](const std::string& n, std::span<const uint8_t> b) {
      if (FILE* f = std::fopen((D + "/" + n).c_str(), "wb")) {
        std::fwrite(b.data(), 1, b.size(), f);
        std::fclose(f);
      }
    };
    wf("hdr_" + s + ".bin", header);
    wf("body_" + s + ".bin", body);
    wf("groot_" + s + ".bin", groot);
    wf("gid_" + s + ".bin", gid);
    if (FILE* f = std::fopen((D + "/class_" + s + ".txt").c_str(), "w")) {
      std::fprintf(f, "%u\n", load_class);
      std::fclose(f);
    }
    std::fprintf(stderr,
                 "[client-diag] dumped PROVE h=%d (body_len=%zu load_class=%u prev_len=%zu)\n",
                 h,
                 body.size(),
                 load_class,
                 prev_agg.size());
  }
  std::vector<uint8_t> p;
  p.push_back(0x01);
  put_u32(p, uint32_t(prev_agg.size()));
  put_bytes(p, prev_agg);
  put_bytes(p, header);
  put_u32(p, uint32_t(body.size()));
  put_bytes(p, body);
  put_u64(p, load_class);
  put_bytes(p, groot);
  put_bytes(p, gid);
  int32_t rc = 0;
  if (!RequestResilient(m_sock, m_sock_path, p, rc, &out_agg, false))
    return PRODUCER_UNAVAILABLE;
  return rc;
}

int32_t ProverClient::ProveBundle(std::span<const uint8_t> prev_agg,
                                  std::span<const uint8_t> header,
                                  std::span<const uint8_t> body,
                                  std::span<const uint8_t> bundle,
                                  uint64_t load_class,
                                  std::vector<uint8_t>& out_agg,
                                  std::chrono::steady_clock::time_point recovery_deadline) {
  std::lock_guard<std::mutex> lk(m_mu);
  if (!m_ok)
    return PRODUCER_UNAVAILABLE;
  ++m_prove_ctr;
  const std::vector<uint8_t> p = BuildProveBundleRequest(prev_agg, header, body, bundle, load_class);
  int32_t rc = 0;
  bool timed_out = false;
  if (!RequestResilient(m_sock, m_sock_path, p, rc, &out_agg, false, &timed_out)) {
    if (timed_out || IsOwnedDaemonDead())
      RestartOwnedDaemon(recovery_deadline);
    return PRODUCER_UNAVAILABLE;
  }
  if (rc != 0)
    out_agg.clear();
  return rc;
}

bool ProverClient::ProtoVersion(uint32_t& out_version) {
  if (!m_ok)
    return false;
  std::vector<uint8_t> data;
  int32_t rc = 0;
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (!RequestResilient(m_sock, m_sock_path, std::vector<uint8_t>{OP_PROTO_VERSION}, rc, &data, true))
      return false;
  }
  if (rc != 0 || data.size() < 4)
    return false;
  out_version = rd_u32(data.data());
  return true;
}

bool ProverClient::PreflightProtoVersion(uint32_t& got, uint32_t& want) {
  want = kFoldProtocolVersion;
  got = 0;
  uint32_t v = 0;
  if (!ProtoVersion(v))
    return false;
  got = v;
  return got == want;
}

int32_t ProverClient::Verify(uint32_t rules_version,
                             std::span<const uint8_t> header,
                             uint64_t height,
                             std::span<const uint8_t> cum_work_be,
                             std::span<const uint8_t> groot,
                             std::span<const uint8_t> gid,
                             std::span<const uint8_t> agg) {
  if (!m_ok)
    return VERIFIER_UNAVAILABLE;
  if (!AggregateInputsWellSized(header, cum_work_be, groot, gid))
    return MALFORMED_INPUT;
  if (const char* dd = std::getenv("SPECIE_FOLD_DUMP3"); dd && m_prove_ctr >= 0 && height == 1) {
    const std::string D = dd;
    auto wf = [&](const std::string& n, std::span<const uint8_t> b) {
      if (FILE* f = std::fopen((D + "/" + n).c_str(), "wb")) {
        std::fwrite(b.data(), 1, b.size(), f);
        std::fclose(f);
      }
    };
    wf("verify_hdr.bin", header);
    wf("verify_cumwork.bin", cum_work_be);
    wf("verify_groot.bin", groot);
    wf("verify_gid.bin", gid);
    wf("verify_agg.bin", agg);
    if (FILE* f = std::fopen((D + "/verify_meta.txt").c_str(), "w")) {
      std::fprintf(f,
                   "rules_version=%u height=%llu agg_len=%zu\n",
                   rules_version,
                   (unsigned long long)height,
                   agg.size());
      std::fclose(f);
    }
    std::fprintf(
        stderr,
        "[client-diag] dumped A@1 VERIFY args (rules_ver=%u height=%llu cum_work[0..4]=%02x%02x%02x%02x agg_len=%zu)\n",
        rules_version,
        (unsigned long long)height,
        cum_work_be.size() > 3 ? cum_work_be[0] : 0,
        cum_work_be.size() > 3 ? cum_work_be[1] : 0,
        cum_work_be.size() > 3 ? cum_work_be[2] : 0,
        cum_work_be.size() > 3 ? cum_work_be[3] : 0,
        agg.size());
  }
  std::vector<uint8_t> p;
  p.push_back(0x05);
  put_u32(p, rules_version);
  put_bytes(p, header);
  put_u64(p, height);
  put_bytes(p, cum_work_be);
  put_bytes(p, groot);
  put_bytes(p, gid);
  put_u32(p, uint32_t(agg.size()));
  put_bytes(p, agg);
  int32_t op_rc = 0;
  std::vector<uint8_t> verdict;
  std::lock_guard<std::mutex> lk(m_verify_mu);
  if (!RequestResilient(m_verify_sock, m_sock_path + ".verify", p, op_rc, &verdict, true))
    return VERIFIER_UNAVAILABLE;
  if (op_rc != 0)
    return VERIFIER_UNAVAILABLE;
  if (verdict.size() != 4)
    return VERIFIER_UNAVAILABLE;
  const int32_t v = static_cast<int32_t>(rd_u32(verdict.data()));
  if (v < 0 || v > 5)
    return VERIFIER_UNAVAILABLE;
  return v;
}

bool ProverClient::CheckVerifyVk(int fd) {
  const auto pinned =
      specie::consensus::fold::FoldVkFor(static_cast<uint32_t>(specie::consensus::RULES_VERSION), m_ring_depth);
  if (pinned.empty())
    return false;
  if (fd < 0)
    return false;
  std::vector<uint8_t> vk;
  int32_t rc = 0;
  if (!Request(fd, std::vector<uint8_t>{0x03}, rc, &vk) || rc != 0)
    return false;
  return specie::consensus::fold::FoldVkDigestHex(vk.data(), vk.size()) ==
         specie::consensus::fold::FoldVkDigestHex(pinned.data(), pinned.size());
}

bool ProverClient::PreflightVkDigest(std::string& got_hex, std::string& want_hex) {
  got_hex.clear();
  const auto vk =
      specie::consensus::fold::FoldVkFor(static_cast<uint32_t>(specie::consensus::RULES_VERSION), m_ring_depth);
  want_hex = vk.empty() ? std::string() : specie::consensus::fold::FoldVkDigestHex(vk.data(), vk.size());

  if (!m_ok)
    return false;
  std::vector<uint8_t> data;
  int32_t rc = 0;
  {
    std::lock_guard<std::mutex> lk(m_mu);
    if (!RequestResilient(m_sock, m_sock_path, std::vector<uint8_t>{0x06}, rc, &data, true))
      return false;
  }
  constexpr size_t kVkOff = 104, kVkLen = 32;
  if (rc != 0 || data.size() < kVkOff + kVkLen)
    return false;
  static const char* k = "0123456789abcdef";
  got_hex.reserve(kVkLen * 2);
  for (size_t i = kVkOff; i < kVkOff + kVkLen; ++i) {
    got_hex.push_back(k[data[i] >> 4]);
    got_hex.push_back(k[data[i] & 0x0f]);
  }
  return !want_hex.empty() && got_hex == want_hex;
}

namespace {
struct VerifierClient final : AggregateVerifier {
  std::shared_ptr<ProverClient> c;
  explicit VerifierClient(std::shared_ptr<ProverClient> cl) : c(std::move(cl)) {}
  int32_t Verify(uint32_t rules_version,
                 std::span<const uint8_t> header,
                 uint64_t height,
                 std::span<const uint8_t> cum_work_be,
                 std::span<const uint8_t> genesis_root48,
                 std::span<const uint8_t> genesis_id32,
                 std::span<const uint8_t> agg) override {
    return c->Verify(rules_version, header, height, cum_work_be, genesis_root48, genesis_id32, agg);
  }
};
}

std::shared_ptr<ProverClient> MakeProverDaemonClient(uint32_t network_id, uint32_t fri_mode, uint32_t ring_depth) {
  return std::make_shared<ProverClient>(network_id, fri_mode, ring_depth);
}
std::unique_ptr<AggregateVerifier> MakeVerifierClient(std::shared_ptr<ProverClient> client) {
  return std::make_unique<VerifierClient>(std::move(client));
}

}
