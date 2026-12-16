// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Regression test: ProverClient reconnects after a dropped socket instead of latching dead.
//
// The prover daemon writes its response only after the fold finishes, so a client whose socket
// drops mid-fold sees a broken pipe. If the client treated that I/O error as a permanent failure,
// every later prove or verify would report the producer unavailable without touching the socket,
// and the stateless driver, which recovers by re-issuing the same fold, could never succeed.
//
// The test runs a small in-process fake daemon on a UNIX socket. It drops the first prove request
// without answering, then serves normally. The client must recover: a following reset reaches the
// daemon (return code 0) and a second prove succeeds. Counting bytes seen by the daemon keeps the
// test non-vacuous, since a latched client fails the reset without writing anything.
// Further cases cover verify-socket reconnect, read timeouts and deadlines, oversized length
// prefixes, verify-key checks, shutdown interruption and driver-level recovery.

#include "consensus/fold/prover_client.hpp"
#include "consensus/fold/fold_vk.hpp"
#include "consensus/fold/aggregate_verifier.hpp"
#include "consensus/fold/producer_driver.hpp"
#include "consensus/fold/stateless_fold.hpp"

#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include <csignal>
#include <fcntl.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif
#include <sys/wait.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

using namespace specie::consensus::fold;

static int g_fail = 0;
#define CHECK(cond, msg)                                                                                               \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      std::fprintf(stderr, "FAIL: %s\n", (msg));                                                                       \
      ++g_fail;                                                                                                        \
    } else {                                                                                                           \
      std::fprintf(stderr, "ok:   %s\n", (msg));                                                                       \
    }                                                                                                                  \
  } while (0)

namespace {

bool write_all(int fd, const uint8_t* p, size_t n) {
  while (n) {
    ssize_t w = ::write(fd, p, n);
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
bool read_all(int fd, uint8_t* p, size_t n) {
  while (n) {
    ssize_t r = ::read(fd, p, n);
    if (r <= 0) {
      if (r < 0 && errno == EINTR)
        continue;
      return false;
    }
    p += r;
    n -= size_t(r);
  }
  return true;
}
void put_u32(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back(uint8_t((v >> (8 * i)) & 0xff));
}
uint32_t rd_u32(const uint8_t* p) {
  return uint32_t(p[0]) | uint32_t(p[1]) << 8 | uint32_t(p[2]) << 16 | uint32_t(p[3]) << 24;
}

bool read_frame(int fd, std::vector<uint8_t>& payload) {
  uint8_t lenb[4];
  if (!read_all(fd, lenb, 4))
    return false;
  const uint32_t len = rd_u32(lenb);
  payload.resize(len);
  return len == 0 || read_all(fd, payload.data(), len);
}
bool write_response(int fd, int32_t rc, const std::vector<uint8_t>& data) {
  std::vector<uint8_t> f;
  put_u32(f, uint32_t(8 + data.size()));
  put_u32(f, uint32_t(rc));
  put_u32(f, uint32_t(data.size()));
  f.insert(f.end(), data.begin(), data.end());
  return write_all(fd, f.data(), f.size());
}

uint64_t peak_rss_bytes() {
  struct rusage ru{};
  if (::getrusage(RUSAGE_SELF, &ru) != 0)
    return 0;
#ifdef __APPLE__
  return static_cast<uint64_t>(ru.ru_maxrss);
#else
  return static_cast<uint64_t>(ru.ru_maxrss) * 1024ull;
#endif
}

int bind_listen_backlog(const std::string& path, int backlog) {
  ::unlink(path.c_str());
  const int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
  if (fd < 0)
    return -1;
  sockaddr_un addr{};
  addr.sun_family = AF_UNIX;
  std::strncpy(addr.sun_path, path.c_str(), sizeof addr.sun_path - 1);
  if (::bind(fd, reinterpret_cast<sockaddr*>(&addr), sizeof addr) != 0) {
    ::close(fd);
    return -1;
  }
  if (::listen(fd, backlog) != 0) {
    ::close(fd);
    return -1;
  }
  return fd;
}
int bind_listen(const std::string& path) {
  return bind_listen_backlog(path, 4);
}

int occupy_backlog_slot(const std::string& path) {
  const int fd = ::socket(AF_UNIX, SOCK_STREAM, 0);
  if (fd < 0)
    return -1;
  const int fl = ::fcntl(fd, F_GETFL, 0);
  if (fl >= 0)
    ::fcntl(fd, F_SETFL, fl | O_NONBLOCK);
  sockaddr_un addr{};
  addr.sun_family = AF_UNIX;
  std::strncpy(addr.sun_path, path.c_str(), sizeof addr.sun_path - 1);
  ::connect(fd, reinterpret_cast<sockaddr*>(&addr), sizeof addr);
  return fd;
}

void main_server(int listen_fd, std::atomic<bool>* stop) {
  bool dropped_once = false;
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      if (op == 0x01 && !dropped_once) {
        dropped_once = true;
        break;
      }
      const std::vector<uint8_t> data = (op == 0x01) ? std::vector<uint8_t>{0xAA, 0xBB} : std::vector<uint8_t>{};
      if (!write_response(c, 0, data))
        break;
    }
    ::close(c);
  }
}

void silent_server(int listen_fd, std::atomic<bool>* stop) {
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
    }
    ::close(c);
  }
}

void dribble_server(int listen_fd, std::atomic<bool>* stop) {
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      std::vector<uint8_t> f;
      put_u32(f, 8);
      put_u32(f, 0);
      put_u32(f, 0);
      bool broke = false;
      for (uint8_t b : f) {
        if (!write_all(c, &b, 1)) {
          broke = true;
          break;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(700));
      }
      if (broke)
        break;
    }
    ::close(c);
  }
}

void giant_len_server(int listen_fd, std::atomic<bool>* stop) {
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      uint8_t lenb[4];
      const uint32_t huge = 0xFFFFFFF0u;
      for (int i = 0; i < 4; ++i)
        lenb[i] = uint8_t((huge >> (8 * i)) & 0xff);
      if (!write_all(c, lenb, 4))
        break;
    }
    ::close(c);
  }
}

void verify_server(int listen_fd, std::atomic<bool>* stop) {
  const std::vector<uint8_t> regtest_vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      const bool ok = (op == 0x03) ? write_response(c, 0, regtest_vk) : write_response(c, 0, {});
      if (!ok)
        break;
    }
    ::close(c);
  }
}

// Answers the VK handshake, then reads verify requests and never replies.
void verify_vk_then_silent_server(int listen_fd, std::atomic<bool>* stop) {
  const std::vector<uint8_t> regtest_vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      if (!req.empty() && req[0] == 0x03 && !write_response(c, 0, regtest_vk))
        break;
    }
    ::close(c);
  }
}

void wrong_vk_verify_server(int listen_fd, std::atomic<bool>* stop) {
  std::vector<uint8_t> bad_vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  if (!bad_vk.empty())
    bad_vk[0] ^= 0xFF;
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      const bool ok = (op == 0x03) ? write_response(c, 0, bad_vk) : write_response(c, 0, {});
      if (!ok)
        break;
    }
    ::close(c);
  }
}

void verify_verdict_server(int listen_fd, std::atomic<bool>* stop, int32_t verify_rc, std::vector<uint8_t> verdict) {
  const std::vector<uint8_t> vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      bool ok;
      if (op == 0x03)
        ok = write_response(c, 0, vk);
      else if (op == 0x05)
        ok = write_response(c, verify_rc, verdict);
      else if (op == 0x0A) {
        std::vector<uint8_t> d;
        put_u32(d, kFoldProtocolVersion);
        ok = write_response(c, 0, d);
      } else
        ok = write_response(c, 0, {});
      if (!ok)
        break;
    }
    ::close(c);
  }
}

void verify_drop_then_valid_server(int listen_fd, std::atomic<bool>* stop) {
  const std::vector<uint8_t> vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  bool dropped = false;
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      if (op == 0x05 && !dropped) {
        dropped = true;
        break;
      }
      bool ok;
      if (op == 0x03)
        ok = write_response(c, 0, vk);
      else if (op == 0x05) {
        std::vector<uint8_t> d;
        put_u32(d, 0);
        ok = write_response(c, 0, d);
      } else
        ok = write_response(c, 0, {});
      if (!ok)
        break;
    }
    ::close(c);
  }
}

void verify_proto_v2_server(int listen_fd, std::atomic<bool>* stop) {
  const std::vector<uint8_t> vk(FOLD_VK_REGTEST, FOLD_VK_REGTEST + FOLD_VK_REGTEST_LEN);
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    while (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      bool ok;
      if (op == 0x03)
        ok = write_response(c, 0, vk);
      else if (op == 0x0A) {
        std::vector<uint8_t> d;
        put_u32(d, 2u);
        ok = write_response(c, 0, d);
      } else
        ok = write_response(c, 0, {});
      if (!ok)
        break;
    }
    ::close(c);
  }
}

int32_t run_verify_scenario(const char* tag, int32_t verify_rc, const std::vector<uint8_t>& verdict) {
  const std::string b = std::string("/tmp/spc_pc_f2_") + tag + "_" + std::to_string(getpid()) + ".sock";
  const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
  if (mfd < 0 || vfd < 0) {
    std::fprintf(stderr, "FAIL: %s could not bind\n", tag);
    ++g_fail;
    return 0x7fffffff;
  }
  std::atomic<bool> stop{false};
  std::thread mt(verify_server, mfd, &stop);
  std::thread vt(verify_verdict_server, vfd, &stop, verify_rc, verdict);
  ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
  int32_t v = 0x7fffffff;
  {
    ProverClient c(3u, 1, 3);
    if (!c.ok()) {
      std::fprintf(stderr, "FAIL: %s ctor !ok\n", tag);
      ++g_fail;
    } else {
      const std::array<uint8_t, 292> hdr{};
      const std::array<uint8_t, 32> cum{}, gid{};
      const std::array<uint8_t, 48> groot{};
      const std::vector<uint8_t> agg(64, 0);
      v = c.Verify(1, hdr, 1, cum, groot, gid, agg);
    }
  }
  stop.store(true);
  ::shutdown(mfd, SHUT_RDWR);
  ::close(mfd);
  ::shutdown(vfd, SHUT_RDWR);
  ::close(vfd);
  mt.join();
  vt.join();
  ::unlink(b.c_str());
  ::unlink((b + ".verify").c_str());
  return v;
}

void stub_main_server(int listen_fd, std::atomic<bool>* stop) {
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    bool stalling = false;
    while (!stalling && read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      if (op == 0x09) {
        stalling = true;
        while (!stop->load())
          ::usleep(50000);
      } else if (!write_response(c, 0, {}))
        break;
    }
    ::close(c);
  }
}

void stub_main_server_heal(int listen_fd, std::atomic<bool>* stop, const std::string& marker) {
  const bool first = (::access(marker.c_str(), F_OK) != 0);
  if (first) {
    if (FILE* f = std::fopen(marker.c_str(), "w"))
      std::fclose(f);
  }
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    bool stalling = false;
    while (!stalling && read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      if (op == 0x09) {
        if (first) {
          stalling = true;
          while (!stop->load())
            ::usleep(50000);
        } else if (!write_response(c, 0, std::vector<uint8_t>{0xAA, 0xBB}))
          break;
      } else if (!write_response(c, 0, {}))
        break;
    }
    ::close(c);
  }
}

int run_stub_daemon(int argc, char** argv) {
  ::signal(SIGPIPE, SIG_IGN);
  if (argc < 2)
    return 1;
  const std::string sock = argv[1];
  if (const char* heal = std::getenv("SPC_PC_STUB_HEAL"); heal && *heal) {
    if (const char* d = std::getenv("SPC_PC_STUB_BIND_DELAY_MS"); d && *d && ::access(heal, F_OK) == 0)
      ::usleep(std::atoi(d) * 1000);
  }
  const int mfd = bind_listen(sock), vfd = bind_listen(sock + ".verify");
  if (mfd < 0 || vfd < 0)
    return 1;
  static std::atomic<bool> never{false};
  std::thread mt;
  if (const char* mk = std::getenv("SPC_PC_STUB_HEAL"); mk && *mk)
    mt = std::thread(stub_main_server_heal, mfd, &never, std::string(mk));
  else
    mt = std::thread(stub_main_server, mfd, &never);
  std::thread vt(verify_verdict_server, vfd, &never, 0, std::vector<uint8_t>{0, 0, 0, 0});
  mt.join();
  vt.join();
  return 0;
}

std::string self_exe_path(const char* argv0) {
  char buf[4096];
#if defined(__APPLE__)
  uint32_t sz = sizeof buf;
  if (_NSGetExecutablePath(buf, &sz) == 0) {
    char real[4096];
    if (::realpath(buf, real))
      return real;
    return buf;
  }
#else
  const ssize_t n = ::readlink("/proc/self/exe", buf, sizeof buf - 1);
  if (n > 0) {
    buf[n] = '\0';
    return buf;
  }
#endif
  return argv0 ? std::string(argv0) : std::string();
}

void answer_then_drop_server(int listen_fd, std::atomic<bool>* stop) {
  while (!stop->load()) {
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c < 0)
      break;
    std::vector<uint8_t> req;
    if (read_frame(c, req)) {
      const uint8_t op = req.empty() ? 0 : req[0];
      write_response(c, 0, op == 0x09 ? std::vector<uint8_t>{0xAA, 0xBB} : std::vector<uint8_t>{});
    }
    ::close(c);
  }
}

void saturable_main_server(int listen_fd, std::atomic<bool>* stop, std::atomic<bool>* pause) {
  const int fl = ::fcntl(listen_fd, F_GETFL, 0);
  if (fl >= 0)
    ::fcntl(listen_fd, F_SETFL, fl | O_NONBLOCK);
  std::vector<int> conns;
  bool dropped = false;
  while (!stop->load()) {
    if (pause->load()) {
      if (!dropped) {
        for (int c : conns)
          ::close(c);
        conns.clear();
        dropped = true;
      }
      ::usleep(3000);
      continue;
    }
    const int c = ::accept(listen_fd, nullptr, nullptr);
    if (c >= 0)
      conns.push_back(c);
    else
      ::usleep(2000);
  }
  for (int c : conns)
    ::close(c);
}

double interrupt_in_flight_prove(ProverClient& c, int32_t* out_rc) {
  std::atomic<int32_t> rc{0x7fffffff};
  std::atomic<double> secs{-1.0};
  const auto t0 = std::chrono::steady_clock::now();
  std::thread prover([&] {
    std::vector<uint8_t> agg, hdr(292, 0), body, bundle;
    const int32_t r = c.ProveBundle({}, hdr, body, bundle, 128, agg);
    secs.store(std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    rc.store(r);
  });
  std::this_thread::sleep_for(std::chrono::milliseconds(300));
  c.BeginShutdown();
  prover.join();
  if (out_rc)
    *out_rc = rc.load();
  return secs.load();
}

struct OneHeightEnv : specie::consensus::fold::ProducerEnv {
  int64_t covered = 0;
  int64_t Cov() override { return covered; }
  int64_t Target() override { return 1; }
  bool Assemble(int64_t,
                std::vector<uint8_t>& block_wire,
                std::vector<uint8_t>& witness_bundle,
                std::vector<uint8_t>& prev_agg) override {
    block_wire.assign(292, 0);
    witness_bundle.clear();
    prev_agg.clear();
    return true;
  }
  bool Commit(int64_t H, std::span<const uint8_t>, const std::vector<uint8_t>& agg) override {
    if (!agg.empty()) {
      covered = H;
      return true;
    }
    return false;
  }
  bool Reconcile(int64_t) override { return false; }
};

struct DaemonBackedFold : specie::consensus::fold::IStatelessFold {
  ProverClient& c;
  std::chrono::steady_clock::time_point deadline{std::chrono::steady_clock::time_point::max()};
  explicit DaemonBackedFold(ProverClient& cl) : c(cl) {}
  int32_t Fold(std::span<const uint8_t> prev_agg,
               std::span<const uint8_t>,
               std::span<const uint8_t>,
               std::vector<uint8_t>& out_agg) override {
    std::vector<uint8_t> hdr(292, 0), body, bundle;
    return c.ProveBundle(prev_agg, hdr, body, bundle, 128, out_agg, deadline);
  }
  void SetRecoveryDeadline(std::chrono::steady_clock::time_point d) override { deadline = d; }
  void InterruptForShutdown() override { c.BeginShutdown(); }
};

}

int main(int argc, char** argv) {
  if (std::getenv("SPC_PC_STUB_DAEMON"))
    return run_stub_daemon(argc, argv);
  const char* argv0 = (argc > 0) ? argv[0] : nullptr;
  ::signal(SIGPIPE, SIG_IGN);
  unsigned alarm_secs = 90;
  if (const char* a = std::getenv("SPC_PC_TEST_ALARM_SECS"); a && *a) {
    const int v = std::atoi(a);
    if (v > 0)
      alarm_secs = unsigned(v);
  }
  ::alarm(alarm_secs);

  {
    const std::string dir = ProverClient::MakePrivateSockDir();
    CHECK(!dir.empty(), "MakePrivateSockDir created a directory");
    struct stat st{};
    const bool ok = !dir.empty() && ::stat(dir.c_str(), &st) == 0;
    CHECK(ok && S_ISDIR(st.st_mode), "the socket lives in a directory (private, per-instance)");
    CHECK(ok && (st.st_mode & 0777) == 0700,
          "mode 0700 — no group/other access, so a different uid cannot create a path inside it");
    CHECK(ok && st.st_uid == ::geteuid(), "the directory is owned by our euid");
    if (!dir.empty())
      ::rmdir(dir.c_str());
  }

  const std::string base = "/tmp/spc_pc_reconnect_" + std::to_string(getpid()) + ".sock";
  const std::string vpath = base + ".verify";

  const int main_fd = bind_listen(base);
  const int verify_fd = bind_listen(vpath);
  CHECK(main_fd >= 0 && verify_fd >= 0, "fake daemon bound main + verify sockets");
  if (main_fd < 0 || verify_fd < 0)
    return 1;

  std::atomic<bool> stop{false};
  std::thread mt(main_server, main_fd, &stop);
  std::thread vt(verify_server, verify_fd, &stop);

  ::setenv("SPECIE_PROVERD_SOCKET", base.c_str(), 1);

  {
    ProverClient c(3, 1, 3);
    CHECK(c.ok(), "client connected to the fake daemon (main + verify)");

    std::vector<uint8_t> agg;
    const std::array<uint8_t, 48> groot{};
    const std::array<uint8_t, 32> gid{};
    std::vector<uint8_t> hdr(292, 0), body;

    const int32_t rc1 = c.Prove({}, hdr, body, 128, groot, gid, agg);
    CHECK(rc1 == PRODUCER_UNAVAILABLE, "Prove #1 (mid-prove drop) reports PRODUCER_UNAVAILABLE");

    agg.clear();
    const int32_t rc2 = c.Prove({}, hdr, body, 128, groot, gid, agg);
    CHECK(rc2 == 0, "Prove #2 succeeds over the reconnected socket (rc 0)");
    CHECK(!agg.empty(), "Prove #2 returned an aggregate payload");
  }

  stop.store(true);
  ::shutdown(main_fd, SHUT_RDWR);
  ::close(main_fd);
  ::shutdown(verify_fd, SHUT_RDWR);
  ::close(verify_fd);
  mt.join();
  vt.join();
  ::unlink(base.c_str());
  ::unlink(vpath.c_str());

  {
    const std::string b = "/tmp/spc_pc_shutint_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "shutdown-interrupt(connect): daemon bound its sockets");
    std::atomic<bool> stopX{false};
    std::thread st(silent_server, mfd, &stopX), svt(verify_server, vfd, &stopX);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "shutdown-interrupt(connect): client attached to the silent daemon");
      int32_t rc = 0x7fffffff;
      const double secs = interrupt_in_flight_prove(c, &rc);
      CHECK(rc == PRODUCER_UNAVAILABLE, "connect: an in-flight prove returns PRODUCER_UNAVAILABLE on BeginShutdown");
      CHECK(secs > 0.25 && secs < 10.0,
            "connect: blocked until the interrupt, then returned in seconds (NOT the ~1800 s deadline)");
      std::fprintf(stderr, "  (connect-mode in-flight prove interrupted in %.2fs)\n", secs);
      std::vector<uint8_t> agg2, hdr2(292, 0), body2, bundle2;
      const int32_t r2 = c.ProveBundle({}, hdr2, body2, bundle2, 128, agg2);
      CHECK(r2 == PRODUCER_UNAVAILABLE, "connect: after BeginShutdown the client reports UNAVAILABLE (no reconnect)");
    }
    stopX.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    st.join();
    svt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    const std::string b = "/tmp/spc_pc_vshut_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "verify-shutdown(connect): daemon bound its sockets");
    std::atomic<bool> stopV{false};
    std::thread st(main_server, mfd, &stopV), svt(verify_vk_then_silent_server, vfd, &stopV);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "verify-shutdown(connect): client attached");
      const std::array<uint8_t, 292> hdr{};
      const std::array<uint8_t, 32> cum{}, gid{};
      const std::array<uint8_t, 48> groot{};
      const std::vector<uint8_t> agg(64, 0);
      CHECK(c.Verify(1, std::span<const uint8_t>(hdr).first(291), 1, cum, groot, gid, agg) == MALFORMED_INPUT,
            "a short header is refused as malformed input before anything is sent");
      CHECK(c.Verify(1, hdr, 1, cum, std::span<const uint8_t>(groot).first(47), gid, agg) == MALFORMED_INPUT,
            "a short genesis root is refused as malformed input before anything is sent");
      std::atomic<int32_t> v{0x7fffffff};
      const auto t0 = std::chrono::steady_clock::now();
      std::thread vt([&] { v.store(c.Verify(1, hdr, 1, cum, groot, gid, agg)); });
      std::this_thread::sleep_for(std::chrono::milliseconds(500));
      c.BeginShutdown();
      vt.join();
      const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      CHECK(v.load() == VERIFIER_UNAVAILABLE,
            "connect: an in-flight verify returns VERIFIER_UNAVAILABLE on BeginShutdown");
      CHECK(secs < 10.0, "connect: an in-flight verify ends at BeginShutdown, not at the 60 s verify timeout");
      std::fprintf(stderr, "  (connect-mode in-flight verify interrupted in %.2fs)\n", secs);
      CHECK(c.Verify(1, hdr, 1, cum, groot, gid, agg) == VERIFIER_UNAVAILABLE,
            "connect: after BeginShutdown a verify does not reconnect");
    }
    stopV.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    st.join();
    svt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    const std::string exe = self_exe_path(argv0);
    if (exe.empty()) {
      std::fprintf(stderr, "  (skip spawn-mode interrupt: could not resolve self exe)\n");
    } else {
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::setenv("SPECIE_PROVERD", exe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);
      {
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "shutdown-interrupt(spawn): client spawned + attached to the stub daemon");
        if (c.ok()) {
          int32_t rc = 0x7fffffff;
          const double secs = interrupt_in_flight_prove(c, &rc);
          CHECK(rc == PRODUCER_UNAVAILABLE,
                "spawn: an in-flight prove returns UNAVAILABLE when the owned daemon is reaped");
          CHECK(secs > 0.25 && secs < 15.0,
                "spawn: blocked until the reap, then returned in seconds (not the prove deadline)");
          std::fprintf(stderr, "  (spawn-mode in-flight prove interrupted via daemon reap in %.2fs)\n", secs);
        }
      }
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    int race_hit = 0;
    const int ITERS = 400;
    for (int it = 0; it < ITERS && race_hit == 0; ++it) {
      const std::string b = "/tmp/spc_pc_shutrace_" + std::to_string(getpid()) + "_" + std::to_string(it) + ".sock";
      const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
      if (mfd < 0 || vfd < 0) {
        CHECK(false, "shutdown-race daemon bound its sockets");
        break;
      }
      std::atomic<bool> stopD{false};
      std::thread mt(answer_then_drop_server, mfd, &stopD), vt(verify_server, vfd, &stopD);
      ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
      {
        ProverClient c(3, 1, 3);
        if (!c.ok()) {
          CHECK(false, "shutdown-race: client attached");
        } else {
          std::atomic<bool> shutdown_done{false}, stop_prod{false}, success_after{false};
          std::thread prod([&] {
            std::vector<uint8_t> hdr(292, 0), body, bundle;
            while (!stop_prod.load(std::memory_order_acquire)) {
              std::vector<uint8_t> agg;
              const bool after = shutdown_done.load(std::memory_order_acquire);
              const int32_t rc = c.ProveBundle({}, hdr, body, bundle, 128, agg);
              if (after && rc == 0) {
                success_after.store(true);
                break;
              }
            }
          });
          std::this_thread::sleep_for(std::chrono::microseconds(40 + (it * 37) % 500));
          c.BeginShutdown();
          shutdown_done.store(true, std::memory_order_release);
          std::this_thread::sleep_for(std::chrono::milliseconds(2));
          stop_prod.store(true, std::memory_order_release);
          prod.join();
          if (success_after.load())
            race_hit = it + 1;
        }
      }
      stopD.store(true);
      ::shutdown(mfd, SHUT_RDWR);
      ::close(mfd);
      ::shutdown(vfd, SHUT_RDWR);
      ::close(vfd);
      mt.join();
      vt.join();
      ::unlink(b.c_str());
      ::unlink((b + ".verify").c_str());
    }
    CHECK(race_hit == 0,
          "connect-mode: NO ProveBundle succeeds after BeginShutdown returns (a reconnect never outlives shutdown)");
    if (race_hit)
      std::fprintf(stderr, "  (race tripped on iteration %d)\n", race_hit);
    else
      std::fprintf(stderr, "  (shutdown/reconnect race: clean across %d iterations)\n", ITERS);
  }

  {
    const std::string b = "/tmp/spc_pc_satur_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen_backlog(b, 1), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "saturation: daemon bound its sockets (main backlog=1)");
    std::atomic<bool> stopD{false}, pauseD{false};
    std::thread mt(saturable_main_server, mfd, &stopD, &pauseD), vt(verify_server, vfd, &stopD);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "saturation: client attached");
      if (c.ok()) {
        pauseD.store(true);
        std::this_thread::sleep_for(std::chrono::milliseconds(60));
        std::vector<int> fillers;
        for (int i = 0; i < 6; ++i)
          fillers.push_back(occupy_backlog_slot(b));
        std::atomic<bool> prove_done{false};
        std::thread prod([&] {
          std::vector<uint8_t> h(292, 0), bo, bu, a;
          c.ProveBundle({}, h, bo, bu, 128, a);
          prove_done.store(true, std::memory_order_release);
        });
        std::this_thread::sleep_for(std::chrono::milliseconds(120));
        const auto t0 = std::chrono::steady_clock::now();
        c.BeginShutdown();
        const double shut_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        CHECK(
            shut_ms < 500.0,
            "saturation: BeginShutdown returns promptly (<0.5s) while a reconnect is blocked in connect() — the mutex is NOT held across connect");
        std::fprintf(stderr, "  (BeginShutdown returned in %.1f ms during a backlog-blocked reconnect)\n", shut_ms);
        for (int wi = 0; wi < 500 && !prove_done.load(std::memory_order_acquire); ++wi)
          std::this_thread::sleep_for(std::chrono::milliseconds(10));
        CHECK(prove_done.load(std::memory_order_acquire),
              "saturation: the backlog-blocked reconnect is BOUNDED (connect gives up; the prove returns)");
        for (int f : fillers)
          if (f >= 0)
            ::close(f);
        stopD.store(true);
        pauseD.store(false);
        prod.join();
      } else {
        stopD.store(true);
      }
    }
    stopD.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    mt.join();
    vt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  ::setenv("SPECIE_PROVERD_TIMEOUT_SECS", "1", 1);
  {
    const std::string b2 = "/tmp/spc_pc_silent_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b2), vfd = bind_listen(b2 + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "silent daemon bound its sockets");
    std::atomic<bool> stop2{false};
    std::thread st(silent_server, mfd, &stop2), svt(verify_server, vfd, &stop2);
    ::setenv("SPECIE_PROVERD_SOCKET", b2.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "client attached to the silent daemon");
      std::vector<uint8_t> agg;
      const std::array<uint8_t, 48> groot{};
      const std::array<uint8_t, 32> gid{};
      std::vector<uint8_t> hdr(292, 0), body;
      const auto t0 = std::chrono::steady_clock::now();
      const int32_t rc = c.Prove({}, hdr, body, 128, groot, gid, agg);
      const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      CHECK(rc == PRODUCER_UNAVAILABLE, "a silent daemon yields PRODUCER_UNAVAILABLE (not a hang)");
      CHECK(secs < 20.0, "the call RETURNED (bounded by the socket timeout) instead of blocking forever");
      std::fprintf(stderr, "  (silent-daemon call returned in %.2fs)\n", secs);
    }
    stop2.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    st.join();
    svt.join();
    ::unlink(b2.c_str());
    ::unlink((b2 + ".verify").c_str());
  }

  {
    const std::string bd = "/tmp/spc_pc_dribble_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(bd), vfd = bind_listen(bd + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "dribble daemon bound its sockets");
    std::atomic<bool> stopd{false};
    std::thread dt(dribble_server, mfd, &stopd), dvt(verify_server, vfd, &stopd);
    ::setenv("SPECIE_PROVERD_SOCKET", bd.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "client attached to the dribble daemon");
      std::vector<uint8_t> agg;
      const std::array<uint8_t, 48> groot{};
      const std::array<uint8_t, 32> gid{};
      std::vector<uint8_t> hdr(292, 0), body;
      const auto t0 = std::chrono::steady_clock::now();
      const int32_t rc = c.Prove({}, hdr, body, 128, groot, gid, agg);
      const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      CHECK(rc == PRODUCER_UNAVAILABLE, "a dribbling daemon yields PRODUCER_UNAVAILABLE, not a partial read");
      CHECK(secs < 5.0,
            "the ABSOLUTE deadline bounded the call (~1 s); without it a per-byte dribble under "
            "the per-syscall timeout runs unbounded under cs_main");
      std::fprintf(stderr, "  (dribble-daemon call returned in %.2fs)\n", secs);
    }
    stopd.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    dt.join();
    dvt.join();
    ::unlink(bd.c_str());
    ::unlink((bd + ".verify").c_str());
  }

  {
    const std::string exe = self_exe_path(argv0);
    if (exe.empty()) {
      std::fprintf(stderr, "  (skip D prove-timeout reap: could not resolve self exe)\n");
    } else {
      const std::string marker = "/tmp/spc_pc_heal_" + std::to_string(getpid()) + ".marker";
      ::unlink(marker.c_str());
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::setenv("SPECIE_PROVERD", exe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);
      ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
      ::setenv("SPC_PC_STUB_BIND_DELAY_MS", "1500", 1);
      {
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "D: client spawned + attached to the healing stub daemon");
        if (c.ok()) {
          const long pid0 = c.daemon_pid();
          CHECK(pid0 > 0, "D: owns a spawned daemon (pid > 0)");
          std::vector<uint8_t> agg, hdr(292, 0), body, bundle;
          const auto t0 = std::chrono::steady_clock::now();
          const int32_t rc1 = c.ProveBundle({}, hdr, body, bundle, 128, agg);
          const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
          CHECK(rc1 == PRODUCER_UNAVAILABLE, "D: the hung prove returns PRODUCER_UNAVAILABLE (deadline fired)");
          CHECK(secs > 2.0 && secs < 20.0,
                "the call blocked for the respawn's regenerate (~1 s timeout + ~1.5 s bind) — not a fast ~1 s return");
          const long pid1 = c.daemon_pid();
          CHECK(pid1 > 0 && pid1 != pid0, "D: the hung daemon was REPLACED by a fresh one (new pid) — reap + respawn");
          {
            int st = 0;
            ::waitpid(static_cast<pid_t>(pid0), &st, WNOHANG);
          }
          const bool old_gone = (::kill(static_cast<pid_t>(pid0), 0) != 0 && errno == ESRCH);
          CHECK(old_gone, "D: the hung daemon process is gone (CPU + witness memory released)");
          int32_t rcf = PRODUCER_UNAVAILABLE;
          int iters = 0;
          for (; iters < 200 && rcf != 0; ++iters) {
            agg.clear();
            rcf = c.ProveBundle({}, hdr, body, bundle, 128, agg);
            if (rcf != 0)
              std::this_thread::sleep_for(std::chrono::milliseconds(25));
          }
          CHECK(rcf == 0 && !agg.empty(), "D: a healthy retry completes against the respawned daemon (rc 0 + agg)");
          CHECK(iters <= 2,
                "the respawn was ready when the restart returned (healthy retry succeeds at once, not after polling)");
          std::fprintf(
              stderr,
              "  (D: hung daemon pid %ld reaped + respawned to %ld; blocked %.2fs, healthy retry in %d call(s))\n",
              pid0,
              c.daemon_pid(),
              secs,
              iters);
        }
      }
      ::unlink(marker.c_str());
      ::unsetenv("SPC_PC_STUB_BIND_DELAY_MS");
      ::unsetenv("SPC_PC_STUB_HEAL");
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    // Crashed/exited owned daemon must be respawned by ProveBundle (not only on timeout).
    const std::string cexe = self_exe_path(argv0);
    if (cexe.empty()) {
      std::fprintf(stderr, "  (skip crashed-daemon respawn: could not resolve self exe)\n");
    } else {
      const std::string marker = "/tmp/spc_pc_crash_" + std::to_string(getpid()) + ".marker";
      {
        FILE* f = std::fopen(marker.c_str(), "wb");
        if (f)
          std::fclose(f);
      }
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::unsetenv("SPC_PC_STUB_BIND_DELAY_MS");
      ::setenv("SPECIE_PROVERD", cexe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);
      ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
      {
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "crash-respawn: client spawned + attached to healthy stub daemon");
        if (c.ok()) {
          const long pid0 = c.daemon_pid();
          CHECK(pid0 > 0, "crash-respawn: owns a spawned daemon (pid > 0)");
          std::vector<uint8_t> agg, hdr(292, 0), body, bundle;
          CHECK(c.ProveBundle({}, hdr, body, bundle, 128, agg) == 0 && !agg.empty(),
                "crash-respawn: initial ProveBundle succeeds before crash");

          // Kill the owned daemon abruptly so the next call fails with EPIPE/EOF, not timeout.
          ::kill(static_cast<pid_t>(pid0), SIGKILL);
          for (int i = 0; i < 40 && ::kill(static_cast<pid_t>(pid0), 0) == 0; ++i)
            ::usleep(10000);

          agg.clear();
          const int32_t rc_crash = c.ProveBundle({}, hdr, body, bundle, 128, agg);
          CHECK(rc_crash == PRODUCER_UNAVAILABLE,
                "crash-respawn: ProveBundle after crash returns PRODUCER_UNAVAILABLE");
          const long pid1 = c.daemon_pid();
          CHECK(pid1 > 0 && pid1 != pid0, "crash-respawn: crashed owned daemon was respawned with a fresh pid");

          agg.clear();
          const int32_t rc_after = c.ProveBundle({}, hdr, body, bundle, 128, agg);
          CHECK(rc_after == 0 && !agg.empty(),
                "crash-respawn: next ProveBundle succeeds immediately against respawned daemon");

          const std::array<uint8_t, 292> vhdr{};
          const std::array<uint8_t, 32> vcum{}, vgid{};
          const std::array<uint8_t, 48> vgroot{};
          const std::vector<uint8_t> vagg(64, 0);
          const int32_t vrc = c.Verify(1, vhdr, 1, vcum, vgroot, vgid, vagg);
          CHECK(vrc == 0, "crash-respawn: verify socket reconnects cleanly to respawned daemon");
        }
      }
      ::unlink(marker.c_str());
      ::unsetenv("SPC_PC_STUB_HEAL");
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    const std::string rexe = self_exe_path(argv0);
    if (rexe.empty()) {
      std::fprintf(stderr, "  (skip D race: could not resolve self exe)\n");
    } else {
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::setenv("SPECIE_PROVERD", rexe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);
      ::setenv("SPC_PC_STUB_BIND_DELAY_MS", "1500", 1);
      bool clean = true;
      for (int it = 0; it < 3 && clean; ++it) {
        const std::string marker =
            "/tmp/spc_pc_race_" + std::to_string(getpid()) + "_" + std::to_string(it) + ".marker";
        ::unlink(marker.c_str());
        ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
        ProverClient c(3, 1, 3);
        if (!c.ok()) {
          CHECK(false, "D race: client spawned + attached");
          clean = false;
        } else {
          std::atomic<int32_t> rc{0x7fffffff};
          const auto t0 = std::chrono::steady_clock::now();
          std::thread prover([&] {
            std::vector<uint8_t> agg, hdr(292, 0), body, bundle;
            rc.store(c.ProveBundle({}, hdr, body, bundle, 128, agg));
          });
          std::this_thread::sleep_for(std::chrono::milliseconds(1200 + it * 200));
          c.BeginShutdown();
          prover.join();
          const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
          CHECK(rc.load() == PRODUCER_UNAVAILABLE,
                "D race: the in-flight prove returns UNAVAILABLE when shutdown interrupts the restart");
          CHECK(secs < 20.0, "D race: concurrent restart + shutdown tears down bounded (no deadlock)");
        }
        ::unlink(marker.c_str());
      }
      CHECK(clean,
            "D race: concurrent RestartOwnedDaemon + BeginShutdown stayed clean across iterations (m_pid serialised)");
      std::fprintf(stderr, "  (D race: 3 concurrent restart-vs-shutdown iterations clean)\n");
      ::unsetenv("SPC_PC_STUB_BIND_DELAY_MS");
      ::unsetenv("SPC_PC_STUB_HEAL");
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    const std::string pexe = self_exe_path(argv0);
    if (pexe.empty()) {
      std::fprintf(stderr, "  (skip the bounded-recovery check: could not resolve self exe)\n");
    } else {
      const std::string marker = "/tmp/spc_pc_p2_" + std::to_string(getpid()) + ".marker";
      ::unlink(marker.c_str());
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::setenv("SPECIE_PROVERD", pexe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);
      ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
      ::setenv("SPC_PC_STUB_BIND_DELAY_MS", "5000", 1);
      {
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "client spawned + attached to the healing stub daemon");
        if (c.ok()) {
          const long pid0 = c.daemon_pid();
          std::vector<uint8_t> agg, hdr(292, 0), body, bundle;
          const auto t0 = std::chrono::steady_clock::now();
          const auto dl = t0 + std::chrono::milliseconds(2500);
          const int32_t rc = c.ProveBundle({}, hdr, body, bundle, 128, agg, dl);
          const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
          CHECK(rc == PRODUCER_UNAVAILABLE, "the hung prove returns PRODUCER_UNAVAILABLE");
          CHECK(
              secs > 2.0 && secs < 4.5,
              "the recovery wait is BOUNDED by the passed deadline (~2.5 s) — it does NOT block for the full ~5 s regenerate");
          const long pid1 = c.daemon_pid();
          CHECK(pid1 > 0 && pid1 != pid0,
                "the hung daemon was replaced; the respawn is LEFT re-baking (not reaped) for the next re-drive");
          {
            int st = 0;
            ::waitpid(static_cast<pid_t>(pid0), &st, WNOHANG);
          }
          CHECK(::kill(static_cast<pid_t>(pid0), 0) != 0 && errno == ESRCH,
                "the hung daemon process is gone (resources released)");
          std::fprintf(
              stderr,
              "  (recovery bounded to %.2fs by the ~2.5 s deadline vs a 5 s re-bake; respawn %ld left baking)\n",
              secs,
              pid1);
        }
      }
      ::unlink(marker.c_str());
      ::unsetenv("SPC_PC_STUB_BIND_DELAY_MS");
      ::unsetenv("SPC_PC_STUB_HEAL");
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    const std::string dexe = self_exe_path(argv0);
    if (dexe.empty()) {
      std::fprintf(stderr, "  (skip D driver e2e: could not resolve self exe)\n");
    } else {
      ::unsetenv("SPECIE_PROVERD_SOCKET");
      ::setenv("SPECIE_PROVERD", dexe.c_str(), 1);
      ::setenv("SPC_PC_STUB_DAEMON", "1", 1);

      {
        const std::string marker = "/tmp/spc_pc_drv1_" + std::to_string(getpid()) + ".marker";
        ::unlink(marker.c_str());
        ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
        ::setenv("SPC_PC_STUB_BIND_DELAY_MS", "5000", 1);
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "D e2e(small budget): client spawned + attached");
        if (c.ok()) {
          OneHeightEnv env;
          DaemonBackedFold fold(c);
          DriveTrace trace;
          const auto t0 = std::chrono::steady_clock::now();
          const DriveResult res = DriveToTarget(env, fold, trace, 1000, std::chrono::seconds(2));
          const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
          CHECK(res == DriveResult::SystemError,
                "D e2e: a regenerate longer than the budget → SystemError (the miner then bails), NOT a spin");
          CHECK(
              secs < 4.5,
              "D e2e(payload-len): the driver gave up at ~its 2 s budget, NOT after the ~5 s regenerate (the review's 6.3 s overrun)");
          CHECK(env.covered == 0, "D e2e: no coverage advanced when recovery could not finish in budget");
          std::fprintf(stderr,
                       "  (D e2e small-budget: %s after %.2fs, cov=%lld)\n",
                       res == DriveResult::SystemError ? "SystemError" : "other",
                       secs,
                       (long long)env.covered);
        }
        ::unlink(marker.c_str());
      }

      {
        const std::string marker = "/tmp/spc_pc_drv2_" + std::to_string(getpid()) + ".marker";
        ::unlink(marker.c_str());
        ::setenv("SPC_PC_STUB_HEAL", marker.c_str(), 1);
        ::setenv("SPC_PC_STUB_BIND_DELAY_MS", "1000", 1);
        ProverClient c(3, 1, 3);
        CHECK(c.ok(), "D e2e(sufficient budget): client spawned + attached");
        if (c.ok()) {
          OneHeightEnv env;
          DaemonBackedFold fold(c);
          DriveTrace trace;
          const auto t0 = std::chrono::steady_clock::now();
          const DriveResult res = DriveToTarget(env, fold, trace, 1000, std::chrono::seconds(12));
          const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
          CHECK(res == DriveResult::ReachedTarget,
                "D e2e: with budget for the regenerate, recovery COMPLETES and the driver reaches target");
          CHECK(env.covered == 1, "D e2e: coverage advanced to the target after the daemon recovered");
          CHECK(secs < 12.0, "D e2e: recovered within the budget");
          std::fprintf(stderr,
                       "  (D e2e sufficient-budget: %s after %.2fs, cov=%lld)\n",
                       res == DriveResult::ReachedTarget ? "ReachedTarget" : "other",
                       secs,
                       (long long)env.covered);
        }
        ::unlink(marker.c_str());
      }

      ::unsetenv("SPC_PC_STUB_BIND_DELAY_MS");
      ::unsetenv("SPC_PC_STUB_HEAL");
      ::unsetenv("SPC_PC_STUB_DAEMON");
      ::unsetenv("SPECIE_PROVERD");
    }
  }

  {
    const std::string b3 = "/tmp/spc_pc_giant_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b3), vfd = bind_listen(b3 + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "giant-length daemon bound its sockets");
    std::atomic<bool> stop3{false};
    std::thread gt(giant_len_server, mfd, &stop3), gvt(verify_server, vfd, &stop3);
    ::setenv("SPECIE_PROVERD_SOCKET", b3.c_str(), 1);
    {
      ProverClient c(3, 1, 3);
      CHECK(c.ok(), "client attached to the giant-length daemon");
      std::vector<uint8_t> agg;
      const std::array<uint8_t, 48> groot{};
      const std::array<uint8_t, 32> gid{};
      std::vector<uint8_t> hdr(292, 0), body;
      const auto rss_before = peak_rss_bytes();
      const int32_t rc = c.Prove({}, hdr, body, 128, groot, gid, agg);
      const auto rss_after = peak_rss_bytes();
      const double grew_mb = double(rss_after > rss_before ? rss_after - rss_before : 0) / (1024.0 * 1024.0);
      CHECK(rc == PRODUCER_UNAVAILABLE, "a ~4 GiB declared length is refused (PRODUCER_UNAVAILABLE)");
      CHECK(grew_mb < 256.0,
            "refused on the DECLARED LENGTH — peak RSS did not grow by the frame size "
            "(without the cap this allocates ~4 GiB before discovering the body never comes)");
      std::fprintf(stderr, "  (peak RSS grew %.1f MB across the bogus 4 GiB frame)\n", grew_mb);
      CHECK(agg.empty(), "no payload was produced from the bogus frame");
    }
    stop3.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    gt.join();
    gvt.join();
    ::unlink(b3.c_str());
    ::unlink((b3 + ".verify").c_str());
  }

  {
    const std::string b = "/tmp/spc_pc_wrongvk_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b);
    const int vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "wrong-VK daemon bound its sockets");
    std::atomic<bool> stopW{false};
    std::thread mt(verify_server, mfd, &stopW);
    std::thread vt(wrong_vk_verify_server, vfd, &stopW);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3u, 1, 3);
      CHECK(!c.ok(),
            "a verify daemon whose baked VK mismatches the pinned VK is REFUSED at construction "
            "(ConnectVerifySocket OP_VK re-check fails -> !ok()) — a swapped verifier cannot serve verdicts");
    }
    stopW.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    mt.join();
    vt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    auto le32 = [](int32_t x) {
      std::vector<uint8_t> d;
      put_u32(d, uint32_t(x));
      return d;
    };

    CHECK(run_verify_scenario("valid", 0, le32(0)) == 0, "a valid proof (op rc 0, verdict 0) is ACCEPTED");
    CHECK(run_verify_scenario("invalid", 0, le32(4)) == 4,
          "a genuine invalid proof (verdict 4 = proof-fail) keeps its existing rejection verdict");
    CHECK(run_verify_scenario("operr_like_reject", 4, {}) == VERIFIER_UNAVAILABLE,
          "a daemon op error (frame rc 4, resembling a reject code) -> UNAVAILABLE, NOT verdict 4");
    CHECK(
        run_verify_scenario("operr_vk_local", 2, {}) == VERIFIER_UNAVAILABLE,
        "three-output-spend variant/Medium: a daemon-local op error (frame rc 2, VK-decode) -> UNAVAILABLE, not a verdict");
    CHECK(run_verify_scenario("vk_unavail", 0, le32(VK_UNAVAILABLE)) == VK_UNAVAILABLE,
          "a VK_UNAVAILABLE verdict (2) is returned as-is (caller treats it as local — no deletion/punish)");
    CHECK(run_verify_scenario("missing", 0, {}) == VERIFIER_UNAVAILABLE,
          "a missing verdict (empty data on op rc 0) -> UNAVAILABLE");
    CHECK(run_verify_scenario("truncated", 0, std::vector<uint8_t>{0x00, 0x00}) == VERIFIER_UNAVAILABLE,
          "a truncated verdict (2 bytes) -> UNAVAILABLE");
    CHECK(run_verify_scenario("oversized", 0, std::vector<uint8_t>(8, 0)) == VERIFIER_UNAVAILABLE,
          "an oversized verdict (8 bytes) -> UNAVAILABLE");
    CHECK(run_verify_scenario("unknown", 0, le32(9)) == VERIFIER_UNAVAILABLE,
          "an unknown verdict code (9, outside [0,5]) -> UNAVAILABLE");
  }

  {
    const std::string b = "/tmp/spc_pc_f2_recon_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "three-output-spend variant-reconnect daemon bound its sockets");
    std::atomic<bool> stop{false};
    std::thread mt(verify_server, mfd, &stop);
    std::thread vt(verify_drop_then_valid_server, vfd, &stop);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3u, 1, 3);
      CHECK(c.ok(), "three-output-spend variant-reconnect: client attached");
      const std::array<uint8_t, 292> hdr{};
      const std::array<uint8_t, 32> cum{}, gid{};
      const std::array<uint8_t, 48> groot{};
      const std::vector<uint8_t> agg(64, 0);
      const int32_t v = c.Verify(1, hdr, 1, cum, groot, gid, agg);
      CHECK(v == 0,
            "verify recovers across a mid-flight drop and returns the verdict (contract enforced post-reconnect)");
    }
    stop.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    mt.join();
    vt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    const std::string b = "/tmp/spc_pc_f2_proto_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "three-output-spend variant-proto daemon bound its sockets");
    std::atomic<bool> stop{false};
    std::thread mt(verify_proto_v2_server, mfd, &stop);
    std::thread vt(verify_server, vfd, &stop);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      ProverClient c(3u, 1, 3);
      CHECK(c.ok(), "three-output-spend variant-proto: client attached (OP_VK still matches)");
      uint32_t got = 0, want = 0;
      const bool match = c.PreflightProtoVersion(got, want);
      CHECK(!match && got == 2u && want == kFoldProtocolVersion,
            "a v2 daemon fails the proto handshake explicitly (got 2, want 3) — no silent old-format parse");
    }
    stop.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    mt.join();
    vt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    const std::string b = "/tmp/spc_pc_unpinned_" + std::to_string(getpid()) + ".sock";
    const int mfd = bind_listen(b), vfd = bind_listen(b + ".verify");
    CHECK(mfd >= 0 && vfd >= 0, "unpinned-vk daemon bound its sockets");
    std::atomic<bool> stop{false};
    std::thread mt(verify_server, mfd, &stop);
    std::thread vt(verify_server, vfd, &stop);
    ::setenv("SPECIE_PROVERD_SOCKET", b.c_str(), 1);
    {
      // Ring depth 99 has no pinned fold VK; CheckVerifyVk must fail closed.
      ProverClient c(3u, 1, 99u);
      CHECK(!c.ok(), "unpinned ring_depth must fail closed in CheckVerifyVk");
    }
    stop.store(true);
    ::shutdown(mfd, SHUT_RDWR);
    ::close(mfd);
    ::shutdown(vfd, SHUT_RDWR);
    ::close(vfd);
    mt.join();
    vt.join();
    ::unlink(b.c_str());
    ::unlink((b + ".verify").c_str());
  }

  {
    pid_t child = ::fork();
    if (child == 0) {
      ::signal(SIGTERM, SIG_IGN);
      ::sleep(120);
      _exit(0);
    }
    CHECK(child > 0, "forked a SIGTERM-ignoring child to stand in for a hung daemon");
    const auto t0 = std::chrono::steady_clock::now();
    const int st = reap_owned_daemon(static_cast<long>(child), 1, 1);
    const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    CHECK(secs < 6.0,
          "reap RETURNED promptly (bounded ~grace+sigterm_grace) instead of blocking on the child's "
          "full lifetime — the old unbounded waitpid(pid,0) would wait out the child's 120 s sleep");
    CHECK(st >= 0 && WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL,
          "the hung child was ESCALATED to SIGKILL (SIGTERM was ignored, so only SIGKILL could reap it)");
    std::fprintf(stderr, "  (hung-daemon reap returned in %.2fs via SIGKILL)\n", secs);

    pid_t good = ::fork();
    if (good == 0) {
      _exit(0);
    }
    CHECK(good > 0, "forked a cooperative child that exits immediately");
    const auto t1 = std::chrono::steady_clock::now();
    const int st2 = reap_owned_daemon(static_cast<long>(good), 3, 1);
    const double secs2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
    CHECK(secs2 < 2.0 && st2 >= 0 && WIFEXITED(st2),
          "a cooperative child is reaped fast by clean exit (no escalation)");
    std::fprintf(stderr, "  (cooperative reap returned in %.2fs)\n", secs2);
  }

#if defined(__APPLE__)
  {
    pid_t daemon = ::fork();
    if (daemon == 0) {
      ::sleep(120);
      _exit(0);
    }
    CHECK(daemon > 0, "forked a stand-in daemon");

    pid_t node = ::fork();
    if (node == 0) {
      ::usleep(300000);
      _exit(0);
    }

    pid_t mon = ::fork();
    if (mon == 0) {
      WatchParentThenKillDaemon(node, daemon);
      _exit(0);
    }

    int st = 0;
    bool reaped = false;
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(3);
    while (std::chrono::steady_clock::now() < deadline) {
      if (::waitpid(daemon, &st, WNOHANG) == daemon) {
        reaped = true;
        break;
      }
      ::usleep(20000);
    }
    CHECK(reaped, "the watchdog reaped the daemon after the node died (not left orphaned on the socket)");
    CHECK(reaped && WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL,
          "the daemon was SIGKILLed by the watchdog, not left to self-exit");
    if (!reaped) {
      ::kill(daemon, SIGKILL);
      ::waitpid(daemon, &st, 0);
    }
    int junk;
    ::waitpid(node, &junk, 0);
    ::waitpid(mon, &junk, 0);
    std::fprintf(stderr, "  (macOS watchdog reaped the daemon via SIGKILL on node death)\n");
  }
#endif

  if (g_fail) {
    std::fprintf(stderr, "\nprover_client_reconnect_test: %d FAILED\n", g_fail);
    return 1;
  }
  std::fprintf(stderr, "\nprover_client_reconnect_test: OK\n");
  return 0;
}
