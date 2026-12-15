// Death tests for the always-on guards in the vendored XMSS and wallet headers.
// The signer and keygen primitives protect consensus and memory-safety invariants with SPECIE_ENSURE
// (log and abort) rather than assert(), which NDEBUG removes. Each case forks a child and requires
// it to die by SIGABRT, which shows the guard fires rather than merely not firing on valid input.
// Build with -DNDEBUG on purpose: that is the configuration where a plain assert() would vanish.
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <sys/wait.h>
#include <unistd.h>

#include "wots_wallet.hpp"
using specie_core::W12;

static int passed = 0;

static void expect_abort(const char* what, const std::function<void()>& f) {
  fflush(nullptr);
  pid_t pid = fork();
  if (pid == 0) {
    if (!freopen("/dev/null", "w", stderr)) {
    }
    f();
    _exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  const bool aborted = WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
  if (!aborted) {
    std::fprintf(stderr, "FAIL: %s — child did NOT abort (guard is a no-op?)\n", what);
    std::exit(1);
  }
  std::printf("  OK   %s (child aborted, as required)\n", what);
  passed++;
}

static void req(bool cond, const char* what) {
  if (!cond) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
  std::printf("  OK   %s\n", what);
  passed++;
}

static void expect_ok(const char* what, const std::function<void()>& f) {
  fflush(nullptr);
  pid_t pid = fork();
  if (pid == 0) {
    f();
    _exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  const bool clean = WIFEXITED(status) && WEXITSTATUS(status) == 0;
  if (!clean) {
    std::fprintf(stderr, "FAIL: %s — valid op aborted (guard false-fires)\n", what);
    std::exit(1);
  }
  std::printf("  OK   %s (valid op did not abort)\n", what);
  passed++;
}

int main() {
  const W12 sk{11, 22, 33, 44, 55, 66, 77, 88, 99, 111, 122, 133};
  const specie_xmss::KpSeed kp{7, 13, 23, 41};
  const W12 msg{3, 9, 27, 81, 5, 15, 45, 135, 7, 21, 63, 189};
  std::array<uint8_t, 64> bip39{};
  for (int i = 0; i < 64; i++)
    bip39[i] = (uint8_t)(i + 1);

  expect_ok("Bds ctor accepts a valid (h,k)", [&] { specie_xmss::Bds b(6, 2, sk, kp); });
  expect_abort("Bds ctor rejects k > h", [&] { specie_xmss::Bds b(4, 6, sk, kp); });
  expect_abort("Bds ctor rejects k < 2", [&] { specie_xmss::Bds b(4, 0, sk, kp); });
  expect_abort("Bds ctor rejects (h-k) odd", [&] { specie_xmss::Bds b(5, 2, sk, kp); });
  expect_abort("Bds ctor rejects h > 32", [&] { specie_xmss::Bds b(40, 2, sk, kp); });

  expect_abort("Bds::sign aborts on an exhausted address", [&] {
    specie_xmss::Bds b(4, 2, sk, kp);
    for (int i = 0; i < 16; i++)
      b.sign(msg);
    b.sign(msg);
  });

  {
    specie_xmss::Bds b(4, 2, sk, kp);
    const auto digits = specie_wots::message_digits(msg);
    bool all = true;
    uint32_t last = 0;
    for (uint32_t i = 0; i < 16; i++) {
      const auto s = b.sign(msg);
      all = all && s.leaf_index == i &&
            specie_xmss::verify(b.root, s.wots.sigma, s.wots.kp, s.auth, s.kp_tree, s.leaf_index, digits);
      last = s.leaf_index;
    }
    req(all && last == 15 && b.leaf_idx == 16, "Bds h=4 signs all 16 leaves and each, including leaf 15, verifies");
  }

  expect_ok("skip_to forward is accepted", [&] {
    specie_xmss::Bds b(6, 2, sk, kp);
    b.skip_to(10);
  });
  expect_abort("skip_to rejects a backward target", [&] {
    specie_xmss::Bds b(6, 2, sk, kp);
    b.skip_to(10);
    b.skip_to(5);
  });
  expect_abort("skip_to rejects at-or-beyond capacity", [&] {
    specie_xmss::Bds b(6, 2, sk, kp);
    b.skip_to((uint64_t)1 << 6);
  });

  expect_abort("auth_path aborts on leaf >= 2^h", [&] {
    auto tree = specie_xmss::keygen(6, sk, kp);
    (void)specie_xmss::auth_path(6, tree.first, kp, (uint32_t)1 << 6);
  });
  expect_abort("sign_wire aborts on leaf_index >= 2^H (before building the tree)",
               [&] { (void)specie_xmss::sign_wire(sk, kp, (uint32_t)1 << specie_xmss::H, msg); });

  expect_ok("derive_address_seed accepts in-range axes",
            [&] { (void)specie_wots::wallet::derive_address_seed(bip39, 0, 1, 0); });
  expect_abort("derive_address_seed aborts on account >= p",
               [&] { (void)specie_wots::wallet::derive_address_seed(bip39, specie_core::KB::P, 0, 0); });
  expect_abort("derive_address_seed aborts on change > 1",
               [&] { (void)specie_wots::wallet::derive_address_seed(bip39, 0, 2, 0); });
  expect_abort("derive_address_seed aborts on address_index >= p",
               [&] { (void)specie_wots::wallet::derive_address_seed(bip39, 0, 0, specie_core::KB::P); });

  {
    specie_xmss::Bds b(6, 2, sk, kp);
    for (int i = 0; i < 7; i++)
      b.advance();
    const std::vector<uint8_t> good = b.save();
    specie_xmss::Bds ctl;
    req(specie_xmss::Bds::load(good, ctl), "control: a genuine BDS state loads");

    std::vector<uint8_t> bad = good;
    const size_t off = 149 + 96 * 6;
    uint32_t v = 0;
    for (int j = 0; j < 4; j++)
      v |= (uint32_t)bad[off + j] << (8 * j);
    v += 99;
    for (int j = 0; j < 4; j++)
      bad[off + j] = (uint8_t)(v >> (8 * j));
    specie_xmss::Bds t;
    req(!specie_xmss::Bds::load(bad, t),
        "Bds::load rejects sum(stackusage) != stack_len (crash guard; was a wild OOB read)");
  }

  std::printf("==== check_xmss_robustness: %d passed, 0 failed (guards are always-on and fire) ====\n", passed);
  return 0;
}
