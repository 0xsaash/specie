// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the leaf cursor rule wr:cursor and multi-device leaf ranges wr:multidevice.
// A one-time-signature leaf consumed twice discloses its key and, because the auth path is public,
// forfeits every coin at the address, so leaf state must never repeat.
// The rule under test is next = max(range.lo, highest bound in range + 1, handle cursor): a
// maximum, since each argument is a lower bound on what is already consumed. Most assertions
// therefore check refusal (no range, exhaustion, no wrap) rather than selection.
// Also covers the raw signer ABI skip_to fence contract on the mock, disjoint device ranges,
// and carving a range for a second device at enrollment.

#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/abi.h"
#include "specie/wallet/specie_wallet.h"

#include <filesystem>
#include <unistd.h>

#include "mock_abi.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/key_manager.h"
#include "test_util.h"

using namespace specie::wallet;

namespace {
bool throws_no_range(const LeafRange& r, std::optional<uint64_t> b, std::optional<uint64_t> h) {
  try {
    next_leaf(r, b, h);
    return false;
  } catch (const NoLeafRange&) {
    return true;
  } catch (...) {
    return false;
  }
}
bool throws_exhausted(const LeafRange& r, std::optional<uint64_t> b, std::optional<uint64_t> h) {
  try {
    next_leaf(r, b, h);
    return false;
  } catch (const LeafRangeExhausted&) {
    return true;
  } catch (...) {
    return false;
  }
}
}

int main() {
  {
    uint8_t seed[48]{};
    seed[0] = 0x5A;
    uint8_t owner[48]{};
    void* h = nullptr;
    CHECK_MSG(specie_xmss_keygen(seed, owner, &h) == SPECIE_SIG_VALID && h != nullptr, "mock keygen");
    CHECK_MSG(specie_xmss_skip_to(h, 7) == SPECIE_SIG_VALID && specie_xmss_cursor(h) == 7, "forward skip accepted");
    CHECK_MSG(specie_xmss_skip_to(h, 7) == SPECIE_SIG_INVALID,
              "skip_to == cursor is REFUSED with INVALID (0), not an OK no-op");
    CHECK_MSG(specie_xmss_cursor(h) == 7, "cursor untouched by the refused same-as-cursor skip");
    CHECK_MSG(specie_xmss_skip_to(h, 3) == SPECIE_SIG_INVALID,
              "backward skip refused with INVALID (0), not an error code");
    CHECK_MSG(specie_xmss_cursor(h) == 7, "cursor untouched by the refused backward skip");
    CHECK_MSG(specie_xmss_skip_to(h, uint64_t(1) << 16) == SPECIE_SIG_INVALID,
              "at-capacity skip refused with INVALID (0)");
    CHECK_MSG(specie_xmss_cursor(h) == 7, "cursor untouched by the refused at-capacity skip");
    CHECK_MSG(specie_xmss_skip_to(nullptr, 8) < 0, "null handle is an ERROR (<0), distinct from a refused target");
    size_t need = 0;
    CHECK_MSG(specie_xmss_state_save(h, nullptr, &need) == SPECIE_SIG_VALID && need > 1, "state_save sizing call");
    uint8_t one[1];
    size_t got = 1;
    CHECK_MSG(specie_xmss_state_save(h, one, &got) == SPECIE_SIG_EINVAL && got == need,
              "state_save into a short buffer -> EINVAL (-1), *len = required size");
    size_t sgot = 1;
    CHECK_MSG(specie_xmss_sign(h, seed, one, &sgot) == SPECIE_SIG_EINVAL && sgot == SPECIE_SIG_BYTES,
              "sign into a short buffer -> EINVAL (-1), *len = 7192");
    specie_xmss_free(h);
  }

  {
    const auto dir = std::filesystem::temp_directory_path() / ("specie-exhaustion-" + std::to_string(::getpid()));
    std::filesystem::create_directories(dir);
    const Bip39Seed seed{};
    OwnerRoot owner{};
    {
      auto km = KeyManager::open(dir.string(), seed, 0);
      XmssTree original(km.derive_path_seed(0, 0));
      owner = original.root();
      const uint64_t before = mock::xmss_sign_calls();
      Msg payment{};
      payment[0] = 1;
      original.sign_at(LEAF_CAPACITY - 1, payment, [](const auto&) {});
      CHECK(mock::xmss_sign_calls() == before + 1);

      RecoveryResult recovery;
      recovery.leaf_fence[{0, 0, 0}] = LEAF_CAPACITY;
      (void)km.tree_for(0, 0);
      set_crash_hook([](const char* point) {
        if (std::string(point) == "pre_rename")
          throw std::runtime_error("injected tree checkpoint failure");
      });
      bool write_failed = false;
      try {
        km.adopt_recovered(recovery);
      } catch (const std::runtime_error&) {
        write_failed = true;
      }
      clear_crash_hook();
      CHECK(write_failed && km.leaves_remaining_at(0, 0) == 0);
      km.adopt_recovered(recovery);
      CHECK_MSG(mock::xmss_sign_calls() == before + 1, "recovering the final leaf must make zero signing calls");
      CHECK(km.leaves_remaining_at(0, 0) == 0);
    }
    {
      auto reopened = KeyManager::open(dir.string(), seed, 0);
      CHECK(reopened.tree_for(0, 0).root() == owner);
      CHECK(reopened.tree_for(0, 0).cursor() == LEAF_CAPACITY);
      CHECK(!reopened.apply_leaf_fence(0, 0, LEAF_CAPACITY - 1));
      CHECK(reopened.leaves_remaining_at(0, 0) == 0);
    }
    std::filesystem::remove_all(dir);
  }

  CHECK_MSG(throws_no_range(LeafRange{0, 0}, std::nullopt, std::nullopt),
            "empty range refuses (never defaults to the whole tree)");
  CHECK_MSG(throws_no_range(LeafRange{5, 5}, 3, 3), "degenerate lo==hi refuses");
  CHECK_MSG(throws_no_range(LeafRange{9, 4}, std::nullopt, std::nullopt), "inverted range refuses");
  {
    std::vector<RangeRecord> recs{{"phoneA", 0, {0, 100}}};
    bool refused = false;
    try {
      range_for(recs, "phoneB", 0);
    } catch (const NoLeafRange&) {
      refused = true;
    }
    CHECK_MSG(refused, "a device with no record for the branch refuses (un-enrolled second phone)");
    bool refused_branch = false;
    try {
      range_for(recs, "phoneA", 1);
    } catch (const NoLeafRange&) {
      refused_branch = true;
    }
    CHECK_MSG(refused_branch, "enrolled on branch 0 does NOT grant branch 1");
    CHECK_MSG(range_for(recs, "phoneA", 0).lo == 0 && range_for(recs, "phoneA", 0).hi == 100,
              "the device's own record is found");
  }

  const LeafRange r{100, 200};
  CHECK_MSG(next_leaf(r, std::nullopt, std::nullopt) == 100, "fresh device starts at its range floor");
  CHECK_MSG(next_leaf(r, 149, std::nullopt) == 150, "highest bound + 1 (the binding IS the cursor record)");
  CHECK_MSG(next_leaf(r, std::nullopt, 175) == 175, "handle cursor alone is honoured");
  CHECK_MSG(next_leaf(r, 120, 175) == 175, "handle AHEAD of bindings wins (post-skip_to)");
  CHECK_MSG(next_leaf(r, 180, 175) == 181, "bindings AHEAD of handle win (restored/rebuilt handle)");
  CHECK_MSG(next_leaf(r, 5, 7) == 100, "stale bindings/handle BELOW the floor never lower the cursor");
  CHECK_MSG(next_leaf(r, std::nullopt, 0) == 100, "a zeroed handle cursor cannot drag us to leaf 0");

  CHECK_MSG(next_leaf(r, 198, std::nullopt) == 199, "last leaf in range is usable");
  CHECK_MSG(throws_exhausted(r, 199, std::nullopt), "past the last leaf refuses (no wrap into the next device)");
  CHECK_MSG(throws_exhausted(r, std::nullopt, 200), "handle at hi refuses");
  CHECK_MSG(throws_exhausted(r, std::nullopt, 100000), "handle beyond capacity refuses");
  CHECK_MSG(throws_exhausted(LeafRange{0, LEAF_CAPACITY}, LEAF_CAPACITY - 1, std::nullopt),
            "the very top of the tree refuses rather than wrapping to 0");
  CHECK_MSG(next_leaf(LeafRange{0, LEAF_CAPACITY}, LEAF_CAPACITY - 2, std::nullopt) == LEAF_CAPACITY - 1,
            "the final leaf of a full-tree range is still usable");

  {
    const LeafRange a{0, 32768}, b{32768, 65536};
    for (uint64_t used = 0; used < 5; ++used) {
      const uint64_t na = next_leaf(a, used, std::nullopt);
      const uint64_t nb = next_leaf(b, std::nullopt, std::nullopt);
      CHECK_MSG(na != nb, "partitioned devices with disjoint ranges never choose the same leaf");
      CHECK_MSG(a.contains(na) && b.contains(nb), "each stays inside its own range");
    }
  }

  {
    const std::vector<RangeRecord> solo{{"phoneA", 0, {0, 65536}}};

    const auto g = carve_range(solo, "phoneA", "phoneB", 0, 10, SWEEP_LEAF_BEGIN - 32768);
    CHECK_MSG(g.grantee.device_id == "phoneB" && g.grantee.range.lo == 32768 &&
                  g.grantee.range.hi == DISASTER_LEAF_BEGIN,
              "grantee receives the normal slice and sweep tail, with no disaster leaves");
    CHECK_MSG(g.granter_effective_after.range.lo == 0 && g.granter_effective_after.range.hi == 32768,
              "granter keeps the bottom, including its cursor (its EFFECTIVE interval; the record is not rewritten)");
    CHECK_MSG(!(g.grantee.range.lo < g.granter_effective_after.range.hi &&
                g.granter_effective_after.range.lo < g.grantee.range.hi),
              "the two effective intervals are DISJOINT");
    const std::vector<RangeRecord> after{solo[0], g.grantee};
    CHECK_MSG(effective_range(after, "phoneA", 0).lo == 0 && effective_range(after, "phoneA", 0).hi == 32768,
              "the granter's EFFECTIVE interval is its record minus the nested grant");
    CHECK_MSG(effective_range(after, "phoneB", 0).lo == 32768 &&
                  effective_range(after, "phoneB", 0).hi == DISASTER_LEAF_BEGIN,
              "the grantee's effective interval is its record");
    CHECK_MSG(!ranges_conflict(after[0], after[1]), "a record NESTED in another is a grant, not a conflict");
    CHECK_MSG(ranges_conflict(RangeRecord{"phoneA", 0, {0, 100}}, RangeRecord{"phoneC", 0, {50, 150}}),
              "a PARTIAL overlap is a conflict");
    CHECK_MSG(ranges_conflict(RangeRecord{"phoneA", 0, {0, 100}}, RangeRecord{"phoneC", 0, {0, 100}}),
              "two devices with the SAME interval conflict (two whole-tree self-claims)");
    CHECK_MSG(ranges_conflict(RangeRecord{"phoneA", 0, {0, 100}}, RangeRecord{"phoneA", 0, {0, 90}}),
              "one device with two OVERLAPPING intervals conflicts (a rewrite: write-once)");
    CHECK_MSG(!ranges_conflict(RangeRecord{"phoneA", 0, {10, 20}}, RangeRecord{"phoneA", 0, {30, 40}}),
              "one device with two DISJOINT records is two grants (partitioned granters), not a conflict");
    const std::vector<RangeRecord> twice{{"phoneB", 0, {0, 65536}},
                                         {"phoneC", 0, {32768, 65536}},
                                         {"phoneA", 0, {40000, 65536}},
                                         {"phoneA", 0, {30000, 32768}}};
    CHECK_MSG(effective_range(twice, "phoneA", 0).lo == 30000 && effective_range(twice, "phoneA", 0).hi == 32768,
              "a device holding two grants signs in the LOWEST one (deterministic across replica orders)");
    CHECK_MSG(effective_range(twice, "phoneB", 0).hi == 30000 && effective_range(twice, "phoneC", 0).hi == 40000,
              "each granter's effective interval excludes the slice it granted");
    CHECK_MSG(signing_range(twice, "phoneA", 0, 0).lo == 30000, "cursor 0: signs in the lowest grant");
    CHECK_MSG(signing_range(twice, "phoneA", 0, 31000).lo == 30000, "cursor inside the lowest grant: stays there");
    CHECK_MSG(signing_range(twice, "phoneA", 0, 32768).lo == 40000,
              "cursor past the lowest grant: the higher grant, not EXHAUSTED");
    CHECK_MSG(signing_range(twice, "phoneA", 0, 40005).lo == 40000, "cursor inside the higher grant: stays there");
    bool exhausted = false;
    try {
      signing_range(twice, "phoneA", 0, 65536);
    } catch (const LeafRangeExhausted&) {
      exhausted = true;
    }
    CHECK_MSG(exhausted, "cursor past every grant: EXHAUSTED (never wraps)");
    bool none = false;
    try {
      signing_range(twice, "phoneZ", 0, 0);
    } catch (const NoLeafRange&) {
      none = true;
    }
    CHECK_MSG(none, "no record at all: NoLeafRange (un-enrolled), not exhausted");
    const auto ivs = effective_ranges(twice, "phoneA", 0);
    CHECK_MSG(ivs.size() == 2 && ivs[0].lo == 30000 && ivs[1].lo == 40000,
              "effective_ranges lists every grant, lowest first");
    CHECK_MSG(carve_range(twice, "phoneA", "phoneD", 0, 40005, 100).grantee.range.lo == SWEEP_LEAF_BEGIN - 100,
              "a granter with several grants carves from the one it currently signs in (the cursor's)");
    CHECK_MSG(!ranges_conflict(RangeRecord{"phoneA", 0, {0, 100}}, RangeRecord{"phoneC", 1, {0, 100}}),
              "different branches never conflict");
    const std::vector<RangeRecord> chain{{"phoneA", 0, {0, 65536}},
                                         {"phoneB", 0, {32768, 65536}},
                                         {"phoneC", 0, {40000, 65536}}};
    CHECK_MSG(effective_range(chain, "phoneA", 0).hi == 32768 && effective_range(chain, "phoneB", 0).lo == 32768 &&
                  effective_range(chain, "phoneB", 0).hi == 40000 && effective_range(chain, "phoneC", 0).lo == 40000,
              "a grant chain: A keeps [0,32768), B keeps [32768,40000), C holds [40000,65536)");
    const auto g4 = carve_range(chain, "phoneB", "phoneD", 0, 33000, 1000);
    CHECK_MSG(g4.grantee.range.lo == 39000 && g4.grantee.range.hi == 40000,
              "B carves from the top of its EFFECTIVE interval, below C's grant");
    const std::vector<RangeRecord> equal{{"phoneA", 0, {0, 100}}, {"phoneB", 0, {0, 100}}};
    CHECK_MSG(effective_range(equal, "phoneA", 0).hi == 100,
              "an EQUAL interval is not a nest: the effective interval stays the record (ranges_conflict reports it)");

    auto refuses =
        [&](const std::vector<RangeRecord>& c, const char* gr, const char* ge, uint32_t br, uint64_t cur, uint64_t n) {
          try {
            carve_range(c, gr, ge, br, cur, n);
            return false;
          } catch (const UngrantableRange&) {
            return true;
          } catch (const NoLeafRange&) {
            return true;
          } catch (...) {
            return false;
          }
        };
    const std::vector<RangeRecord> old_tail{{"phoneB", 0, {64512, 65536}}};
    CHECK_MSG(signing_range(old_tail, "phoneB", 0, 0).lo == 64512 && refuses(old_tail, "phoneB", "peer", 0, 0, 1),
              "an existing recovery-band grant stays at its recorded indices and has no normal leaves to grant");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 0, SWEEP_LEAF_BEGIN, 1),
              "a cursor already in the sweep band cannot delegate fresh normal leaves");
    CHECK_MSG(refuses(solo, "phoneA", "phoneA", 0, 10, 100), "self-assignment is REFUSED");
    CHECK_MSG(refuses(solo, "phoneZ", "phoneB", 0, 10, 100),
              "a device with no range cannot grant authority it does not hold");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 0, 40000, 32768),
              "a carve reaching AT/BELOW the cursor is REFUSED (those leaves may be spent)");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 0, 10, 65536),
              "granting the whole range is REFUSED (granter must keep unconsumed leaves)");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 0, 10, 0), "a zero-leaf grant is REFUSED");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 1, 10, 100),
              "granting on a branch the granter holds no range for is REFUSED");
    CHECK_MSG(refuses(solo, "phoneA", "phoneB", 0, SWEEP_LEAF_BEGIN - 32768, 32768),
              "split == cursor is REFUSED (that leaf is the next to be consumed)");
    CHECK_MSG(!refuses(solo, "phoneA", "phoneB", 0, SWEEP_LEAF_BEGIN - 32769, 32768),
              "split one above the cursor is allowed");

    const std::vector<RangeRecord> both{{"phoneA", 0, {0, 32768}}, {"phoneB", 0, {32768, 65536}}};
    CHECK_MSG(refuses(both, "phoneA", "phoneB", 0, 10, 1000),
              "re-granting to an already-enrolled device is REFUSED (write-once)");
    const auto g3 = carve_range(both, "phoneA", "phoneC", 0, 10, 1000);
    CHECK_MSG(g3.grantee.range.lo == 31768 && g3.grantee.range.hi == 32768,
              "a third device is carved from the granter's OWN remainder");
    CHECK_MSG(g3.grantee.range.hi <= 32768, "and never reaches into phoneB's interval");
  }

  std::printf("\n== tier2_restore_leaf_fence: safety stride and reserve clamping ==\n");
  {
    const uint64_t normal_cap = SWEEP_LEAF_BEGIN;
    const uint64_t reserve_cap = DISASTER_LEAF_BEGIN - TIER2_RESTORE_MIN_SWEEP_LEAVES;
    CHECK_MSG(tier2_restore_leaf_fence(0) == TIER2_RESTORE_LEAF_STRIDE,
              "zero on-chain spends jumps to +1024 (clears expired unconfirmed leaves)");
    CHECK_MSG(tier2_restore_leaf_fence(3) == 3 + TIER2_RESTORE_LEAF_STRIDE, "observed chain floor 3 jumps to 1027");
    CHECK_MSG(tier2_restore_leaf_fence(normal_cap - 100) == normal_cap,
              "stride clamps at SWEEP_LEAF_BEGIN (preserves full sweep reserve)");
    CHECK_MSG(tier2_restore_leaf_fence(normal_cap) == normal_cap + TIER2_RESTORE_RESERVE_STRIDE,
              "inside sweep reserve uses smaller +64 reserve stride");
    CHECK_MSG(tier2_restore_leaf_fence(reserve_cap - 10) == reserve_cap,
              "reserve stride clamps to preserve minimum sweep leaves");
    CHECK_MSG(tier2_restore_leaf_fence(reserve_cap + 5) == reserve_cap + 5,
              "last few emergency sweep leaves are preserved untouched");
    CHECK_MSG(tier2_restore_leaf_fence(LEAF_CAPACITY) == LEAF_CAPACITY,
              "already-exhausted floor stays at LEAF_CAPACITY");
    CHECK_MSG(tier2_restore_leaf_fence(UINT64_MAX) == UINT64_MAX, "saturated UINT64_MAX floor does not wrap");
  }

  TU_DONE();
}
