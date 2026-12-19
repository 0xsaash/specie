// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests keys/highwater, the persisted anti-rollback state.
// Covers the serialize/deserialize round-trip, the wallet-level keyed MAC (seed-bound, rejects
// forged or tampered files), strict framing, and the monotonic raise that never lowers a mark.
// The MAC defends against a forged high high-water mark (address bricking) and a rewind.
// A present but invalid file makes the loader throw (fail closed); only a missing file reads as
// absent, so truncating the file cannot erase the anti-rollback floor.

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <functional>
#include <string>
#include <unistd.h>
#include <vector>

#include "test_util.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/highwater.h"
#include "specie/wallet/wallet_mac.h"

using namespace specie::wallet;
namespace fs = std::filesystem;

static std::function<Seed(const Path&)> seed_maker(uint8_t tag) {
  return [tag](const Path& p) -> Seed {
    Seed s{};
    s[0] = tag;
    s[1] = uint8_t(p.change);
    s[2] = uint8_t(p.index);
    s[3] = uint8_t(p.leaf);
    return s;
  };
}

int main() {
  auto A = seed_maker(0x11);
  auto B = seed_maker(0x22);

  HighWater h;
  h.birthday = 100;
  h.last_scanned_height = 5000;
  h.last_scanned_hash[0] = 0xAB;
  h.raise(0, 0, 42);
  h.raise(0, 5, 7);
  h.raise(1, 0, 3);

  const auto blob = highwater_serialize(h, A);
  auto back = highwater_deserialize(blob, A);
  CHECK_MSG(back.has_value() && *back == h, "highwater round-trips (serialize -> deserialize == original)");
  CHECK_MSG(back && back->high_water_for(0, 0) == 42 && back->high_water_for(0, 5) == 7,
            "per-address high-water preserved");
  CHECK_MSG(back && back->high_water_for(9, 9) == 0, "unknown address -> 0");
  CHECK_MSG(back && back->birthday == 100 && back->last_scanned_height == 5000,
            "birthday + last_scanned_tip preserved (the freshness proof)");

  {
    HighWater limits;
    limits.raise(0, 0, LEAF_CAPACITY);
    limits.raise(1, 0, 0);
    const auto valid = highwater_serialize(limits, A);
    CHECK_MSG(highwater_deserialize(valid, A) == limits, "zero and fully exhausted cursors remain representable");
    constexpr size_t first_record = 8 + 8 + 8 + Hash{}.size() + 4;
    constexpr size_t record_size = 4 + 4 + 8;
    auto bad_field = [&](size_t offset, uint8_t value) {
      auto bytes = valid;
      CHECK(wallet_mac_verify_strip(bytes, A));
      bytes.at(offset) = value;
      wallet_mac_append(bytes, A);
      return !highwater_deserialize(bytes, A);
    };
    CHECK_MSG(bad_field(first_record + record_size, 0),
              "a second cursor cannot replace the earlier floor for an address");
    CHECK_MSG(bad_field(first_record, 2), "an unknown address branch is refused");
    CHECK_MSG(bad_field(first_record + 8, 1), "a cursor beyond the exhausted tree is refused");
  }

  CHECK_MSG(!highwater_deserialize(blob, B).has_value(),
            "wrong seed -> MAC verify fails -> nullopt (the file is seed-bound)");

  {
    auto f = blob;
    f[20] ^= 0x01;
    CHECK_MSG(!highwater_deserialize(f, A).has_value(), "tampered body (forged high / rewind) -> MAC rejects");
  }
  {
    auto f = blob;
    f.back() ^= 0x01;
    CHECK_MSG(!highwater_deserialize(f, A).has_value(), "tampered MAC -> rejected");
  }
  {
    auto f = blob;
    f[0] ^= 0x01;
    CHECK_MSG(!highwater_deserialize(f, A).has_value(), "bad magic -> rejected");
  }

  CHECK_MSG(!highwater_deserialize(std::vector<uint8_t>(blob.begin(), blob.end() - 1), A).has_value(),
            "truncated -> rejected");
  {
    auto ex = blob;
    ex.push_back(0);
    CHECK_MSG(!highwater_deserialize(ex, A).has_value(), "trailing byte -> rejected (no partial trust)");
  }

  {
    namespace fs = std::filesystem;
    const fs::path dir = fs::temp_directory_path() / ("hw-h3-" + std::to_string(::getpid()));
    fs::create_directories(dir);
    const std::string good = (dir / "highwater").string();
    const std::string missing = (dir / "does-not-exist").string();
    auto loads = [&](const std::string& p) -> int {
      try {
        return highwater_load(p, A).has_value() ? 1 : 0;
      } catch (const std::exception&) {
        return -1;
      }
    };
    CHECK_MSG(loads(missing) == 0, "absent highwater -> nullopt (fresh), no throw");
    highwater_store(good, h, A);
    CHECK_MSG(loads(good) == 1, "a valid highwater file loads");
    {
      std::vector<uint8_t> raw;
      {
        std::ifstream f(good, std::ios::binary);
        raw.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
      }
      raw.pop_back();
      {
        std::ofstream f(good, std::ios::binary | std::ios::trunc);
        f.write(reinterpret_cast<const char*>(raw.data()), std::streamsize(raw.size()));
      }
    }
    CHECK_MSG(loads(good) == -1, "present-but-corrupt highwater -> THROWS (was: nullopt = fail-open floor erasure)");
    fs::remove_all(dir);
  }

  HighWater m;
  CHECK_MSG(m.raise(0, 0, 5) && m.high_water_for(0, 0) == 5, "raise: sets 5");
  CHECK_MSG(!m.raise(0, 0, 3) && m.high_water_for(0, 0) == 5, "raise: 3 < 5 -> NO change (never lowers)");
  CHECK_MSG(m.raise(0, 0, 9) && m.high_water_for(0, 0) == 9, "raise: 9 > 5 -> raises to 9");

  fs::path dir = fs::temp_directory_path() / ("specie_hw_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const std::string path = (dir / "highwater").string();
  CHECK_MSG(!highwater_load(path, A).has_value(), "absent file -> nullopt (fresh-restore gate)");
  highwater_store(path, h, A);
  auto loaded = highwater_load(path, A);
  CHECK_MSG(loaded.has_value() && *loaded == h, "store -> load round-trips on disk");
  for (const auto& [branch, floor] :
       {std::pair<uint32_t, uint64_t>{2, 0}, std::pair<uint32_t, uint64_t>{0, LEAF_CAPACITY + 1}}) {
    auto invalid = h;
    invalid.raise(branch, 0, floor);
    bool refused = false;
    try {
      highwater_store(path, invalid, A);
    } catch (const std::invalid_argument&) {
      refused = true;
    }
    CHECK_MSG(refused && highwater_load(path, A) == h, "invalid state cannot overwrite the saved signing floors");
  }
  bool foreign_threw = false;
  try {
    (void)highwater_load(path, B);
  } catch (const std::exception&) {
    foreign_threw = true;
  }
  CHECK_MSG(foreign_threw, "on-disk file under a DIFFERENT seed -> THROWS (fail closed; was: nullopt fail-open)");
  fs::remove_all(dir);

  TU_DONE();
}
