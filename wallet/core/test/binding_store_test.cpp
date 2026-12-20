// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Local journal framing, seed matching and authenticated record validation.
#include "binding_replay_fixture.h"
#include "test_util.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <unistd.h>

namespace fs = std::filesystem;
using namespace specie::wallet;
using namespace specie::wallet::test;

namespace {
// Tests that change the plaintext must reseal it so they exercise the decoder.
struct JournalFixture {
  std::vector<uint8_t> header;
  std::vector<uint8_t> body;
  explicit JournalFixture(std::vector<uint8_t> bytes) {
    if (!wallet_mac_verify_strip(bytes, seed_for) || bytes.size() < 40)
      throw std::runtime_error("invalid fixture journal");
    header.assign(bytes.begin(), bytes.begin() + 40);
    auto opened = wallet_open({bytes.begin() + 40, bytes.end()}, seed_for, header);
    if (!opened)
      throw std::runtime_error("cannot open fixture journal");
    body = std::move(*opened);
  }
  std::vector<uint8_t> seal(const std::vector<uint8_t>& content) const {
    const auto ciphertext = wallet_seal(content, seed_for, header);
    auto bytes = header;
    bytes.insert(bytes.end(), ciphertext.begin(), ciphertext.end());
    wallet_mac_append(bytes, seed_for);
    return bytes;
  }
};
}

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie-binding-store-" + std::to_string(::getpid()));
  fs::create_directories(dir);
  const auto dig1 = mkdig(1);
  const auto rb = mkreplay(500);

  {
    const auto file = (dir / "conflicts.dat").string();
    BindOnceSigner signer(seed_for, file);
    signer.freeze_conflicts({0}, {{1, 7}});
    BindOnceSigner reopened(seed_for, file);
    CHECK(reopened.frozen_branches().contains(0) && reopened.owner_conflicted(1, 7));
    std::vector<uint8_t> good;
    CHECK(read_file(file, good));
    const JournalFixture fixture(good);
    for (bool duplicate : {false, true}) {
      auto bytes = fixture.body;
      if (duplicate) {
        bytes[bytes.size() - 12] = 2;
        bytes.insert(bytes.end(), fixture.body.end() - 8, fixture.body.end());
      } else {
        bytes[bytes.size() - 8] = 2;
      }
      atomic_write(file, fixture.seal(bytes));
      bool refused = false;
      try {
        BindOnceSigner bad(seed_for, file);
      } catch (const std::runtime_error& e) {
        refused = std::string(e.what()).find("conflict record") != std::string::npos;
      }
      CHECK_MSG(refused, "an authenticated duplicate or invalid frozen address refuses reopen");
    }
  }

  {
    const std::string oldstore = (dir / "bindings_old.dat").string();
    std::vector<uint8_t> v = {'S', 'P', 'C', 'B', 'I', 'N', 'D', '1'};
    auto pu32 = [&](uint32_t x) {
      for (int i = 0; i < 4; i++)
        v.push_back(uint8_t(x >> (8 * i)));
    };
    pu32(0);
    const auto ck = sha256(v);
    v.insert(v.end(), ck.begin(), ck.end());
    {
      std::ofstream f(oldstore, std::ios::binary);
      f.write(reinterpret_cast<const char*>(v.data()), v.size());
    }

    bool refused = false;
    try {
      BindOnceSigner s(seed_for, oldstore);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "an old-magic (non-current) binding store is REFUSED — no migration, single format");
  }

  {
    const std::string fpstore = (dir / "bindings_fp.dat").string();
    {
      BindOnceSigner a(seed_for, fpstore);
      a.adopt_bindings({{Path{0, 0, 3}, Binding{dig1, rb}}});
    }
    {
      char magic[8] = {};
      std::ifstream rf(fpstore, std::ios::binary);
      rf.read(magic, 8);
      CHECK_MSG(std::string(magic, 8) == "SPCBINDE", "a fresh persist writes the fingerprinted magic");
    }
    {
      BindOnceSigner ok(seed_for, fpstore);
      CHECK_MSG(ok.is_bound(Path{0, 0, 3}).has_value(), "same-seed load succeeds (fingerprint matches)");
    }
    bool refused = false;
    try {
      BindOnceSigner bad(seed_for_other, fpstore);
    } catch (const std::exception&) {
      refused = true;
    }
    CHECK_MSG(refused, "different-seed load is REFUSED (was: silently loaded the wrong freeze -> reuse risk)");
  }

  {
    const std::string tstore = (dir / "bindings_tamper.dat").string();
    {
      BindOnceSigner a(seed_for, tstore);
      a.adopt_bindings({{Path{0, 0, 7}, Binding{dig1, rb}}});
    }
    auto slurp = [&] {
      std::ifstream f(tstore, std::ios::binary);
      return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    };
    auto spew = [&](const std::vector<uint8_t>& v) {
      std::ofstream f(tstore, std::ios::binary);
      f.write(reinterpret_cast<const char*>(v.data()), std::streamsize(v.size()));
    };
    const std::vector<uint8_t> good = slurp();

    {
      BindOnceSigner ok(seed_for, tstore);
      CHECK_MSG(ok.is_bound(Path{0, 0, 7}).has_value(), "control: untampered store loads");
    }

    const auto replay_bytes = rb.serialize();
    CHECK_MSG(std::search(good.begin(), good.end(), replay_bytes.begin(), replay_bytes.end()) == good.end(),
              "payment replay details are encrypted on disk");
    const JournalFixture vector(good);
    const auto second = vector.seal(vector.body);
    CHECK_MSG(second != good && JournalFixture(second).body == vector.body,
              "a fresh nonce changes the ciphertext for identical state");
    auto rejects = [&](std::vector<uint8_t> v, const char* what) {
      spew(v);
      bool threw = false;
      try {
        BindOnceSigner b(seed_for, tstore);
      } catch (const std::exception&) {
        threw = true;
      }
      CHECK_MSG(threw, what);
    };
    {
      auto v = good;
      v[8 + 32 + 4] ^= 0x01;
      rejects(v, "tampered body (a self-checksummed record edit) is REJECTED");
    }
    {
      auto v = good;
      v.back() ^= 0x01;
      rejects(v, "tampered MAC trailer is REJECTED");
    }
    {
      auto v = good;
      v.pop_back();
      rejects(v, "truncated store is REJECTED");
    }
    {
      const JournalFixture fixture(good);
      const auto& body = fixture.body;
      auto trailing = body;
      trailing.push_back(1);
      rejects(fixture.seal(trailing), "an authenticated store must end after its records");
      const size_t count_offset = 0;
      const size_t record_offset = count_offset + 4;
      auto duplicate = body;
      duplicate[count_offset] = 2;
      const size_t record_length = 12 + 48 + 4 + rb.serialize().size() + 1;
      duplicate.insert(duplicate.begin() + record_offset,
                       body.begin() + record_offset,
                       body.begin() + record_offset + record_length);
      rejects(fixture.seal(duplicate), "an authenticated store contains each signing path only once");
    }
    spew(good);
  }

  {
    const std::string tstore = (dir / "tristate.dat").string();
    {
      BindOnceSigner s(seed_for, tstore);
      s.adopt_bindings({{Path{0, 0}, Binding{mkdig(0x55), mkreplay(1)}}});
    }
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for) == SeedStoreMatch::Match,
              "MATCH: a store sealed under this seed");
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for_other) == SeedStoreMatch::Foreign,
              "FOREIGN: a store under a DIFFERENT seed's fingerprint");
    CHECK_MSG(binding_store_seed_matches((dir / "nope.dat").string(), seed_for) == SeedStoreMatch::Absent,
              "ABSENT: no file (a fresh restore — nothing to lose)");
    std::vector<uint8_t> damaged;
    CHECK_MSG(read_file(tstore, damaged), "read the authenticated binding store");
    damaged.back() ^= 1;
    atomic_write(tstore, damaged);
    CHECK_MSG(binding_store_seed_matches(tstore, seed_for) == SeedStoreMatch::Unreadable,
              "a matching header with a damaged MAC cannot authorize import");
    const std::string trunc = (dir / "truncated.dat").string();
    {
      std::ofstream f(trunc, std::ios::binary);
      f << "short";
    }
    CHECK_MSG(
        binding_store_seed_matches(trunc, seed_for) == SeedStoreMatch::Unreadable,
        "UNREADABLE: present-but-truncated is Unreadable, NOT Foreign (a transient IO error must not read as a different seed)");
  }

  fs::remove_all(dir);
  TU_DONE();
}
