// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that bridge.dat records which block its state describes and is refused whole when untrusted.
// A file with no block binding, or whose root disagrees with its payload, is discarded rather than
// upgraded or guessed at. This is safe because the bridge is a pure function of the connected chain
// (registry, reserves and nullifiers are all derivable from bodies the node keeps), so it is a cache
// that can always be replayed. Also checks that reset returns exactly to the genesis state.

#include <chainstate/bridge_state.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <vector>

namespace sfs = std::filesystem;
using specie::chainstate::BridgeState;
using specie::tx::Word;

namespace {

sfs::path FreshDir(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  sfs::create_directories(d);
  return d;
}

Word W(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

std::array<uint8_t, 32> H(uint8_t base) {
  std::array<uint8_t, 32> h{};
  for (int i = 0; i < 32; ++i)
    h[i] = static_cast<uint8_t>(base + i);
  return h;
}

BridgeState::RegParams Params(uint8_t base, uint8_t anchor_base) {
  BridgeState::RegParams p{};
  p.burn_contract = W(base);
  p.anchor_genesis = W(anchor_base);
  p.release_vk_commit = W(static_cast<uint8_t>(base + 0x20));
  return p;
}

}

BOOST_AUTO_TEST_SUITE(bridge_binding)

BOOST_AUTO_TEST_CASE(the_file_records_which_block_its_state_describes) {
  const sfs::path dir = FreshDir("specie-bridge-binding");
  const auto hash = H(0xC0);
  Word cid{};
  Word root_at_persist{};

  {
    BridgeState bs(dir);
    cid = bs.SeedRegParamsForTest(Params(0x70, 0x11));
    BOOST_REQUIRE(bs.CreditReserve(cid, 300000));
    root_at_persist = bs.BridgeStateRoot();
    BOOST_REQUIRE(bs.Persist(42, hash));
  }
  {
    BridgeState reopened(dir);
    const auto& b = reopened.BindingOnDisk();
    BOOST_REQUIRE_MESSAGE(b.present, "a well-formed bound file must be adopted");
    BOOST_CHECK_MESSAGE(b.height == 42u, "height " << b.height << " != 42");
    BOOST_CHECK_MESSAGE(b.block_hash == hash, "the recorded block hash must round-trip");
    BOOST_CHECK_MESSAGE(b.bridge_root == root_at_persist, "the recorded root must round-trip");
    BOOST_CHECK_MESSAGE(reopened.BridgeStateRoot() == root_at_persist,
                        "and the STATE must still load — the binding is a header on the payload, not a replacement");
    BOOST_CHECK_EQUAL(reopened.Balance(cid), 300000u);
  }
}

BOOST_AUTO_TEST_CASE(a_file_whose_root_disagrees_with_its_payload_is_refused) {
  const sfs::path dir = FreshDir("specie-bridge-binding-tamper");
  Word cid{};
  {
    BridgeState bs(dir);
    cid = bs.SeedRegParamsForTest(Params(0x81, 0x12));
    BOOST_REQUIRE(bs.CreditReserve(cid, 250000));
    BOOST_REQUIRE(bs.Persist(9, H(0xD0)));
  }

  const sfs::path f = dir / "bridge.dat";
  std::vector<uint8_t> raw;
  {
    std::ifstream in(f, std::ios::binary);
    raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  }
  BOOST_REQUIRE(raw.size() > 96);
  raw[48] ^= 0x01;
  {
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(raw.data()), static_cast<std::streamsize>(raw.size()));
  }

  BridgeState reopened(dir);
  BOOST_CHECK_MESSAGE(
      !reopened.BindingOnDisk().present,
      "a file whose recorded root does not match its payload must be REFUSED — adopting it would give this "
      "node a bridgeRoot nobody else computes, which is precisely the invisible divergence this guards");
  BOOST_CHECK_MESSAGE(reopened.Balance(cid) == 0u,
                      "refusal must leave the live state EMPTY, not half-loaded — the caller rebuilds from the chain");
}

BOOST_AUTO_TEST_CASE(an_unbound_legacy_file_is_refused_not_upgraded) {
  const sfs::path dir = FreshDir("specie-bridge-binding-legacy");
  {
    BridgeState bs(dir);
    (void)bs.SeedRegParamsForTest(Params(0x91, 0x13));
    BOOST_REQUIRE(bs.Persist(5, H(0xE0)));
  }
  const sfs::path f = dir / "bridge.dat";
  std::vector<uint8_t> raw;
  {
    std::ifstream in(f, std::ios::binary);
    raw.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
  }
  BOOST_REQUIRE(raw.size() > 96);
  const std::vector<uint8_t> legacy(raw.begin() + 96, raw.end());
  {
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out.write(reinterpret_cast<const char*>(legacy.data()), static_cast<std::streamsize>(legacy.size()));
  }

  BridgeState reopened(dir);
  BOOST_CHECK_MESSAGE(
      !reopened.BindingOnDisk().present,
      "an unbound legacy file must be refused — it cannot say which block it describes, which is the whole "
      "property the binding exists to provide");
}

BOOST_AUTO_TEST_CASE(reset_returns_to_the_genesis_state_exactly) {
  BridgeState bs;
  const Word empty = bs.BridgeStateRoot();

  BOOST_REQUIRE(bs.RegisterChain(W(0x70), W(0x11)));
  BOOST_REQUIRE(bs.CreditReserve(W(0x70), 300000));
  BOOST_REQUIRE_MESSAGE(bs.BridgeStateRoot() != empty, "the fixture must actually move the root");

  bs.Reset();
  BOOST_CHECK_MESSAGE(
      bs.BridgeStateRoot() == empty,
      "Reset must reproduce the EMPTY roots bit for bit — the sentinel seeding at index 0 is what makes "
      "them non-zero, and a rebuild that starts from anything else is wrong from its first block");
  BOOST_CHECK_EQUAL(bs.Balance(W(0x70)), 0u);
  BOOST_CHECK(!bs.IsRegistered(W(0x70)));
}

BOOST_AUTO_TEST_SUITE_END()
