// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests sign_tx through the bind-once signer, which binds each one-time key to one tx digest.
// A v1 tx binds each input's key to dig(tx); re-signing the same tx is byte-identical; reusing a
// key for a different digest is refused; a v2 (BRIDGE_LOCK) tx binds like v1, since leaf discipline
// does not depend on tx version.
// It also covers static-address signing under the correct tree, the anti-rollback leaf floor,
// range scoping of the cursor across devices, and atomic binding when signing fails mid-tx.

#include <unistd.h>

#include <array>
#include <filesystem>
#include <string>
#include <utility>
#include <vector>

#include "specie/wallet/testutil/binding_trees.h"
#include "test_util.h"
#include "mock_tx_digest.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/key_manager.h"
#include "specie/wallet/tx_builder.h"
#include "specie/wallet/tx_sign.h"
#include "specie/wallet/testutil/tx_sign_rawleaf.h"

namespace fs = std::filesystem;
using namespace specie::wallet;

namespace {
class CounterSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    uint32_t v = ++ctr_;
    for (int b = 0; b < 4; b++)
      s[b] = uint8_t(v >> (8 * b));
    return s;
  }
  uint32_t ctr_ = 0;
};
OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
Coin mkcoin(uint64_t amount, uint8_t id, const OwnerRoot& owner) {
  Coin c;
  c.slot = id;
  c.amount = amount;
  c.commitment[0] = id;
  c.owner = owner;
  return c;
}
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("specie_txbind_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  Bip39Seed seed{};
  seed[0] = 0x42;
  KeyManager km = KeyManager::open(dir.string(), seed, 0);
  test::SignerWithTrees signer([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                               (dir / "bindings.dat").string());

  const OwnerRoot o0 = km.generate(0), o1 = km.generate(1), o2 = km.generate(2);
  CounterSalt salts;
  TxBuilder builder(salts);
  const OwnerRoot R = mkowner(0x50), CHG = mkowner(0xC0);
  const Path p00{0, 0}, p01{0, 1}, p02{0, 2};

  Tx tx = builder.build({mkcoin(2000000, 1, o0)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  for (auto field : {&TxOut::owner, &TxOut::salt}) {
    Tx invalid = tx;
    (invalid.outputs.back().*field).back() = 0xff;
    bool refused = false;
    try {
      sign_tx(invalid, km, mock::digest_tx, &signer);
    } catch (const std::invalid_argument&) {
      refused = true;
    }
    CHECK(refused && signer.size() == 0);
  }
  tx.inputs.front().coin.slot.reset();
  bool missing_slot = false;
  try {
    sign_tx(tx, km, mock::digest_tx, &signer);
  } catch (const std::invalid_argument& e) {
    missing_slot = std::string_view(e.what()).starts_with("INPUT_SLOT_REQUIRED");
  }
  CHECK(missing_slot && signer.size() == 0 && km.durable_cursor(0, 0) == 0);
  tx.inputs.front().coin.slot = 0;
  SignedTx st = sign_tx(tx, km, mock::digest_tx, &signer);
  CHECK(signer.bindings().at(p00).input_slots == std::vector<uint32_t>{0});
  CHECK(st.sigs.size() == 1);
  CHECK_MSG(signer.is_bound(p00).has_value() && *signer.is_bound(p00) == st.txid, "v1 sign binds the key to dig(tx)");

  CHECK_MSG(signer.resign(p00) == st.sigs[0], "resigning the same tx is byte-identical");

  {
    auto imported = signer.bindings();
    PaymentRequest request;
    request.id[0] = 27;
    request.terms[0] = 81;
    imported.at(p00).request = request;
    CHECK_MSG(signer.adopt_bindings(imported) == 0, "completing an existing record consumes no leaf");
    imported.at(p00).request.reset();
    CHECK(signer.adopt_bindings(imported) == 0);
    BindOnceSigner reopened([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                            (dir / "bindings.dat").string());
    const auto found = reopened.find_request(request.id);
    CHECK_MSG(found && found->request == request && found->dig == st.txid,
              "an imported ID survives an older replica and a restart");
  }
  Tx tx3 = builder.build({mkcoin(3000000, 2, o0)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  bool refused = false;
  try {
    signer.bind_and_sign(p00, mock::digest_tx(tx3), *signer.replay_of(p00));
  } catch (const AlreadyBoundToOther&) {
    refused = true;
  }
  CHECK_MSG(refused, "reusing a one-time key for a different dig is refused");

  Tx tx4 = builder.build({mkcoin(2000000, 3, o1)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  SignedTx st4 = sign_tx(tx4, km, mock::digest_tx, &signer);
  CHECK(st4.sigs.size() == 1 && signer.is_bound(p01).has_value());
  CHECK(signer.size() == 2);

  Tx txv2 = builder.build({mkcoin(2000000, 5, o2)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  txv2.version = 2;
  txv2.mint_selector = 1;
  txv2.dest[0] = 0x01;
  txv2.nonce[0] = 0x01;
  SignedTx stv2 = sign_tx(txv2, km, mock::digest_tx, &signer);
  CHECK_MSG(stv2.sigs.size() == 1, "v2 signs");
  CHECK_MSG(signer.is_bound(p02).has_value(), "v2 BINDS the key (was: raw leaf-0, the disclosure bug)");

  const size_t before = signer.size();
  Tx tx6 = builder.build({mkcoin(2000000, 6, o2)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
  SignedTx st6 = sign_tx_rawleaf(tx6, km, mock::digest_tx);
  CHECK(st6.sigs.size() == 1);
  CHECK_MSG(signer.size() == before, "raw path -> records NO new binding");

  {
    BindOnceSigner ssig([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                        (dir / "static_bindings.dat").string());
    ssig.set_freshness([] { return true; });
    ssig.set_tree_provider([&km](uint32_t change, uint32_t index) -> XmssTree& { return km.tree_for(change, index); },
                           [&km](uint32_t change, uint32_t index, const std::vector<uint8_t>& s) {
                             km.persist_tree_state(change, index, s);
                           });
    CHECK_MSG(km.tree_for(0, 1).root() == o1, "tree (0,1) root == the index-1 owner root");

    Tx txi = builder.build({mkcoin(2000000, 9, o1)}, BuildRequest{R, 1000000, CHG, std::nullopt, 0});
    SignedTx sti = sign_tx(txi, km, mock::digest_tx, &ssig);
    CHECK(sti.sigs.size() == 1);
    CHECK_MSG(ssig.is_address_used(0, 1), "the index-1 spend marks address (0,1) used");
    CHECK_MSG(!ssig.is_address_used(0, 0), "address (0,0) is untouched by the index-1 spend");
    CHECK_MSG(ssig.is_bound(Path{0, 1, 0}).has_value(), "bound at (0,1) leaf 0 (its cursor)");
    XmssTree ref1(km.derive_path_seed(0, 1));
    const auto ref1_sig = ref1.sign_at(0, sti.txid, [](const std::vector<uint8_t>&) {});
    XmssTree ref0(km.derive_path_seed(0, 0));
    const auto ref0_sig = ref0.sign_at(0, sti.txid, [](const std::vector<uint8_t>&) {});
    CHECK_MSG(sti.sigs[0] == ref1_sig,
              "index-1 sig == address (0,1)'s own leaf-0 signature (verifies against o1, not frozen)");
    CHECK_MSG(sti.sigs[0] != ref0_sig,
              "index-1 sig is NOT address 0's signature (the wrong-tree frozen-coin failure mode)");
  }

  {
    test::SignerWithTrees fsig([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                               (dir / "floor_bindings.dat").string());
    fsig.set_tree_provider([&km](uint32_t change, uint32_t index) -> XmssTree& { return km.tree_for(change, index); },
                           [&km](uint32_t change, uint32_t index, const std::vector<uint8_t>& s) {
                             km.persist_tree_state(change, index, s);
                           });
    const uint64_t base0 = fsig.next_leaf_for(0, 0);
    const uint64_t base1 = fsig.next_leaf_for(0, 1);
    fsig.set_floor_provider(
        [base0](uint32_t c, uint32_t i, bool) -> uint64_t { return (c == 0 && i == 0) ? base0 + 100 : 0; });
    CHECK_MSG(fsig.next_leaf_for(0, 0) == base0 + 100,
              "floor: an external floor above the cursor WINS (recovers a rolled-back cursor, no reuse)");
    const Path below_floor{0, 0, uint32_t(base0)};
    bool refused = false;
    try {
      fsig.bind_and_sign(below_floor, Msg{}, ReplayBlob{});
    } catch (const LeafBehindCursor&) {
      refused = true;
    }
    CHECK_MSG(refused && !fsig.is_bound(below_floor), "a new explicit binding must also respect the floor");
    CHECK_MSG(fsig.next_leaf_for(0, 1) == base1, "floor: per-address — (0,1) is unaffected by (0,0)'s floor");
    fsig.set_floor_provider([](uint32_t, uint32_t, bool) -> uint64_t { return 0; });
    CHECK_MSG(fsig.next_leaf_for(0, 0) == base0, "floor: a zero floor never lowers the cursor (pure max)");

    fsig.set_floor_provider([base0](uint32_t c, uint32_t i, bool whole_tree) -> uint64_t {
      return (whole_tree && c == 0 && i == 0) ? base0 + 50 : 0;
    });
    CHECK_MSG(fsig.next_leaf_for(0, 0) == base0 + 50,
              "floor: a single-device (whole-tree) signer DOES fold the chain floor (whole_tree==true)");

    const uint32_t HALF = 32768;
    fsig.set_device("deviceA",
                    [HALF] { return std::vector<RangeRecord>{RangeRecord{"deviceA", 0, LeafRange{0, HALF}}}; });
    fsig.set_floor_provider(
        [HALF](uint32_t, uint32_t, bool whole_tree) -> uint64_t { return whole_tree ? (HALF + 9000) : 0; });
    CHECK_MSG(fsig.next_leaf_for(0, 0) < HALF,
              "multidevice 4: a sub-range device gets whole_tree==false -> the unscoped chain floor is "
              "DROPPED (was: a peer's spend count exhausted our range with our own leaves free)");
  }

  {
    const uint32_t HALF = 32768;
    BindOnceSigner ms([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); }, "");
    ms.set_tree_provider(
        [&km](uint32_t c, uint32_t i) -> XmssTree& { return km.tree_for(c, i); },
        [&km](uint32_t c, uint32_t i, const std::vector<uint8_t>& s) { km.persist_tree_state(c, i, s); });
    ms.set_device("deviceA",
                  [HALF] { return std::vector<RangeRecord>{RangeRecord{"deviceA", 0, LeafRange{0, HALF}}}; });

    const uint64_t base = ms.next_leaf_for(0, 0);
    CHECK_MSG(base < HALF, "multidevice: our cursor sits inside our OWN range");

    std::map<Path, Binding> peer;
    peer[Path{0, 0, HALF + 100}] = Binding{};
    ms.adopt_bindings(peer);
    CHECK_MSG(ms.next_leaf_for(0, 0) == base,
              "multidevice: a PEER's OUT-OF-RANGE binding does NOT advance our cursor (range-scoped "
              "highest_bound; a non-scoped fold would exhaust/collide our range)");

    std::map<Path, Binding> ours;
    ours[Path{0, 0, uint32_t(base) + 3}] = Binding{};
    ms.adopt_bindings(ours);
    CHECK_MSG(ms.next_leaf_for(0, 0) == base + 4,
              "multidevice: a binding IN our range advances the cursor to the next in-range leaf");
  }

  {
    BindOnceSigner asig([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                        (dir / "atomic_bindings.dat").string());
    asig.set_tree_provider([&km](uint32_t change, uint32_t index) -> XmssTree& { return km.tree_for(change, index); },
                           [&km](uint32_t change, uint32_t index, const std::vector<uint8_t>& s) {
                             km.persist_tree_state(change, index, s);
                           });
    km.tree_for(0, 1).skip_to(SWEEP_LEAF_BEGIN);

    Tx tx2;
    tx2.inputs.push_back(TxIn{mkcoin(2000000, 30, o0)});
    tx2.inputs.push_back(TxIn{mkcoin(2000000, 31, o1)});
    TxOut out;
    out.amount = 1000;
    out.owner = R;
    out.salt = Salt{};
    tx2.outputs.push_back(out);
    tx2.fee = 1000;
    bool threw = false;
    try {
      sign_tx(tx2, km, mock::digest_tx, &asig, false);
    } catch (const AddressSweepOnly&) {
      threw = true;
    }
    CHECK_MSG(threw, "sign_tx refuses a tx whose input rests in the sweep-only reserve");
    bool invalid_sweep = false;
    try {
      sign_tx(tx2, km, mock::digest_tx, &asig, true);
    } catch (const AddressSweepOnly&) {
      invalid_sweep = true;
    }
    CHECK_MSG(invalid_sweep && asig.size() == 0, "a payment to an external owner cannot use reserve leaves");
    CHECK_MSG(!asig.is_address_used(0, 0),
              "a mid-tx throw left NO binding for input 0 (atomic: validated all inputs before binding)");

    tx2.outputs.front().owner = km.commit_change_address();
    tx2.outputs.push_back(out);
    asig.set_freshness([] { return true; });
    invalid_sweep = false;
    try {
      sign_tx(tx2, km, mock::digest_tx, &asig, true);
    } catch (const AddressSweepOnly&) {
      invalid_sweep = true;
    }
    CHECK_MSG(invalid_sweep && asig.size() == 0, "every sweep output must pay the wallet's change address");
    tx2.outputs.pop_back();
    auto sweep = sign_tx(tx2, km, mock::digest_tx, &asig, true);
    CHECK_MSG(sweep.sigs.size() == 2 && asig.is_bound({0, 1, SWEEP_LEAF_BEGIN}) == sweep.txid,
              "a sweep into wallet change may use the reserve");
  }

  {
    const fs::path d2 = fs::temp_directory_path() / ("specie_txbind_floor_" + std::to_string(::getpid()));
    fs::remove_all(d2);
    fs::create_directories(d2);
    KeyManager km2 = KeyManager::open(d2.string(), seed, 0);
    km2.generate(0);
    km2.generate(1);
    BindOnceSigner es([&km2](const Path& p) { return km2.derive_path_seed(p.change, p.index); }, "");
    es.set_tree_provider(
        [&km2](uint32_t c, uint32_t i) -> XmssTree& { return km2.tree_for(c, i); },
        [&km2](uint32_t c, uint32_t i, const std::vector<uint8_t>& s) { km2.persist_tree_state(c, i, s); });
    km2.tree_for(0, 1).skip_to(5000);

    const uint64_t idx0_only = es.next_leaf_for(0, 0);
    uint64_t all_indices = idx0_only;
    for (uint32_t idx : km2.allocated_indices(0))
      if (idx != 0)
        all_indices = std::max(all_indices, es.next_leaf_for(0, idx));
    CHECK_MSG(idx0_only < 5000 && all_indices >= 5000,
              "carve floor = max over ALL indices clears the retired address's cursor (index-0-only underruns it)");
    fs::remove_all(d2);
  }

  {
    test::SignerWithTrees fsig([&km](const Path& p) { return km.derive_path_seed(p.change, p.index); },
                               (dir / "fresh_bindings.dat").string());
    int fresh_calls = 0;
    fsig.set_freshness([&fresh_calls]() { return ++fresh_calls == 1; });

    Tx txf;
    txf.inputs.push_back(TxIn{mkcoin(2000000, 40, o0)});
    txf.inputs.push_back(TxIn{mkcoin(2000000, 41, o1)});
    txf.inputs.push_back(TxIn{mkcoin(2000000, 42, o0)});
    TxOut of;
    of.amount = 1000;
    of.owner = R;
    of.salt = Salt{};
    txf.outputs.push_back(of);
    txf.fee = 1000;

    bool threw = false;
    SignedTx stf;
    try {
      stf = sign_tx(txf, km, mock::digest_tx, &fsig);
      CHECK_MSG(stf.sigs.size() == 3 && stf.sigs[0] == stf.sigs[2] && fsig.size() == 2,
                "repeated inputs from one owner share a leaf and preserve input order");
    } catch (const StaleFreshness&) {
      threw = true;
    }
    CHECK_MSG(!threw, "freshness hoisted: a mid-commit staleness flip does NOT abort the batch (TOCTOU closed)");
    const bool b0 = fsig.is_bound(Path{0, 0}).has_value();
    const bool b1 = fsig.is_bound(Path{0, 1}).has_value();
    CHECK_MSG(b0 == b1, "all-or-nothing: a mid-commit freshness flip left NO partial binding");
    CHECK_MSG(b0 && b1, "both inputs bound under a single, hoisted freshness evaluation");
    CHECK_MSG(fresh_calls == 1, "freshness evaluated EXACTLY once for the whole batch, not per-input");

    // Lose the first tree-state write of the same three-input payment.
    const auto journal = (dir / "interrupted_batch.dat").string();
    auto derive = [&](const Path& p) { return km.derive_path_seed(p.change, p.index); };
    {
      BindOnceSigner interrupted(derive, journal);
      interrupted.set_freshness([] { return true; });
      std::map<uint32_t, XmssTree> trees;
      struct TreeWriteFailed {};
      interrupted.set_tree_provider(
          [&](uint32_t branch, uint32_t index) -> XmssTree& {
            return trees.try_emplace(index, km.derive_path_seed(branch, index)).first->second;
          },
          [](uint32_t, uint32_t, const std::vector<uint8_t>&) { throw TreeWriteFailed{}; });
      bool failed = false;
      try {
        sign_tx(txf, km, mock::digest_tx, &interrupted);
      } catch (const TreeWriteFailed&) {
        failed = true;
      }
      CHECK_MSG(failed, "the first tree-state save interrupts the payment");
    }
    test::SignerWithTrees reopened(derive, journal);
    CHECK_MSG(reopened.size() == 2, "both address reservations survive the first tree-state failure");
    for (size_t i = 0; i < txf.inputs.size(); ++i) {
      const Path path = txf.inputs[i].coin.owner == o0 ? p00 : p01;
      const auto replay = reopened.replay_of(path);
      CHECK_MSG(reopened.is_bound(path) == stf.txid && replay.has_value(), "each input has a durable binding");
      if (replay) {
        CHECK(replay->serialize() == fsig.replay_of(path)->serialize());
        CHECK(reopened.resign(path) == stf.sigs.at(i));
      }
      CHECK(reopened.next_leaf_for(path.change, path.index) == 1);
    }
  }

  fs::remove_all(dir);
  TU_DONE();
}
