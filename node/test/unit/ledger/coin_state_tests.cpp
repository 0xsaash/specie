// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the C++ CoinState engine against the conformance state vectors.
// Checks that the empty root equals the genesis root, that apply/revert round-trips the root, and
// that separate instances in one process do not interfere. Durability tests check that a checkpoint
// is recovered on reopen and an uncheckpointed apply is not.
// Corruption tests check that damaged placed records, hole ranges, commitments and free sets are
// rejected or refuse startup, including fail-stop cases exercised in a forked child.

#include <ledger/coin_state.hpp>
#include "util/placed_record.hpp"

#include <univalue.h>
#include <leveldb/db.h>

#include <sys/wait.h>
#include <unistd.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::ledger::CoinState;
using Word = specie::ledger::Word;

namespace {
std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)std::stoi(h.substr(i, 2), nullptr, 16));
  return b;
}
std::string Disp(const Word& w) {
  char b[9];
  std::string s;
  for (int i = 0; i < 12; ++i) {
    const uint32_t v = (uint32_t)w[4 * i] | ((uint32_t)w[4 * i + 1] << 8) | ((uint32_t)w[4 * i + 2] << 16) |
                       ((uint32_t)w[4 * i + 3] << 24);
    std::snprintf(b, sizeof b, "%08x", v);
    s += b;
  }
  return s;
}

specie::ledger::CoinStateStatus ApplySeed(CoinState& cs, std::span<const uint8_t> eff, Word& r) {
  std::vector<uint8_t> rec;
  return specie::testutil::ApplyEffectsAsPlaced(cs, eff, r, rec) ? specie::ledger::CoinStateStatus::OK
                                                                 : specie::ledger::CoinStateStatus::REJECTED;
}

struct StateKats {
  std::string r_genesis, r0, apply_root, revert_root;
  std::vector<uint8_t> effects, journal;
  StateKats() {
    std::ifstream f("conformance/state_kats.json");
    BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/state_kats.json");
    std::stringstream ss;
    ss << f.rdbuf();
    UniValue j;
    BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse state_kats.json");
    r_genesis = j["r_genesis"].get_str();
    const UniValue& e = j["engine_trip"];
    r0 = e["r0"].get_str();
    apply_root = e["apply_root"].get_str();
    revert_root = e["revert_root"].get_str();
    effects = FromHex(e["effects_hex"].get_str());
    journal = FromHex(e["journal_hex"].get_str());
  }
};
}

BOOST_FIXTURE_TEST_SUITE(coin_state, StateKats)

BOOST_AUTO_TEST_CASE(empty_root_is_r_genesis) {
  CoinState eng;
  BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r_genesis, "empty CoinState root == r_genesis");
  BOOST_CHECK_MESSAGE(r0 == r_genesis, "engine_trip r0 == r_genesis (sanity)");
}

BOOST_AUTO_TEST_CASE(two_instances_independent) {
  CoinState a, b;
  Word ar{};
  BOOST_REQUIRE(ApplySeed(a, effects, ar) == specie::ledger::CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(Disp(ar) == apply_root, "the returned root is the apply_root KAT");
  BOOST_CHECK_MESSAGE(Disp(a.Root()) == apply_root, "coin state A advanced");
  BOOST_CHECK_MESSAGE(Disp(b.Root()) == r_genesis, "coin state B untouched by A (independent instances)");
  const uint8_t* commitment = effects.data() + 5;
  BOOST_CHECK_MESSAGE(a.Contains(commitment), "A contains the inserted commitment");
  BOOST_CHECK_MESSAGE(!b.Contains(commitment), "B does not contain it");
}

BOOST_AUTO_TEST_CASE(durable_checkpoint_recovers_on_reopen) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-stateengine-stage2";
  fs::remove_all(dir);

  Word ar{};
  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(eng.IsDurable(), "durable coin state reports IsDurable");
    BOOST_CHECK_MESSAGE(Disp(eng.PersistedRoot()) == r_genesis, "fresh durable coin state PersistedRoot == r_genesis");
    BOOST_REQUIRE(ApplySeed(eng, effects, ar) == specie::ledger::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == apply_root, "durable coin state advanced (Root == apply_root)");
    BOOST_CHECK_MESSAGE(Disp(eng.PersistedRoot()) == r_genesis, "PersistedRoot still r_genesis BEFORE checkpoint");
    BOOST_CHECK_MESSAGE(eng.Checkpoint() == specie::ledger::CoinStateStatus::OK, "checkpoint OK");
    BOOST_CHECK_MESSAGE(Disp(eng.PersistedRoot()) == apply_root, "PersistedRoot == apply_root AFTER checkpoint");
  }

  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == apply_root, "reopened coin state recovered Root == apply_root ");
    BOOST_CHECK_MESSAGE(Disp(eng.PersistedRoot()) == apply_root, "reopened PersistedRoot == apply_root");
    BOOST_CHECK_MESSAGE(eng.Contains(effects.data() + 5), "reopened coin state still contains the inserted commitment");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(uncheckpointed_apply_not_recovered) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-stateengine-stage2b";
  fs::remove_all(dir);
  {
    CoinState eng(dir);
    Word ar{}, rr{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, effects, ar, rec));
    BOOST_REQUIRE(eng.Checkpoint() == specie::ledger::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.RevertPlaced(rec, rr) == specie::ledger::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(Disp(rr) == revert_root, "the revert returns the revert_root KAT");
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r0, "uncheckpointed revert moved Root to r0");
    BOOST_CHECK_MESSAGE(Disp(eng.PersistedRoot()) == apply_root, "PersistedRoot is still the checkpointed root");
    BOOST_CHECK_MESSAGE(!eng.Contains(effects.data() + 5), "the reverted coin is absent in memory");
  }
  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == apply_root,
                        "reopen recovers the CHECKPOINTED root (apply_root), not the uncheckpointed r0");
    BOOST_CHECK_MESSAGE(eng.Contains(effects.data() + 5), "and the checkpointed coin is present again");
    BOOST_CHECK(eng.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(two_durable_engines_independent) {
  namespace fs = std::filesystem;
  const fs::path da = fs::temp_directory_path() / "specie-se-a";
  const fs::path db = fs::temp_directory_path() / "specie-se-b";
  fs::remove_all(da);
  fs::remove_all(db);
  CoinState a(da), b(db);
  Word ar{};
  BOOST_REQUIRE(ApplySeed(a, effects, ar) == specie::ledger::CoinStateStatus::OK);
  BOOST_REQUIRE(a.Checkpoint() == specie::ledger::CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(Disp(a.Root()) == apply_root && Disp(b.Root()) == r_genesis,
                      "two durable coin states independent");
  fs::remove_all(da);
  fs::remove_all(db);
}

BOOST_AUTO_TEST_CASE(durable_apply_revert_reapply_with_deletes) {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-stateengine-deletes";
  fs::remove_all(dir);

  auto effects_of = [](std::vector<std::pair<uint8_t, uint8_t>> ops) {
    std::vector<uint8_t> b(4);
    b[0] = (uint8_t)ops.size();
    b[1] = b[2] = b[3] = 0;
    for (auto [tag, fill] : ops) {
      b.push_back(tag);
      b.insert(b.end(), 48, fill);
    }
    return b;
  };
  using specie::ledger::CoinStateStatus;

  const auto setup = effects_of({{0, 0x01}, {0, 0x02}});
  const auto blk = effects_of({{1, 0x01}, {0, 0x03}, {0, 0x04}});

  std::string r_setup, r_post;
  {
    CoinState eng(dir);
    Word w{};
    std::vector<uint8_t> rsrec;
    BOOST_REQUIRE_MESSAGE(specie::testutil::ApplyEffectsAsPlaced(eng, setup, w, rsrec), "setup inserts OK");
    BOOST_REQUIRE_MESSAGE(eng.Checkpoint() == CoinStateStatus::OK, "checkpoint the pre-block floor");
    r_setup = Disp(eng.Root());

    std::vector<uint8_t> record;
    BOOST_REQUIRE_MESSAGE(specie::testutil::ApplyEffectsAsPlaced(eng, blk, w, record), "delete+insert block applies");
    r_post = Disp(eng.Root());
    BOOST_CHECK_MESSAGE(r_post != r_setup, "the delete-bearing block moved the root");
    BOOST_CHECK_MESSAGE(!eng.Contains(blk.data() + 5), "spent coin A is absent after apply (the delete took effect)");

    Word rr{};
    BOOST_REQUIRE_MESSAGE(eng.RevertPlaced(record, rr) == CoinStateStatus::OK,
                          "revert of the delete-bearing record OK");
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r_setup, "revert restored the pre-block root EXACTLY (delete inverted)");
    BOOST_CHECK_MESSAGE(eng.Contains(setup.data() + 5), "reverting the spend brought coin A back to life");
    BOOST_CHECK_MESSAGE(!eng.Contains(blk.data() + 54) && !eng.Contains(blk.data() + 103),
                        "reverting removed both coins the block created");
    BOOST_CHECK(eng.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);

    std::vector<uint8_t> record2;
    BOOST_REQUIRE_MESSAGE(specie::testutil::ApplyEffectsAsPlaced(eng, blk, w, record2), "re-apply OK");
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r_post,
                        "re-applying the delete-bearing block reproduced the post-block root");

    BOOST_CHECK_MESSAGE(
        record2 == record,
        "re-applying the SAME block to the SAME pre-state must produce a byte-identical placed-journal "
        "record (placed_journal + alloc_journal); a differing record means revert left allocator residue "
        "even though the root matched -- sizes "
            << record.size() << " vs " << record2.size());
    BOOST_REQUIRE_MESSAGE(eng.Checkpoint() == CoinStateStatus::OK, "checkpoint the post-block state");
  }
  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r_post,
                        "reopened engine recovered the post-block root (deletes persisted)");
    BOOST_CHECK_MESSAGE(!eng.Contains(blk.data() + 5), "spent coin A is still absent after reopen");
    BOOST_CHECK_MESSAGE(eng.Contains(blk.data() + 54), "inserted coin C survived reopen");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reopen_failure_on_a_nonempty_tree_refuses_startup) {
  using specie::ledger::CoinStateStatus;
  using Consistency = specie::ledger::ICoinState::Consistency;
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-coinstate-malformed-H";
  fs::remove_all(dir);

  {
    CoinState eng(dir);
    Word ar{};
    BOOST_REQUIRE(ApplySeed(eng, effects, ar) == CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == CoinStateStatus::OK);
    BOOST_REQUIRE_MESSAGE(Disp(eng.Root()) != r_genesis, "the committed tree is nonempty");
    BOOST_REQUIRE_MESSAGE(eng.CheckConsistency(false) == Consistency::Ok, "consistent before corruption");
  }

  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    BOOST_REQUIRE(leveldb::DB::Open(o, dir.string(), &db).ok());
    leveldb::WriteOptions wo;
    wo.sync = true;
    BOOST_REQUIRE(db->Put(wo, "H", std::string(4, '\0')).ok());
    delete db;
  }

  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(eng.FailedOpen(), "a malformed high-water on a nonempty tree is a failed open");
    BOOST_CHECK_MESSAGE(
        eng.CheckConsistency(false) == Consistency::MissingHighWater,
        "a poisoned reopen on a nonempty tree must FAIL the consistency check so startup refuses to serve/apply");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(prove_rejects_a_corrupt_map_pointing_to_another_coins_leaf) {
  using specie::ledger::CoinStateStatus;
  using specie::ledger::MembershipProof;
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie-coinstate-map-corrupt";
  fs::remove_all(dir);

  auto commit = [](uint32_t v) {
    std::vector<uint8_t> c(48, 0);
    c[0] = v & 0xff;
    c[1] = (v >> 8) & 0xff;
    c[2] = (v >> 16) & 0xff;
    return c;
  };
  const std::vector<uint8_t> A = commit(0x0A), B = commit(0x0B);
  const std::string keyA = "K" + std::string(A.begin(), A.end());
  const std::string keyB = "K" + std::string(B.begin(), B.end());

  {
    CoinState eng(dir);
    std::vector<uint8_t> e = {2, 0, 0, 0};
    e.push_back(0);
    e.insert(e.end(), A.begin(), A.end());
    e.push_back(0);
    e.insert(e.end(), B.begin(), B.end());
    Word r{};
    BOOST_REQUIRE(ApplySeed(eng, e, r) == CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == CoinStateStatus::OK);
    MembershipProof pa;
    BOOST_REQUIRE_MESSAGE(eng.Prove(A.data(), pa) && pa.present, "a clean Prove(A) succeeds");
    BOOST_REQUIRE_MESSAGE(std::memcmp(pa.leaf.data(), A.data(), 48) == 0, "clean Prove(A).leaf == A");
  }

  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    BOOST_REQUIRE(leveldb::DB::Open(o, dir.string(), &db).ok());
    std::string valB;
    BOOST_REQUIRE(db->Get(leveldb::ReadOptions(), keyB, &valB).ok());
    leveldb::WriteOptions wo;
    wo.sync = true;
    BOOST_REQUIRE(db->Put(wo, keyA, valB).ok());
    delete db;
  }

  {
    CoinState eng(dir);
    MembershipProof out;
    const bool ok = eng.Prove(A.data(), out);
    BOOST_CHECK_MESSAGE(
        !(ok && out.present),
        "Prove(A) over a corrupt map must not report success — it would carry a valid proof for a DIFFERENT coin");
    BOOST_CHECK_MESSAGE(!ok && out.corrupt, "the refusal is flagged corrupt, not reported as an absent coin");
    BOOST_CHECK_MESSAGE(!(ok && out.present && std::memcmp(out.leaf.data(), B.data(), 48) == 0),
                        "Prove(A) must never succeed with B's leaf");
    MembershipProof pb;
    BOOST_CHECK_MESSAGE(eng.Prove(B.data(), pb) && pb.present && std::memcmp(pb.leaf.data(), B.data(), 48) == 0,
                        "Prove(B) still succeeds with leaf == B");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(placed_record_corruption_is_rejected) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto rd_u32 = [](const std::vector<uint8_t>& v, size_t p) {
    return (uint32_t)v[p] | ((uint32_t)v[p + 1] << 8) | ((uint32_t)v[p + 2] << 16) | ((uint32_t)v[p + 3] << 24);
  };
  auto patch_prim = [&](std::vector<uint8_t>& rec, uint8_t kind, uint64_t new_a) {
    const size_t aj_off = 4 + rd_u32(rec, 0);
    const size_t aj_body = aj_off + 4;
    const uint32_t count = rd_u32(rec, aj_body);
    for (uint32_t k = 0; k < count; ++k) {
      const size_t p = aj_body + 4 + 17u * k;
      if (rec[p] == kind) {
        for (int b = 0; b < 8; ++b)
          rec[p + 1 + b] = (uint8_t)((new_a >> (8 * b)) & 0xff);
        return true;
      }
    }
    return false;
  };
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  {
    const fs::path dir = fs::temp_directory_path() / "specie-placed-corrupt-seth";
    fs::remove_all(dir);
    CoinState eng(dir);
    const Word pre = eng.Root();
    L::PlacedBlock b;
    b.txs.push_back({{}, {{W(0x10), 0}}});
    Word r1{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(eng.ApplyPlaced(b, r1, rec) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    std::vector<uint8_t> bad = rec;
    BOOST_REQUIRE_MESSAGE(patch_prim(bad, 0, 1), "the record must contain a SetH primitive to corrupt");
    Word out{};
    BOOST_CHECK_MESSAGE(
        eng.RevertPlaced(bad, out) == L::CoinStateStatus::MALFORMED,
        "a corrupted SetH must be REJECTED — undo would set a wrong high-water while the root still reverts");
    BOOST_CHECK_MESSAGE(eng.Root() == r1 && eng.Contains(W(0x10).data()), "the rejected revert changed nothing");
    BOOST_CHECK(eng.RevertPlaced(rec, out) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(std::memcmp(out.data(), pre.data(), 48) == 0, "valid revert restores the pre-apply root");
    // The deep check reads the durable store, so it is run on a checkpointed engine.
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    BOOST_CHECK(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);
    BOOST_CHECK(!eng.Contains(W(0x10).data()));
    fs::remove_all(dir);
  }

  {
    const fs::path dir = fs::temp_directory_path() / "specie-placed-corrupt-slot";
    fs::remove_all(dir);
    CoinState eng(dir);
    const Word c0 = W(0x21), c1 = W(0x22), c2 = W(0x23);
    L::PlacedBlock setup;
    setup.txs.push_back({{}, {{c0, 0}, {c1, 1}, {c2, 2}}});
    Word r{};
    std::vector<uint8_t> rec_setup;
    BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rec_setup) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    L::PlacedBlock free;
    free.txs.push_back({{{c0, 0}}, {}});
    std::vector<uint8_t> rec_free;
    BOOST_REQUIRE(eng.ApplyPlaced(free, r, rec_free) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    const Word parent = eng.Root();

    L::PlacedBlock test;
    test.txs.push_back({{}, {{W(0x24), 0}}});
    Word rt{};
    std::vector<uint8_t> rec_test;
    BOOST_REQUIRE(eng.ApplyPlaced(test, rt, rec_test) == L::CoinStateStatus::OK);
    std::vector<uint8_t> bad = rec_test;
    BOOST_REQUIRE_MESSAGE(patch_prim(bad, 2, 1), "the record must contain a FreeErase primitive to corrupt");
    Word out{};
    BOOST_CHECK_MESSAGE(
        eng.RevertPlaced(bad, out) == L::CoinStateStatus::MALFORMED,
        "a wrong-slot FreeErase must be REJECTED — the allocator would free a slot the tree still occupies");
    BOOST_CHECK_MESSAGE(eng.Root() == rt && eng.Contains(W(0x24).data()), "the rejected revert changed nothing");
    BOOST_CHECK(eng.RevertPlaced(rec_test, out) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(std::memcmp(out.data(), parent.data(), 48) == 0, "valid revert restores the parent root");
    BOOST_CHECK(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);
    std::vector<uint64_t> next;
    BOOST_CHECK_MESSAGE(eng.PeekCreates(1, next) && next.size() == 1 && next[0] == 0,
                        "the parent free slot 0 is free again after the valid revert");
    fs::remove_all(dir);
  }

  {
    const fs::path dir = fs::temp_directory_path() / "specie-placed-corrupt-hw";
    fs::remove_all(dir);
    CoinState eng(dir);
    L::PlacedBlock a;
    a.txs.push_back({{}, {{W(0x30), 0}}});
    Word r{};
    std::vector<uint8_t> rec_a;
    BOOST_REQUIRE(eng.ApplyPlaced(a, r, rec_a) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    const Word parent = eng.Root();

    L::PlacedBlock b;
    b.txs.push_back({{}, {{W(0x31), 1}}});
    Word rt{};
    std::vector<uint8_t> rec_b;
    BOOST_REQUIRE(eng.ApplyPlaced(b, rt, rec_b) == L::CoinStateStatus::OK);
    std::vector<uint8_t> bad = rec_b;
    BOOST_REQUIRE_MESSAGE(patch_prim(bad, 0, 0), "the record must contain a SetH primitive to corrupt");
    Word out{};
    BOOST_CHECK_MESSAGE(
        eng.RevertPlaced(bad, out) == L::CoinStateStatus::MALFORMED,
        "a SetH set too LOW must be REJECTED — undo would leave occupied slot 0 beyond the high-water mark");
    BOOST_CHECK_MESSAGE(eng.Root() == rt && eng.Contains(W(0x31).data()), "the rejected revert changed nothing");
    BOOST_CHECK(eng.RevertPlaced(rec_b, out) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(std::memcmp(out.data(), parent.data(), 48) == 0, "valid revert restores the parent root");
    BOOST_CHECK(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);
    std::vector<uint64_t> next;
    BOOST_CHECK_MESSAGE(eng.PeekCreates(1, next) && next.size() == 1 && next[0] == 1,
                        "the high-water is back at 1 after the valid revert");
    fs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(forward_rejects_a_noncanonical_recovery_commitment) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  const fs::path sdir = fs::temp_directory_path() / "specie-fwd-noncanon-src";
  fs::remove_all(sdir);
  std::vector<uint8_t> rec;
  {
    CoinState src(sdir);
    L::PlacedBlock b;
    b.txs.push_back({{}, {{Wc(0x10), 0}, {Wc(0x11), 1}}});
    Word r{};
    BOOST_REQUIRE(src.ApplyPlaced(b, r, rec) == L::CoinStateStatus::OK);
  }

  {
    const fs::path okd = fs::temp_directory_path() / "specie-fwd-noncanon-ok";
    fs::remove_all(okd);
    CoinState dst(okd);
    Word out{};
    BOOST_REQUIRE_MESSAGE(
        dst.ApplyPlacedRecordForward(rec, out) == L::CoinStateStatus::OK,
        "the unpatched two-output record must roll forward cleanly (control for the rejection below)");
    fs::remove_all(okd);
  }

  std::vector<uint8_t> bad = rec;
  BOOST_REQUIRE(bad.size() >= 78);
  const uint32_t noncanon = 0x7FFFFFFFu;
  for (int i = 0; i < 4; ++i)
    bad[74 + i] = static_cast<uint8_t>((noncanon >> (8 * i)) & 0xff);

  const fs::path ddir = fs::temp_directory_path() / "specie-fwd-noncanon-dst";
  fs::remove_all(ddir);
  CoinState dst(ddir);
  const Word pre = dst.Root();
  Word out{};
  out[0] = 0xCD;
  const L::CoinStateStatus st = dst.ApplyPlacedRecordForward(bad, out);
  BOOST_CHECK_MESSAGE(
      st == L::CoinStateStatus::CORRUPT,
      "a non-canonical recorded commitment must be rejected as CORRUPT before forward_placed mutates the engine");
  const Word post = dst.Root();
  BOOST_CHECK_MESSAGE(std::memcmp(post.data(), pre.data(), 48) == 0,
                      "a rejected roll-forward must leave the engine root unchanged (rejected before any mutation)");
  Word sentinel{};
  sentinel[0] = 0xCD;
  BOOST_CHECK_MESSAGE(std::memcmp(out.data(), sentinel.data(), 48) == 0,
                      "a rejected roll-forward must leave the out_root output parameter unchanged (only set on OK)");

  fs::remove_all(ddir);
  fs::remove_all(sdir);
}

namespace {
bool PatchAllocRange(std::vector<uint8_t>& rec, uint8_t kind, uint64_t new_a, uint64_t new_b) {
  auto rd_u32 = [](const std::vector<uint8_t>& v, size_t p) {
    return (uint32_t)v[p] | ((uint32_t)v[p + 1] << 8) | ((uint32_t)v[p + 2] << 16) | ((uint32_t)v[p + 3] << 24);
  };
  const size_t aj_off = 4 + rd_u32(rec, 0);
  const size_t aj_body = aj_off + 4;
  const uint32_t count = rd_u32(rec, aj_body);
  for (uint32_t k = 0; k < count; ++k) {
    const size_t p = aj_body + 4 + 17u * k;
    if (rec[p] != kind)
      continue;
    for (int b = 0; b < 8; ++b)
      rec[p + 1 + b] = (uint8_t)((new_a >> (8 * b)) & 0xff);
    for (int b = 0; b < 8; ++b)
      rec[p + 1 + 8 + b] = (uint8_t)((new_b >> (8 * b)) & 0xff);
    return true;
  }
  return false;
}
}

BOOST_AUTO_TEST_CASE(placed_record_count_preserving_hole_range_substitution_is_rejected) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  const fs::path dir = fs::temp_directory_path() / "specie-placed-holerange-split";
  fs::remove_all(dir);
  CoinState eng(dir);

  L::PlacedBlock parent_blk;
  parent_blk.txs.push_back({{}, {{W(0x10), 10}}});
  Word r{};
  std::vector<uint8_t> rec_parent;
  BOOST_REQUIRE(eng.ApplyPlaced(parent_blk, r, rec_parent) == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  const Word parent = eng.Root();

  L::PlacedBlock child;
  child.txs.push_back({{}, {{W(0x15), 5}}});
  Word rc{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(eng.ApplyPlaced(child, rc, rec) == L::CoinStateStatus::OK);

  std::vector<uint8_t> bad = rec;
  BOOST_REQUIRE_MESSAGE(PatchAllocRange(bad, 4, 1, 11),
                        "the child record must contain a HoleErase range (the split's erase) to corrupt");

  Word out{};
  BOOST_CHECK_MESSAGE(
      eng.RevertPlaced(bad, out) == L::CoinStateStatus::MALFORMED,
      "a count-preserving hole-range substitution (HoleErase(0,10)->(1,11)) must be rejected by the replay-and-"
      "compare preflight — the regenerated ranges differ from the corrupted ones");
  BOOST_CHECK(eng.RevertPlaced(rec, out) == L::CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(std::memcmp(out.data(), parent.data(), 48) == 0, "valid revert restores the parent root");
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(placed_record_inapplicable_hole_range_is_a_tight_fail_stop) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  const fs::path dir = fs::temp_directory_path() / "specie-placed-holerange-failstop";
  fs::remove_all(dir);
  Word parent{};
  std::vector<uint8_t> rec, bad;
  {
    CoinState eng(dir);
    L::PlacedBlock setup;
    setup.txs.push_back({{}, {{W(0x01), 0}, {W(0x02), 1}, {W(0x03), 2}}});
    Word r{};
    std::vector<uint8_t> rec_setup;
    BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rec_setup) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    parent = eng.Root();
    L::PlacedBlock sparse;
    sparse.txs.push_back({{}, {{W(0x11), 10}}});
    Word rs{};
    BOOST_REQUIRE(eng.ApplyPlaced(sparse, rs, rec) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    bad = rec;
    BOOST_REQUIRE_MESSAGE(PatchAllocRange(bad, 3, 4, 10), "the record must contain a HoleIns range to corrupt");
  }

  {
    CoinState eng(dir);
    Word out{};
    BOOST_CHECK(eng.RevertPlaced(rec, out) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(std::memcmp(out.data(), parent.data(), 48) == 0, "valid revert restores the parent root");
  }
  {
    const pid_t pid = fork();
    BOOST_REQUIRE(pid >= 0);
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      CoinState eng(dir);
      Word out{};
      const auto st = eng.RevertPlaced(bad, out);
      _exit(st == L::CoinStateStatus::OK ? 0 : 3);
    }
    int status = 0;
    BOOST_REQUIRE(waitpid(pid, &status, 0) == pid);
    BOOST_CHECK_MESSAGE(
        WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
        "an inapplicable hole range must fail-stop via SIGABRT inside the preflight's scratch undo — never "
        "complete the revert (a clean exit or any other signal is wrong)");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(restart_after_a_sparse_placement_recovers_the_hole_set_and_passes_a_deep_fsck) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  using Consistency = L::ICoinState::Consistency;
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  const fs::path dir = fs::temp_directory_path() / "specie-placed-restart-sparse";
  fs::remove_all(dir);

  std::string r_sparse;
  {
    CoinState eng(dir);
    L::PlacedBlock setup;
    setup.txs.push_back({{}, {{W(0x01), 0}, {W(0x02), 1}, {W(0x03), 2}}});
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rec) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);

    L::PlacedBlock sparse;
    sparse.txs.push_back({{}, {{W(0x11), 10}}});
    Word rs{};
    std::vector<uint8_t> rec_s;
    BOOST_REQUIRE(eng.ApplyPlaced(sparse, rs, rec_s) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    r_sparse = Disp(eng.Root());

    std::vector<uint64_t> peek;
    BOOST_REQUIRE(eng.PeekCreates(1, peek) && peek.size() == 1);
    BOOST_CHECK_MESSAGE(peek[0] == 3, "pre-restart: next create draws the lowest hole (slot 3)");
  }

  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) == r_sparse, "reopen recovered the sparse root exactly");
    BOOST_CHECK_MESSAGE(
        eng.CheckConsistency(true) == Consistency::Ok,
        "deep fsck Ok on the reopened engine — the hole-set was reconstructed, not just the high-water");
    std::vector<uint64_t> peek;
    BOOST_REQUIRE(eng.PeekCreates(1, peek) && peek.size() == 1);
    BOOST_CHECK_MESSAGE(peek[0] == 3, "post-restart: next create still draws the recovered lowest hole (slot 3)");

    L::PlacedBlock fill;
    fill.txs.push_back({{}, {{W(0x12), 3}}});
    Word rf{};
    std::vector<uint8_t> rec_f;
    BOOST_REQUIRE(eng.ApplyPlaced(fill, rf, rec_f) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(Disp(eng.Root()) != r_sparse, "filling the hole moved the root");
    Word back{};
    BOOST_REQUIRE(eng.RevertPlaced(rec_f, back) == L::CoinStateStatus::OK);
    BOOST_CHECK_MESSAGE(Disp(back) == r_sparse, "revert restored the recovered sparse root exactly");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(placed_record_framing_and_codec_negatives_are_malformed) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  auto rd_u32 = [](const std::vector<uint8_t>& v, size_t p) {
    return (uint32_t)v[p] | ((uint32_t)v[p + 1] << 8) | ((uint32_t)v[p + 2] << 16) | ((uint32_t)v[p + 3] << 24);
  };
  auto wr_u32 = [](std::vector<uint8_t>& v, size_t p, uint32_t x) {
    for (int b = 0; b < 4; ++b)
      v[p + b] = (uint8_t)((x >> (8 * b)) & 0xff);
  };

  const fs::path sdir = fs::temp_directory_path() / "specie-framing-neg-src";
  fs::remove_all(sdir);
  std::vector<uint8_t> rec;
  {
    CoinState src(sdir);
    L::PlacedBlock b;
    b.txs.push_back({{}, {{Wc(0x10), 0}, {Wc(0x11), 1}}});
    Word r{};
    BOOST_REQUIRE(src.ApplyPlaced(b, r, rec) == L::CoinStateStatus::OK);
  }
  BOOST_REQUIRE(rec.size() > 12);

  const fs::path ddir = fs::temp_directory_path() / "specie-framing-neg-dst";
  fs::remove_all(ddir);
  CoinState dst(ddir);
  const Word genesis = dst.Root();
  auto expect_malformed = [&](std::vector<uint8_t> v, const char* tag) {
    Word out{};
    out[0] = 0xEE;
    const auto st = dst.ApplyPlacedRecordForward(v, out);
    BOOST_CHECK_MESSAGE(st == L::CoinStateStatus::MALFORMED,
                        std::string("framing/codec negative must be MALFORMED: ") + tag);
    const Word post = dst.Root();
    BOOST_CHECK_MESSAGE(std::memcmp(post.data(), genesis.data(), 48) == 0,
                        std::string("a MALFORMED decode must not mutate the engine: ") + tag);
  };

  {
    auto v = rec;
    v.pop_back();
    expect_malformed(v, "truncated (short by one byte)");
  }
  {
    auto v = rec;
    wr_u32(v, 0, rd_u32(v, 0) + 1000);
    expect_malformed(v, "pj_len overstated past the buffer");
  }
  {
    auto v = rec;
    v.push_back(0x00);
    expect_malformed(v, "trailing byte (record must self-delimit exactly)");
  }
  {
    auto v = rec;
    v[8] = 2;
    expect_malformed(v, "bad PlacedJournal ev tag (>Freed)");
  }
  {
    auto v = rec;
    const size_t aj_body = 4 + rd_u32(v, 0) + 4;
    v[aj_body + 4] = 7;
    expect_malformed(v, "unknown alloc-prim kind (>PendErase)");
  }
  {
    auto v = rec;
    BOOST_REQUIRE_MESSAGE(PatchAllocRange(v, 0, 0, 5), "record must carry a SetH to make value-invalid");
    expect_malformed(v, "value-invalid prim (SetH with b!=0)");
  }

  fs::remove_all(ddir);
  fs::remove_all(sdir);
}

BOOST_AUTO_TEST_CASE(forward_recompute_compare_rejects_a_tampered_recorded_journal) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };

  const fs::path sdir = fs::temp_directory_path() / "specie-fwd-tamper-src";
  fs::remove_all(sdir);
  std::vector<uint8_t> rec;
  {
    CoinState src(sdir);
    L::PlacedBlock b;
    b.txs.push_back({{}, {{Wc(0x10), 0}, {Wc(0x11), 1}}});
    Word r{};
    BOOST_REQUIRE(src.ApplyPlaced(b, r, rec) == L::CoinStateStatus::OK);
  }

  {
    const fs::path okd = fs::temp_directory_path() / "specie-fwd-tamper-ok";
    fs::remove_all(okd);
    CoinState dst(okd);
    Word out{};
    BOOST_REQUIRE(dst.ApplyPlacedRecordForward(rec, out) == L::CoinStateStatus::OK);
    fs::remove_all(okd);
  }

  std::vector<uint8_t> bad = rec;
  BOOST_REQUIRE_MESSAGE(PatchAllocRange(bad, 0, 7, 0), "record must carry a SetH to tamper");

  const fs::path ddir = fs::temp_directory_path() / "specie-fwd-tamper-dst";
  fs::remove_all(ddir);
  CoinState dst(ddir);
  Word out{};
  BOOST_CHECK_MESSAGE(
      dst.ApplyPlacedRecordForward(bad, out) == L::CoinStateStatus::CORRUPT,
      "a recorded aj that disagrees with the recomputed placement must be CORRUPT (the recompute-compare); "
      "without that compare the tamper is silently accepted and only bites the later revert");
  fs::remove_all(ddir);
  fs::remove_all(sdir);
}

BOOST_AUTO_TEST_CASE(durable_apply_mid_block_reject_rolls_back_to_a_consistent_engine) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  const fs::path dir = fs::temp_directory_path() / "specie-durable-reject-rollback";
  fs::remove_all(dir);
  CoinState eng(dir);
  const Word genesis = eng.Root();
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);

  L::PlacedBlock b;
  b.coinbase_matured.push_back({Wc(0x10), 0});
  b.txs.push_back({{{Wc(0x99), 5}}, {}});
  Word r{};
  std::vector<uint8_t> rec;
  BOOST_CHECK_MESSAGE(eng.ApplyPlaced(b, r, rec) == L::CoinStateStatus::REJECTED,
                      "a mid-block placement reject must surface as REJECTED, not OK or a poison/throw");
  BOOST_CHECK_MESSAGE(
      std::memcmp(eng.Root().data(), genesis.data(), 48) == 0,
      "the fail() path must undo the partially-applied block (the coinbase create @0) — engine back at genesis");
  BOOST_CHECK_MESSAGE(!eng.Contains(Wc(0x10).data()), "the partially created coinbase coin is not in the map");
  BOOST_CHECK(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);
  {
    L::ICoinState::AllocatorSnapshot snap;
    BOOST_REQUIRE(eng.TestAllocatorSnapshot(snap));
    BOOST_CHECK_MESSAGE(
        snap.h == 0 && snap.free.empty() && snap.holes.empty() && snap.pending.empty(),
        "the allocator is back at the genesis state (h=0, no free, holes or pending), got h=" << snap.h);
  }

  L::PlacedBlock ok;
  ok.coinbase_matured.push_back({Wc(0x20), 0});
  Word r2{};
  std::vector<uint8_t> rec2;
  BOOST_CHECK_MESSAGE(
      eng.ApplyPlaced(ok, r2, rec2) == L::CoinStateStatus::OK,
      "after a rejected+rolled-back block a VALID apply must still succeed — the engine was left consistent, not poisoned");
  BOOST_CHECK(eng.Contains(Wc(0x20).data()));
  BOOST_CHECK(eng.Checkpoint() == L::CoinStateStatus::OK);
  BOOST_CHECK(eng.CheckConsistency(true) == L::ICoinState::Consistency::Ok);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(revert_restores_a_nonempty_parent_free_set) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  const fs::path dir = fs::temp_directory_path() / "specie-revert-nonempty-free";
  fs::remove_all(dir);
  CoinState eng(dir);

  L::PlacedBlock setup;
  setup.txs.push_back({{}, {{Wc(0x21), 0}, {Wc(0x22), 1}, {Wc(0x23), 2}}});
  Word r{};
  std::vector<uint8_t> rs;
  BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rs) == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);

  L::PlacedBlock freeb;
  freeb.txs.push_back({{{Wc(0x21), 0}}, {}});
  Word r2{};
  std::vector<uint8_t> rf;
  BOOST_REQUIRE(eng.ApplyPlaced(freeb, r2, rf) == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  const Word parent = eng.Root();

  std::vector<uint64_t> peek;
  BOOST_REQUIRE(eng.PeekCreates(1, peek) && peek.size() == 1 && peek[0] == 0);

  L::PlacedBlock child;
  child.txs.push_back({{}, {{Wc(0x24), 0}}});
  Word r3{};
  std::vector<uint8_t> rc;
  BOOST_REQUIRE(eng.ApplyPlaced(child, r3, rc) == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);

  Word back{};
  BOOST_REQUIRE(eng.RevertPlaced(rc, back) == L::CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(std::memcmp(back.data(), parent.data(), 48) == 0, "revert restores the parent tree root");
  std::vector<uint64_t> peek2;
  BOOST_REQUIRE(eng.PeekCreates(1, peek2));
  BOOST_CHECK_MESSAGE(
      peek2.size() == 1 && peek2[0] == 0,
      "the exact undo RESTORED the committed free-set {0} — the producer recycles slot 0 next, not a high-water "
      "slot 3 (a rebuild-from that lost the free-set, which coincides with exact undo only for free=∅, would give 3)");
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(durable_equal_commitment_coins_spend_per_slot_across_blocks) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  auto Wc = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  const fs::path dir = fs::temp_directory_path() / "specie-equal-commitment-xblock";
  fs::remove_all(dir);
  CoinState eng(dir);
  const Word C = Wc(0x55);

  L::PlacedBlock b1;
  b1.txs.push_back({{}, {{C, 0}, {C, 1}}});
  Word r{};
  std::vector<uint8_t> j1;
  BOOST_REQUIRE(eng.ApplyPlaced(b1, r, j1) == L::CoinStateStatus::OK);
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  specie::ledger::MembershipProof p0, p1;
  BOOST_REQUIRE(eng.ProveIndex(0, p0) && p0.present);
  BOOST_REQUIRE(eng.ProveIndex(1, p1) && p1.present);

  L::PlacedBlock b2;
  b2.txs.push_back({{{C, 0}}, {}});
  Word r2{};
  std::vector<uint8_t> j2;
  BOOST_REQUIRE_MESSAGE(eng.ApplyPlaced(b2, r2, j2) == L::CoinStateStatus::OK, "spend of C@0 succeeds");
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  specie::ledger::MembershipProof q0, q1;
  eng.ProveIndex(0, q0);
  eng.ProveIndex(1, q1);
  BOOST_CHECK_MESSAGE(!q0.present, "slot 0 is now empty (C@0 spent)");
  BOOST_CHECK_MESSAGE(q1.present, "slot 1 STILL holds the equal-commitment coin — NOT collapsed with C@0");

  L::PlacedBlock b3;
  b3.txs.push_back({{{C, 1}}, {}});
  Word r3{};
  std::vector<uint8_t> j3;
  BOOST_CHECK_MESSAGE(
      eng.ApplyPlaced(b3, r3, j3) == L::CoinStateStatus::OK,
      "spend of the SECOND equal-commitment coin C@1 in a LATER block must succeed — the multimap keys by slot, "
      "so the earlier C@0 spend must not have consumed C@1 (collapsing them would reject this as InputSlotMismatch)");
  BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  specie::ledger::MembershipProof s1;
  eng.ProveIndex(1, s1);
  BOOST_CHECK_MESSAGE(!s1.present, "slot 1 is now empty too (both equal-commitment coins spent)");
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(durable_live_slot_hole_slide_is_caught_as_live_slot_marked_empty) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  using Consistency = L::ICoinState::Consistency;
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  auto holekey = [](uint64_t s) {
    std::string k = "O";
    for (int b = 7; b >= 0; --b)
      k.push_back((char)((s >> (8 * b)) & 0xff));
    return k;
  };
  auto u64le = [](uint64_t x) {
    std::string s;
    for (int b = 0; b < 8; ++b)
      s.push_back((char)((x >> (8 * b)) & 0xff));
    return s;
  };

  const fs::path dir = fs::temp_directory_path() / "specie-live-slot-hole-slide";
  fs::remove_all(dir);
  {
    CoinState eng(dir);
    L::PlacedBlock setup;
    setup.txs.push_back({{}, {{W(0x01), 0}, {W(0x02), 1}, {W(0x03), 2}}});
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rec) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    L::PlacedBlock sparse;
    sparse.txs.push_back({{}, {{W(0x11), 10}}});
    Word rs{};
    std::vector<uint8_t> rec_s;
    BOOST_REQUIRE(eng.ApplyPlaced(sparse, rs, rec_s) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.CheckConsistency(true) == Consistency::Ok);
  }
  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    BOOST_REQUIRE(leveldb::DB::Open(o, dir.string(), &db).ok());
    leveldb::WriteOptions wo;
    wo.sync = true;
    BOOST_REQUIRE(db->Delete(wo, holekey(3)).ok());
    BOOST_REQUIRE(db->Put(wo, holekey(2), u64le(9)).ok());
    delete db;
  }
  {
    CoinState eng(dir);
    BOOST_REQUIRE_MESSAGE(
        !eng.FailedOpen(),
        "reopen must SUCCEED — [2,9) is a canonical hole set, so the cheap check passes and the engine is live");
    BOOST_CHECK_MESSAGE(
        eng.CheckConsistency(true) == Consistency::LiveSlotMarkedEmpty,
        "the deep fsck must flag a hole covering LIVE slot 2 as LiveSlotMarkedEmpty — the count/correspondence/"
        "hash witnesses all pass under this count-preserving slide, only the per-slot check catches it");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(durable_noncanonical_hole_set_refuses_reopen) {
  namespace fs = std::filesystem;
  namespace L = specie::ledger;
  using Consistency = L::ICoinState::Consistency;
  auto W = [](uint8_t s) {
    Word w{};
    w[0] = s;
    return w;
  };
  auto holekey = [](uint64_t s) {
    std::string k = "O";
    for (int b = 7; b >= 0; --b)
      k.push_back((char)((s >> (8 * b)) & 0xff));
    return k;
  };
  auto u64le = [](uint64_t x) {
    std::string s;
    for (int b = 0; b < 8; ++b)
      s.push_back((char)((x >> (8 * b)) & 0xff));
    return s;
  };

  const fs::path dir = fs::temp_directory_path() / "specie-noncanonical-holes";
  fs::remove_all(dir);
  {
    CoinState eng(dir);
    L::PlacedBlock setup;
    setup.txs.push_back({{}, {{W(0x01), 0}, {W(0x02), 1}, {W(0x03), 2}}});
    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(eng.ApplyPlaced(setup, r, rec) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
    L::PlacedBlock sparse;
    sparse.txs.push_back({{}, {{W(0x11), 10}}});
    Word rs{};
    std::vector<uint8_t> rec_s;
    BOOST_REQUIRE(eng.ApplyPlaced(sparse, rs, rec_s) == L::CoinStateStatus::OK);
    BOOST_REQUIRE(eng.Checkpoint() == L::CoinStateStatus::OK);
  }
  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    BOOST_REQUIRE(leveldb::DB::Open(o, dir.string(), &db).ok());
    leveldb::WriteOptions wo;
    wo.sync = true;
    BOOST_REQUIRE(db->Put(wo, holekey(3), u64le(6)).ok());
    BOOST_REQUIRE(db->Put(wo, holekey(6), u64le(10)).ok());
    delete db;
  }
  {
    CoinState eng(dir);
    BOOST_CHECK_MESSAGE(
        eng.FailedOpen(),
        "a non-canonical (adjacent) hole set must fail the engine's cheap holes_canonical check on reopen — "
        "the node surfaces that as FailedOpen (startup refusal), the engine-internal verdict being HoleSetNotCanonical");
    BOOST_CHECK_MESSAGE(
        eng.CheckConsistency(false) == Consistency::MissingHighWater,
        "and CheckConsistency must report non-Ok (node_context treats any non-Ok as FATAL and refuses to serve)");
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
