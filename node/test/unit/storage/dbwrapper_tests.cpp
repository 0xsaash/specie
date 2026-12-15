// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Smoke tests that the vendored CDBWrapper links against LevelDB and works: open, write, read,
// exists, erase and batch writes. They run on LevelDB's in-memory env and on the real POSIX env,
// where a key must persist across close and reopen. This is the primitive beneath BlockDB.
// The on-disk case uses a temporary directory so the source tree stays clean.

#include <dbwrapper.h>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <string>

BOOST_AUTO_TEST_SUITE(dbwrapper)

BOOST_AUTO_TEST_CASE(memenv_crud) {
  DBParams params{
      .path = "specie-dbwrapper-test",
      .cache_bytes = 1 << 20,
      .memory_only = true,
      .wipe_data = false,
      .obfuscate = false,
  };
  CDBWrapper db(params);
  const std::string k1 = "alpha", k2 = "beta";

  db.Write(k1, std::string("one"));
  std::string v;
  BOOST_CHECK_MESSAGE(db.Read(k1, v) && v == "one", "Write then Read(alpha) == 'one'");
  BOOST_CHECK_MESSAGE(db.Exists(k1), "Exists(alpha) true");
  BOOST_CHECK_MESSAGE(!db.Exists(k2), "Exists(beta) false (never written)");

  db.Write(k1, std::string("uno"));
  BOOST_CHECK_MESSAGE(db.Read(k1, v) && v == "uno", "Read(alpha) == 'uno' after overwrite");

  db.Erase(k1);
  BOOST_CHECK_MESSAGE(!db.Exists(k1), "Exists(alpha) false after erase");
  BOOST_CHECK_MESSAGE(!db.Read(k1, v), "Read(alpha) fails after erase");

  CDBBatch batch(db);
  batch.Write(std::string("b1"), std::string("1"));
  batch.Write(std::string("b2"), std::string("2"));
  db.WriteBatch(batch);
  std::string bv;
  BOOST_CHECK_MESSAGE(db.Read(std::string("b1"), bv) && bv == "1", "Read(b1) == '1' from batch");
  BOOST_CHECK_MESSAGE(db.Read(std::string("b2"), bv) && bv == "2", "Read(b2) == '2' from batch");
}

BOOST_AUTO_TEST_CASE(ondisk_persistence) {
  namespace sfs = std::filesystem;
  const std::string dir = (sfs::temp_directory_path() / "specie-dbwrapper-ondisk").string();
  const fs::path dirp = fs::PathFromString(dir);
  DestroyDB(dir);
  {
    DBParams p{.path = dirp, .cache_bytes = 1 << 20, .memory_only = false, .wipe_data = true, .obfuscate = true};
    CDBWrapper db(p);
    db.Write(std::string("persist"), std::string("value42"));
  }
  {
    DBParams p{.path = dirp, .cache_bytes = 1 << 20, .memory_only = false, .wipe_data = false, .obfuscate = true};
    CDBWrapper db(p);
    std::string v;
    BOOST_CHECK_MESSAGE(db.Read(std::string("persist"), v) && v == "value42",
                        "reopened on disk, key persisted across close/reopen");
  }
  DestroyDB(dir);
}

BOOST_AUTO_TEST_SUITE_END()
