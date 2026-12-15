// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exhaustive model check of the commit/recovery protocol's crash atomicity (old-XOR-new).
// Fork plus SIGKILL tests spot-check a few crash points; this enumerates the whole abstract space.
// A commit durably writes 5 ranges in order: nodes, meta, map 'K', free 'F', H. A single leveldb
// WriteBatch with sync is taken as atomic. The 4 gaps between ranges may each be a batch boundary,
// giving 16 designs; a crash can land after any prefix of a design's batches.
// Property: after a crash every range is at the same version (all old or all new). A mixed
// version vector is a torn checkpoint.
// Result: exactly one design, the single atomic batch with no boundaries, is torn-free.
// So a checkpoint's durable writes must go in one atomic WriteBatch. A crash mid-revert recovers
// the last checkpoint because revert writes nothing durable until the next commit.
#include <cstdio>
#include <string>
#include <vector>

static const int R = 5;
static const char* RNAME[R] = {"nodes", "meta", "map'K'", "free'F'", "H"};

static std::vector<std::vector<int>> batches_of(int mask) {
  std::vector<std::vector<int>> b;
  std::vector<int> cur{0};
  for (int g = 1; g < R; g++) {
    if (mask & (1 << (g - 1))) {
      b.push_back(cur);
      cur.clear();
    }
    cur.push_back(g);
  }
  b.push_back(cur);
  return b;
}

static bool design_is_safe(int mask, std::string& witness) {
  auto batches = batches_of(mask);
  int nb = (int)batches.size();
  for (int done = 0; done <= nb; done++) {
    int ver[R];
    for (int i = 0; i < R; i++)
      ver[i] = 0;
    for (int g = 0; g < done; g++)
      for (int idx : batches[g])
        ver[idx] = 1;
    bool all0 = true, all1 = true;
    for (int i = 0; i < R; i++) {
      all0 &= (ver[i] == 0);
      all1 &= (ver[i] == 1);
    }
    if (!all0 && !all1) {
      witness = "after " + std::to_string(done) + "/" + std::to_string(nb) + " batches: [";
      for (int i = 0; i < R; i++)
        witness += std::string(RNAME[i]) + "=v" + std::to_string(ver[i]) + (i + 1 < R ? " " : "");
      witness += "]";
      return false;
    }
  }
  return true;
}

int main() {
  printf("=== commit/recovery crash-atomicity: EXHAUSTIVE model check (2^%d = %d designs x all crash points) ===\n",
         R - 1,
         1 << (R - 1));

  int safe_count = 0, safe_mask = -1, states = 0;
  std::string aux_split_witness;
  for (int mask = 0; mask < (1 << (R - 1)); mask++) {
    std::string w;
    bool safe = design_is_safe(mask, w);
    states += (int)batches_of(mask).size() + 1;
    if (safe) {
      safe_count++;
      safe_mask = mask;
    }
    if (mask == (1 << 1))
      aux_split_witness = w;
  }

  printf("  explored %d (design, crash-point) states.\n", states);
  printf("  crash-safe (old-XOR-new at every crash point) designs: %d of %d\n", safe_count, 1 << (R - 1));
  printf("  the ONLY safe design is mask=%d -> %s\n",
         safe_mask,
         safe_mask == 0 ? "ONE atomic WriteBatch over all 5 ranges (the same-batch rule)" : "??");
  printf("  NEGATIVE witness — splitting the aux off the tree {nodes,meta} | {map,free,H} is TORN:\n    %s\n",
         aux_split_witness.c_str());

  bool ok = (safe_count == 1) && (safe_mask == 0) && !aux_split_witness.empty();
  printf("==== model check: %s — only the single atomic WriteBatch is crash-safe; every split is torn ====\n",
         ok ? "PASS" : "FAIL");
  return ok ? 0 : 1;
}
