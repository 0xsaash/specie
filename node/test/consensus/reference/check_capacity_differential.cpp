// Differential check of the C++ block capacity ladder against the Rust authority.
// Reads vectors from the Rust generator and compares block_segment_count, block_capacity_segs,
// block_capacity_load and block_capacity_class (hand-written mirrors in ledger.hpp) on every row.
// A silent divergence would let a node accept a block the circuit cannot represent, which stalls
// liveness; the boundary rows catch exactly that. Fails if the file has too few rows or no row
// refused by the ladder, since agreement would then prove nothing.
// Regenerate: cargo test --release --test capacity_class_vectors -- --ignored dump_capacity_vectors
// (in prover/validity). Run: make check-capacity-differential.
#include "ledger.hpp"

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

using namespace specie_core;

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../test/fixtures/capacity_class_vectors.txt";
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr,
                 "FAIL: cannot open %s (regenerate with `cargo test --release --test "
                 "capacity_class_vectors -- --ignored dump_capacity_vectors`)\n",
                 path);
    return 2;
  }
  long rows = 0, bad = 0, no_class = 0;
  std::string line;
  while (std::getline(f, line)) {
    if (line.empty() || line[0] == '#')
      continue;
    std::istringstream ls(line);
    uint64_t cb, tin, tout, v2, v3, m, rel, w_segs, w_csegs, w_load, w_class;
    if (!(ls >> cb >> tin >> tout >> v2 >> v3 >> m >> rel >> w_segs >> w_csegs >> w_load >> w_class)) {
      std::printf("  FAIL malformed vector: %s\n", line.c_str());
      bad++;
      continue;
    }
    rows++;
    if (w_class == 0)
      no_class++;
    const uint64_t g_segs = block_segment_count(cb, tin, tout, v2, v3, rel);
    const uint64_t g_csegs = block_capacity_segs(cb, tin, tout, v2, v3, m, rel);
    const uint64_t g_load = block_capacity_load(cb, tin, tout, v2, v3, m, rel);
    const uint64_t g_class = block_capacity_class(g_load);
    if (g_segs != w_segs || g_csegs != w_csegs || g_load != w_load || g_class != w_class) {
      if (bad < 10) {
        std::printf("  FAIL cb=%llu tin=%llu tout=%llu v2=%llu v3=%llu matured=%llu rel=%llu\n"
                    "       segs   C++ %llu vs Rust %llu\n"
                    "       csegs  C++ %llu vs Rust %llu\n"
                    "       load   C++ %llu vs Rust %llu\n"
                    "       class  C++ %llu vs Rust %llu\n",
                    (unsigned long long)cb,
                    (unsigned long long)tin,
                    (unsigned long long)tout,
                    (unsigned long long)v2,
                    (unsigned long long)v3,
                    (unsigned long long)m,
                    (unsigned long long)rel,
                    (unsigned long long)g_segs,
                    (unsigned long long)w_segs,
                    (unsigned long long)g_csegs,
                    (unsigned long long)w_csegs,
                    (unsigned long long)g_load,
                    (unsigned long long)w_load,
                    (unsigned long long)g_class,
                    (unsigned long long)w_class);
      }
      bad++;
    }
  }

  if (rows < 2000 || no_class == 0) {
    std::printf("FAIL: %ld vector(s), %ld with NO class — the file is not the boundary-weighted "
                "ladder this check needs; regenerate it.\n",
                rows,
                no_class);
    return 2;
  }
  std::printf("==== capacity ladder differential: %ld vectors, %ld refused by the ladder, %ld "
              "mismatch(es) ====\n",
              rows,
              no_class,
              bad);
  return bad == 0 ? 0 : 1;
}
