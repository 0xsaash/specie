// Consensus differential, layer 1: the C++ validator against the Rust reference generator.
// Replays the random blocks in the differential corpus, each with a known verdict (valid, or one
// injected violation), through validate_block in ledger.hpp and requires the BlockReject and
// Reject that the corpus reason maps to.
// The Rust side separately checks that the block AIR agrees with the verdict, so a rule change in
// one engine and not the other breaks this check.
// Regenerate the corpus: cargo test --release differential_dump_corpus -- --ignored (in prover/).
// Run: make check-differential.
#include "differential_corpus.hpp"

#include <cstdint>
#include <cstdio>
#include <vector>

using namespace specie_core;

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../test/fixtures/differential_corpus.txt";
  const std::vector<differential_corpus::Case> cases = differential_corpus::load(path);
  const Params p{F_FEE, FLOOR};
  int pass = 0, fail = 0;

  for (const auto& c : cases) {
    FeeCtx fx{c.base_fee, c.height};
    StateTree st(MAX_DEPTH);
    for (auto& tx : c.txs)
      for (auto& i : tx.inputs) {
        W12 k = i.commit();
        if (!st.contains(k))
          st.insert(k);
      }
    RegistryTree reg;
    for (auto& tx : c.txs)
      if (tx.version == 2 && !reg.contains(tx.chain_id))
        reg.register_chain(tx.chain_id, tx.chain_id);
    Reject sub = Reject::None;
    const BlockReject r = validate_block(c.coinbase, c.txs, st, p, fx, &sub, &reg);
    if (r == c.expect.r && sub == c.expect.sub) {
      pass++;
    } else {
      fail++;
      std::printf("  FAIL line %d verdict=%s reason=%s: C++ BlockReject=%d Reject=%d, expected BlockReject=%d "
                  "Reject=%d\n",
                  c.line,
                  c.verdict.c_str(),
                  c.reason.c_str(),
                  (int)r,
                  (int)sub,
                  (int)c.expect.r,
                  (int)c.expect.sub);
    }
  }

  std::printf("==== C++ <-> Rust-reference differential: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
