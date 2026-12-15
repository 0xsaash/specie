// Consensus differential, layer 1b: the node's ABI path against validate_block and the corpus.
// Runs the differential corpus through specie_ledger_check_block_view, the wrapper the node calls,
// which marshals views, answers membership through an is_live oracle, and narrows the version.
// Per block it requires the ABI's BlockReject and Reject to equal validate_block's on the same block
// and the codes the corpus reason maps to; a negative return (a local fault) always fails.
// The oracle answers live for exactly the input commitments. Corpus transactions carry the default
// fee_max and expiry_height (A_MAX) and no releases, so synthetic blocks then cover fee_max,
// expiry_height, total_release_fees, mint_selector and the oracle-error path.
// Regenerate the corpus: cargo test --release differential_dump_corpus -- --ignored
// (in prover/validity). Run: make check-differential-abi.
#include "differential_corpus.hpp"

#include <ledger/ledger_abi.h>

#include <cstdint>
#include <cstdio>
#include <set>
#include <string>
#include <vector>

using namespace specie_core;

static void w12_to_bytes(const W12& w, uint8_t out[48]) {
  for (int i = 0; i < 12; i++) {
    out[i * 4 + 0] = (uint8_t)(w[i] & 0xFF);
    out[i * 4 + 1] = (uint8_t)((w[i] >> 8) & 0xFF);
    out[i * 4 + 2] = (uint8_t)((w[i] >> 16) & 0xFF);
    out[i * 4 + 3] = (uint8_t)((w[i] >> 24) & 0xFF);
  }
}

static SpecieOutputView to_view(const Output& o) {
  SpecieOutputView v{};
  v.amount = o.amount;
  w12_to_bytes(o.owner, v.owner);
  w12_to_bytes(o.salt, v.salt);
  v.index = o.index;
  return v;
}

struct Oracle {
  std::set<std::vector<uint8_t>> live;
  int32_t error = 0;
};
static int32_t oracle_is_live(const uint8_t* commitment48, void* ctx) {
  auto* o = static_cast<Oracle*>(ctx);
  if (o->error)
    return o->error;
  return o->live.count(std::vector<uint8_t>(commitment48, commitment48 + 48)) ? 1 : 0;
}

static Oracle oracle_for(const std::vector<Tx>& txs) {
  Oracle o;
  for (auto& tx : txs)
    for (auto& i : tx.inputs) {
      uint8_t cb[48];
      w12_to_bytes(i.commit(), cb);
      o.live.insert(std::vector<uint8_t>(cb, cb + 48));
    }
  return o;
}

static StateTree tree_for(const std::vector<Tx>& txs) {
  StateTree st(MAX_DEPTH);
  for (auto& tx : txs)
    for (auto& i : tx.inputs) {
      W12 k = i.commit();
      if (!st.contains(k))
        st.insert(k);
    }
  return st;
}

static int32_t run_abi(const std::vector<Output>& coinbase,
                       const std::vector<Tx>& txs,
                       uint64_t height,
                       uint64_t base_fee,
                       Oracle& oracle,
                       const RegistryTree* reg,
                       uint64_t total_release_fees,
                       int32_t* sub) {
  std::vector<SpecieOutputView> cb_views;
  for (auto& o : coinbase)
    cb_views.push_back(to_view(o));
  std::vector<std::vector<SpecieOutputView>> in_views(txs.size()), out_views(txs.size());
  std::vector<SpecieTxView> tx_views;
  for (size_t t = 0; t < txs.size(); ++t) {
    const Tx& tx = txs[t];
    for (auto& i : tx.inputs)
      in_views[t].push_back(to_view(i));
    for (auto& o : tx.outputs)
      out_views[t].push_back(to_view(o));
    SpecieTxView tv{};
    tv.version = tx.version;
    tv.fee_max = tx.fee_max;
    tv.expiry_height = tx.expiry_height;
    w12_to_bytes(tx.chain_id, tv.chain_id);
    tv.a_lock = tx.a_lock;
    tv.mint_selector = tx.mint_selector;
    w12_to_bytes(tx.dest, tv.dest);
    w12_to_bytes(tx.nonce, tv.nonce);
    tv.inputs = in_views[t].data();
    tv.n_in = in_views[t].size();
    tv.outputs = out_views[t].data();
    tv.n_out = out_views[t].size();
    tx_views.push_back(tv);
  }
  SpecieBlockView view{};
  view.coinbase = cb_views.data();
  view.n_coinbase = cb_views.size();
  view.txs = tx_views.data();
  view.n_txs = tx_views.size();
  *sub = -1;
  return specie_ledger_check_block_view(&view, height, base_fee, oracle_is_live, &oracle, sub, reg, total_release_fees);
}

static W12 w(uint32_t t) {
  W12 x;
  for (int i = 0; i < 12; i++)
    x[i] = (uint32_t)(((uint64_t)t * 2654435761u + i) % KB::P);
  return x;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../test/fixtures/differential_corpus.txt";
  const std::vector<differential_corpus::Case> cases = differential_corpus::load(path);
  const Params p{F_FEE, FLOOR};
  int pass = 0, fail = 0;

  for (const auto& c : cases) {
    StateTree st = tree_for(c.txs);
    RegistryTree reg;
    for (auto& tx : c.txs)
      if (tx.version == 2 && !reg.contains(tx.chain_id))
        reg.register_chain(tx.chain_id, tx.chain_id);
    Reject ref_sub = Reject::None;
    const BlockReject ref_r = validate_block(c.coinbase, c.txs, st, p, FeeCtx{c.base_fee, c.height}, &ref_sub, &reg);

    Oracle oracle = oracle_for(c.txs);
    int32_t abi_sub = 0;
    const int32_t abi_r = run_abi(c.coinbase, c.txs, c.height, c.base_fee, oracle, &reg, 0, &abi_sub);

    const bool ok = abi_r == (int32_t)ref_r && abi_sub == (int32_t)ref_sub && abi_r == (int32_t)c.expect.r &&
                    abi_sub == (int32_t)c.expect.sub;
    if (ok) {
      pass++;
    } else {
      fail++;
      std::printf("  FAIL line %d verdict=%s reason=%s: ABI returned %d sub %d, validate_block %d sub %d, "
                  "corpus reason expects %d sub %d\n",
                  c.line,
                  c.verdict.c_str(),
                  c.reason.c_str(),
                  (int)abi_r,
                  (int)abi_sub,
                  (int)ref_r,
                  (int)ref_sub,
                  (int)c.expect.r,
                  (int)c.expect.sub);
    }
  }
  const int corpus_pass = pass, corpus_fail = fail;

  const uint64_t H = 5, BF = BASE_FEE_GENESIS;
  auto coinbase = [&](uint64_t extra) {
    Output cb{emission(H) + extra, w(900), {}, 0};
    coinbase_salt_12(H, 0, cb.salt.data());
    return std::vector<Output>{cb};
  };
  const Output coin{1000000, w(1), w(2), 0};
  const uint64_t sec = sec_fee(H, coin.amount);
  const uint64_t fee_v1 = realized_fee(BF, vsize(1, 1, 1)) + sec;
  auto spend = [&](uint64_t fee_max, uint64_t expiry) {
    Tx t;
    t.inputs = {coin};
    t.outputs = {Output{coin.amount - fee_v1, w(3), w(4), 1}};
    t.fee_max = fee_max;
    t.expiry_height = expiry;
    return t;
  };
  auto reg_tx = [&](uint64_t expiry) {
    Tx t;
    t.version = 3;
    t.inputs = {coin};
    t.outputs = {Output{coin.amount - REGISTRATION_FEE - realized_fee(BF, vsize(3, 1, 1)) - sec, w(5), w(6), 1}};
    t.chain_id = w(50);
    t.expiry_height = expiry;
    return t;
  };
  const W12 chain = w(60);
  RegistryTree reg_lock;
  reg_lock.register_chain(chain, chain);
  auto lock_tx = [&](uint32_t mint_selector) {
    Tx t;
    t.version = 2;
    t.inputs = {coin};
    t.outputs = {Output{coin.amount - MIN_LOCK_AMOUNT - realized_fee(BF, vsize(2, 1, 1)) - sec, w(7), w(8), 1}};
    t.chain_id = chain;
    t.a_lock = MIN_LOCK_AMOUNT;
    t.mint_selector = mint_selector;
    t.dest = w(9);
    t.nonce = w(10);
    return t;
  };
  const uint64_t rf = release_fee(H, 100000) + release_fee(H, 250000);

  struct Synth {
    const char* name;
    std::vector<Output> cb;
    std::vector<Tx> txs;
    const RegistryTree* reg;
    uint64_t release_fees;
    int32_t want_r;
    Reject want_sub;
    int oracle_mode;
  };
  const int LIVE = 0, ABSENT = 1, ORACLE_ERR = 2;
  const int32_t NONE = (int32_t)BlockReject::None, TXI = (int32_t)BlockReject::TxInvalid,
                CBE = (int32_t)BlockReject::CoinbaseWrongEmission;
  const std::vector<Synth> synth = {
      {"fee_max equal to realized + sec fee", coinbase(sec), {spend(fee_v1, A_MAX)}, nullptr, 0, NONE, Reject::None, 0},
      {"fee_max one unit over the fee", coinbase(sec), {spend(fee_v1 + 1, A_MAX)}, nullptr, 0, NONE, Reject::None, 0},
      {"fee_max one unit under the fee",
       coinbase(sec),
       {spend(fee_v1 - 1, A_MAX)},
       nullptr,
       0,
       TXI,
       Reject::FeeCeilingExceeded,
       0},
      {"v1 expiry_height 0", coinbase(sec), {spend(A_MAX, 0)}, nullptr, 0, TXI, Reject::ExpiredTx, 0},
      {"v1 height one past expiry_height", coinbase(sec), {spend(A_MAX, H - 1)}, nullptr, 0, TXI, Reject::ExpiredTx, 0},
      {"v1 expiry_height equal to height", coinbase(sec), {spend(A_MAX, H)}, nullptr, 0, NONE, Reject::None, 0},
      {"v3 expiry_height 0", coinbase(sec), {reg_tx(0)}, nullptr, 0, TXI, Reject::ExpiredTx, 0},
      {"v3 height one past expiry_height", coinbase(sec), {reg_tx(H - 1)}, nullptr, 0, TXI, Reject::ExpiredTx, 0},
      {"v3 expiry_height equal to height", coinbase(sec), {reg_tx(H)}, nullptr, 0, NONE, Reject::None, 0},
      {"release fees in coinbase and passed exactly",
       coinbase(sec + rf),
       {spend(A_MAX, A_MAX)},
       nullptr,
       rf,
       NONE,
       Reject::None,
       0},
      {"coinbase one unit short of the release fees",
       coinbase(sec + rf - 1),
       {spend(A_MAX, A_MAX)},
       nullptr,
       rf,
       CBE,
       Reject::None,
       0},
      {"release fees in coinbase but omitted from the call",
       coinbase(sec + rf),
       {spend(A_MAX, A_MAX)},
       nullptr,
       0,
       CBE,
       Reject::None,
       0},
      {"v2 mint_selector P - 1", coinbase(sec), {lock_tx(KB::P - 1)}, &reg_lock, 0, NONE, Reject::None, 0},
      {"v2 mint_selector P",
       coinbase(sec),
       {lock_tx(KB::P)},
       &reg_lock,
       0,
       TXI,
       Reject::BridgeLockMalformedCommitment,
       0},
      {"v2 mint_selector 0xFFFFFFFF",
       coinbase(sec),
       {lock_tx(0xFFFFFFFFu)},
       &reg_lock,
       0,
       TXI,
       Reject::BridgeLockMalformedCommitment,
       0},
      {"oracle reports the input absent",
       coinbase(sec),
       {spend(A_MAX, A_MAX)},
       nullptr,
       0,
       TXI,
       Reject::UnknownInput,
       ABSENT},
      {"oracle returns -1", coinbase(sec), {spend(A_MAX, A_MAX)}, nullptr, 0, -2, Reject::None, ORACLE_ERR},
  };

  for (const auto& s : synth) {
    Oracle oracle = oracle_for(s.txs);
    if (s.oracle_mode == ORACLE_ERR)
      oracle.error = -1;
    if (s.oracle_mode == ABSENT)
      oracle.live.clear();
    int32_t abi_sub = 0;
    const int32_t abi_r = run_abi(s.cb, s.txs, H, BF, oracle, s.reg, s.release_fees, &abi_sub);
    bool ok = abi_r == s.want_r;
    if (s.want_r >= 0) {
      ok = ok && abi_sub == (int32_t)s.want_sub;
      if (s.oracle_mode == LIVE) {
        StateTree st = tree_for(s.txs);
        Reject ref_sub = Reject::None;
        const BlockReject ref_r = validate_block(s.cb, s.txs, st, p, FeeCtx{BF, H}, &ref_sub, s.reg, s.release_fees);
        ok = ok && abi_r == (int32_t)ref_r && abi_sub == (int32_t)ref_sub;
      }
    }
    if (ok) {
      pass++;
      std::printf("  OK   %s -> %d sub %d\n", s.name, (int)abi_r, (int)abi_sub);
    } else {
      fail++;
      std::printf("  FAIL %s: ABI returned %d sub %d, expected %d sub %d\n",
                  s.name,
                  (int)abi_r,
                  (int)abi_sub,
                  (int)s.want_r,
                  (int)s.want_sub);
    }
  }

  {
    SpecieBlockView bad{};
    bad.n_txs = 1;
    int32_t sub = 0;
    const int32_t r = specie_ledger_check_block_view(&bad, H, BF, oracle_is_live, nullptr, &sub, nullptr, 0);
    const bool ok =
        r == -1 && specie_ledger_check_block_view(nullptr, H, BF, oracle_is_live, nullptr, &sub, nullptr, 0) == -1;
    (ok ? pass : fail)++;
    std::printf("  %s malformed view (null txs with n_txs 1, null view) -> -1\n", ok ? "OK  " : "FAIL");
  }

  std::printf("==== node ABI <-> C++ authority <-> Rust-reference differential: corpus %d passed, %d failed; "
              "total %d passed, %d failed ====\n",
              corpus_pass,
              corpus_fail,
              pass,
              fail);
  return fail == 0 ? 0 : 1;
}
