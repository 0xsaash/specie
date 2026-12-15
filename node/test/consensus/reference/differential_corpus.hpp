// Strict reader for differential_corpus.txt, shared by check_differential and check_differential_abi.
// Any unknown keyword, malformed field, or out-of-place line aborts with exit code 2, and every case
// carries the BlockReject and Reject its corpus reason must produce.
#ifndef SPECIE_DIFFERENTIAL_CORPUS_HPP
#define SPECIE_DIFFERENTIAL_CORPUS_HPP

#include "ledger.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace differential_corpus {

using namespace specie_core;

static const int MIN_CASES = 72;

struct Expect {
  BlockReject r;
  Reject sub;
};

struct Case {
  int line = 0;
  uint64_t height = 0, base_fee = 0;
  std::string verdict, reason;
  std::vector<Output> coinbase;
  std::vector<Tx> txs;
  Expect expect{BlockReject::None, Reject::None};
};

inline const std::map<std::pair<std::string, std::string>, Expect>& reason_table() {
  static const std::map<std::pair<std::string, std::string>, Expect> t = {
      {{"valid", "-"}, {BlockReject::None, Reject::None}},
      {{"valid", "v2_lock"}, {BlockReject::None, Reject::None}},
      {{"valid", "v3_register"}, {BlockReject::None, Reject::None}},
      {{"invalid", "non_conserving"}, {BlockReject::TxInvalid, Reject::BadConservation}},
      {{"invalid", "sub_floor"}, {BlockReject::TxInvalid, Reject::BelowFloor}},
      {{"invalid", "coinbase_emission"}, {BlockReject::CoinbaseWrongEmission, Reject::None}},
      {{"invalid", "coinbase_salt"}, {BlockReject::CoinbaseBadSalt, Reject::None}},
      {{"invalid", "over_cap_inputs"}, {BlockReject::TxInvalid, Reject::TooManyInputs}},
      {{"invalid", "reg_underburn"}, {BlockReject::TxInvalid, Reject::FeeBelowMinimum}},
      {{"invalid", "a_lock_below_minimum"}, {BlockReject::TxInvalid, Reject::BridgeLockAmountOutOfRange}},
  };
  return t;
}

[[noreturn]] inline void die(const char* path, int ln, const std::string& why, const std::string& text) {
  std::printf("FAIL: %s:%d: %s: '%.120s'\n", path, ln, why.c_str(), text.c_str());
  std::exit(2);
}

inline W12 parse_w12(const char* path, int ln, const std::string& hex, const std::string& text) {
  if (hex.size() != 96)
    die(path, ln, "word hex is not 96 characters", text);
  W12 w{};
  for (int i = 0; i < 12; i++) {
    const std::string limb = hex.substr(i * 8, 8);
    char* end = nullptr;
    const unsigned long v = std::strtoul(limb.c_str(), &end, 16);
    if (end != limb.c_str() + 8)
      die(path, ln, "word hex has a non-hex character", text);
    w[i] = (uint32_t)v;
  }
  return w;
}

inline std::vector<Case> load(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::printf("FAIL: cannot open %s (regenerate with `cargo test --release differential_dump_corpus -- "
                "--ignored` in prover/validity)\n",
                path);
    std::exit(2);
  }
  std::vector<Case> out;
  uint64_t height = 0, base_fee = BASE_FEE_GENESIS;
  Case cur;
  bool in_case = false, in_tx = false;
  Tx tx;
  std::string line;
  int ln = 0;
  while (std::getline(f, line)) {
    ln++;
    if (line.find_first_not_of(" \t\r") == std::string::npos)
      continue;
    std::istringstream ls(line);
    std::string kw;
    ls >> kw;
    auto done = [&]() {
      std::string extra;
      if (ls.fail() || (ls >> extra))
        die(path, ln, "wrong number of fields for " + kw, line);
    };
    auto need_tx = [&]() {
      if (!in_tx)
        die(path, ln, kw + " outside a TX", line);
    };
    if (kw == "HEIGHT") {
      if (in_case)
        die(path, ln, "HEIGHT inside a case", line);
      ls >> height;
      done();
    } else if (kw == "BASEFEE") {
      if (in_case)
        die(path, ln, "BASEFEE inside a case", line);
      ls >> base_fee;
      done();
    } else if (kw == "CASE") {
      if (in_case)
        die(path, ln, "CASE before the previous END", line);
      cur = Case{};
      cur.line = ln;
      cur.height = height;
      cur.base_fee = base_fee;
      ls >> cur.verdict >> cur.reason;
      done();
      auto it = reason_table().find({cur.verdict, cur.reason});
      if (it == reason_table().end())
        die(path, ln, "no expected BlockReject/Reject mapped for this verdict and reason", line);
      cur.expect = it->second;
      in_case = true;
      in_tx = false;
    } else if (kw == "COINBASE") {
      if (!in_case || in_tx)
        die(path, ln, "COINBASE outside a case header", line);
      uint64_t a = 0;
      std::string o, s;
      ls >> a >> o >> s;
      done();
      cur.coinbase.push_back(Output{a, parse_w12(path, ln, o, line), parse_w12(path, ln, s, line)});
    } else if (kw == "TX") {
      if (!in_case)
        die(path, ln, "TX outside a case", line);
      if (in_tx)
        cur.txs.push_back(tx);
      tx = Tx{};
      int v = -1;
      ls >> v;
      done();
      if (v < 1 || v > 3)
        die(path, ln, "TX version not in 1..3", line);
      tx.version = (uint8_t)v;
      in_tx = true;
    } else if (kw == "IN" || kw == "OUT") {
      need_tx();
      uint64_t a = 0;
      std::string o, s;
      uint32_t idx = 0;
      ls >> a >> o >> s >> idx;
      done();
      Output x{a, parse_w12(path, ln, o, line), parse_w12(path, ln, s, line), idx};
      (kw == "IN" ? tx.inputs : tx.outputs).push_back(x);
    } else if (kw == "LOCK") {
      need_tx();
      uint64_t al = 0;
      uint32_t tid = 0;
      std::string ch;
      ls >> al >> ch >> tid;
      done();
      tx.a_lock = al;
      tx.chain_id = parse_w12(path, ln, ch, line);
      tx.mint_selector = tid;
    } else if (kw == "END") {
      if (!in_case)
        die(path, ln, "END without CASE", line);
      done();
      if (in_tx)
        cur.txs.push_back(tx);
      in_tx = false;
      in_case = false;
      out.push_back(cur);
    } else {
      die(path, ln, "unrecognised keyword", line);
    }
  }
  if (in_case)
    die(path, ln, "corpus ends inside a case", "");
  if ((int)out.size() < MIN_CASES) {
    std::printf("FAIL: %s has %zu case(s), fewer than %d\n", path, out.size(), MIN_CASES);
    std::exit(2);
  }
  for (const auto& kv : reason_table()) {
    bool seen = false;
    for (const auto& c : out)
      seen = seen || (c.verdict == kv.first.first && c.reason == kv.first.second);
    if (!seen) {
      std::printf("FAIL: %s has no case for verdict=%s reason=%s\n",
                  path,
                  kv.first.first.c_str(),
                  kv.first.second.c_str());
      std::exit(2);
    }
  }
  return out;
}

}

#endif
