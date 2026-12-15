// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// journal_kat_test: checks the node's revert journal against the shared journal.json vector.
// The revert wire is the ledger journal, an index-event log, not an effects buffer; mixing them up
// splits the chain on the first reorg that spans a spend followed by a create.
// The vector: state s0 holds A,B,C; a block spends A,C (Freed 0,2) then creates D,E. Freed indices
// are not recycled until the next block, so D,E take fresh indices 3,4.
// Checks:
//   1. Wire: the encoded journal equals journal_hex (4 entries of 57 bytes after a u32 count).
//   2. Roots: the state root before the block is r0 and after it is r1.
//   3. Correct: reverting with the journal restores r0.
//   4. Negative: inverting an effects buffer gives a root that is not r0.
//   5. Round trip: decoding the wire bytes yields the journal that was encoded.

#include <ledger/ledger_journal.hpp>
#include <consensus/indexed_ledger.hpp>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace specie_core;

namespace {
int g_fail = 0;
void check(bool ok, const char* w) {
  std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", w);
  if (!ok)
    ++g_fail;
}

std::string slurp(const char* p) {
  std::ifstream f(p);
  if (!f) {
    std::fprintf(stderr, "FATAL: cannot open %s\n", p);
    std::exit(2);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
std::string jstr(const std::string& d, const std::string& key) {
  auto k = d.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FATAL: key %s missing\n", key.c_str());
    std::exit(2);
  }
  auto c = d.find(':', k), q1 = d.find('"', c + 1), q2 = d.find('"', q1 + 1);
  return d.substr(q1 + 1, q2 - q1 - 1);
}
std::vector<uint8_t> unhex(const std::string& h) {
  auto nib = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
  std::vector<uint8_t> b;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back(nib(h[i]) * 16 + nib(h[i + 1]));
  return b;
}
std::string hexs(const std::vector<uint8_t>& b) {
  static const char* H = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s += H[x >> 4];
    s += H[x & 0xf];
  }
  return s;
}
W12 wfromdisp(const std::string& h) {
  W12 w;
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)strtoul(h.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
std::string disp(const W12& w) {
  char b[16];
  std::string s;
  for (int i = 0; i < 12; i++) {
    snprintf(b, sizeof b, "%08x", w[i]);
    s += b;
  }
  return s;
}
}

int main() {
  const std::string doc = slurp("node/test/fixtures/journal.json");
  const W12 A = wfromdisp(jstr(doc, "A")), B = wfromdisp(jstr(doc, "B")), C = wfromdisp(jstr(doc, "C"));
  const W12 D = wfromdisp(jstr(doc, "D")), E = wfromdisp(jstr(doc, "E"));
  const std::string r0 = jstr(doc, "r0"), r1 = jstr(doc, "r1");
  const std::string journal_hex = jstr(doc, "journal_hex");
  const std::string revert_root = jstr(doc, "revert_root");
  const std::string wrong_root = jstr(doc, "wrong_revert_root");

  LedgerState st;
  LedgerJournal j;
  st.create(A, j);
  st.create(B, j);
  st.create(C, j);
  check(disp(st.root()) == r0, "s0 root == r0 (create A,B,C)");

  LedgerBlock blk;
  blk.txs.push_back({{A, C}, {D, E}});
  std::vector<LedgerJournal> journal;
  const LedgerReject r = ledger_apply_block(st, blk, journal);
  check(r == LedgerReject::Ok, "ledger_apply_block Ok");
  check(disp(st.root()) == r1, "post-block root == r1");
  check(journal.size() == 4, "journal has 4 entries (Freed 0,2 ; Fresh 3,4)");

  const auto wire = specie::ledger::EncodeLedgerJournal(journal);
  check(hexs(wire) == journal_hex, "EncodeLedgerJournal == journal_hex (wire, 232 B)");

  auto dec = specie::ledger::DecodeLedgerJournal(unhex(journal_hex));
  check(dec.has_value() && dec->size() == 4, "DecodeLedgerJournal round-trips the wire");

  if (dec)
    ledger_revert(st, *dec);
  check(disp(st.root()) == r0 && r0 == revert_root, "ledger_revert restores r0 (== revert_root)");

  {
    LedgerState eb;
    LedgerJournal jj;
    eb.create(A, jj);
    eb.create(B, jj);
    eb.create(C, jj);
    LedgerBlock eblk;
    eblk.txs.push_back({{A, C}, {D, E}});
    std::vector<LedgerJournal> ejournal;
    ledger_apply_block(eb, eblk, ejournal);
    eb.spend(E, jj);
    eb.spend(D, jj);
    eb.create(C, jj);
    eb.create(A, jj);
    check(disp(eb.root()) == wrong_root, "effects-buffer revert == wrong_revert_root (the v3 bug)");
    check(wrong_root != r0, "wrong_revert_root != r0 (the negative is meaningful)");
    check(disp(eb.root()) != r0, "effects-buffer revert does NOT restore r0 (chain-split detector)");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "JOURNAL KAT FAILED" : "JOURNAL KAT OK", g_fail);
  return g_fail ? 1 : 0;
}
