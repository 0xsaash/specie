// Reproduces conformance/history_accumulator_kats.json with history_w24.hpp.
// Checks leaf hashing over block ids, the frontier and root after each of the 40 appends (all 24
// peak slots), receipts with derived positions and older-height forgery rejection, and the
// capacity boundary at 2^24-2 appends.
// Usage: check_history_kats [path/to/history_accumulator_kats.json]
#include "history_w24.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using specie_core::W12;

static std::string slurp(const char* p) {
  std::ifstream f(p);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", p);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static W12 word_from_hex(const std::string& s) {
  W12 w;
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(8 * i, 8).c_str(), nullptr, 16);
  return w;
}
static void id_from_hex(const std::string& s, uint8_t* out32) {
  for (int i = 0; i < 32; i++)
    out32[i] = (uint8_t)std::strtoul(s.substr(2 * i, 2).c_str(), nullptr, 16);
}
static std::vector<std::string> str_list(const std::string& js,
                                         const std::string& key,
                                         size_t from,
                                         size_t* end = nullptr) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: key %s\n", key.c_str());
    std::exit(1);
  }
  size_t a = js.find('[', k), b = js.find(']', a);
  std::vector<std::string> out;
  size_t p = a;
  while (true) {
    size_t q1 = js.find('"', p);
    if (q1 == std::string::npos || q1 > b)
      break;
    size_t q2 = js.find('"', q1 + 1);
    out.push_back(js.substr(q1 + 1, q2 - q1 - 1));
    p = q2 + 1;
  }
  if (end) {
    *end = b;
  }
  return out;
}
static std::string sfield(const std::string& js, const std::string& key, size_t from) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key, size_t from) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  return std::strtoull(js.c_str() + js.find(':', k) + 1, nullptr, 10);
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/history_accumulator_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;
  auto chk = [&](const std::string& n, bool ok) {
    if (ok) {
      pass++;
      std::printf("  OK   %s\n", n.c_str());
    } else {
      fail++;
      std::printf("  FAIL %s\n", n.c_str());
    }
  };
  chk("hist_peaks == 24", nfield(js, "hist_peaks", 0) == 24);
  chk("hist_max_height == 2^24-2", nfield(js, "hist_max_height", 0) == specie_core::HIST_MAX_HEIGHT);
  chk("dom_hist_leaf", sfield(js, "dom_hist_leaf", 0) == "0x484c4546");
  std::vector<std::string> ids = str_list(js, "leaf_ids", 0);
  chk("40 leaf ids", ids.size() == 40);
  std::vector<W12> leaves(ids.size());
  for (size_t i = 0; i < ids.size(); i++) {
    uint8_t id[32];
    id_from_hex(ids[i], id);
    specie_core::hist_leaf(id, leaves[i].data());
  }
  std::vector<specie_core::HistFrontier> at(41);
  std::vector<std::vector<W12>> levels(25);
  specie_core::HistFrontier f;
  size_t pos = js.find("\"steps\"");
  bool all_steps = true;
  for (size_t k = 0; k < ids.size(); k++) {
    chk("append " + std::to_string(k) + " in range", f.append(leaves[k].data()));
    levels[0].push_back(leaves[k]);
    for (int lv = 0; lv < 24; lv++) {
      size_t len = levels[lv].size();
      if (len % 2)
        break;
      W12 pnode;
      specie_core::hist_node(levels[lv][len - 2].data(), levels[lv][len - 1].data(), pnode.data());
      levels[lv + 1].push_back(pnode);
    }
    at[f.count] = f;
    pos = js.find("\"count\"", pos + 1);
    uint64_t cnt = nfield(js, "count", pos);
    size_t endp;
    std::vector<std::string> peaks = str_list(js, "peaks", pos, &endp);
    std::string root = sfield(js, "root", endp);
    bool ok = cnt == f.count && peaks.size() == 24;
    for (int i = 0; i < 24 && ok; i++)
      ok = word_from_hex(peaks[i]) == f.peaks[i];
    ok = ok && word_from_hex(root) == f.root();
    if (!ok) {
      chk("step " + std::to_string(k) + " frontier (all slots) + root", false);
      all_steps = false;
    }
    pos = endp;
  }
  chk("all 40 steps: every slot + root reproduced", all_steps);
  size_t rp = js.find("\"receipts\"");
  size_t rend = js.find("\"capacity\"");
  size_t rpos = rp;
  int nrec = 0;
  while (true) {
    rpos = js.find("\"against_count\"", rpos + 1);
    if (rpos == std::string::npos || rpos > rend)
      break;
    uint64_t n = nfield(js, "against_count", rpos), h = nfield(js, "height", rpos),
             slot = nfield(js, "peak_slot", rpos), start = nfield(js, "interval_start", rpos);
    size_t pend;
    std::vector<std::string> ps = str_list(js, "path", rpos, &pend);
    const specie_core::HistFrontier& fr = at[n];
    int dslot;
    uint64_t dstart;
    bool okp = fr.covering_peak(h, dslot, dstart) && (uint64_t)dslot == slot && dstart == start;
    std::vector<W12> path;
    for (auto& s : ps)
      path.push_back(word_from_hex(s));
    bool okv = fr.verify_leaf_at(h, leaves[h].data(), path);
    bool okneg = (h + 1 < n) ? !fr.verify_leaf_at(h, leaves[n - 1].data(), path) : true;
    chk("receipt n=" + std::to_string(n) + " h=" + std::to_string(h) +
            " (derived position, path verifies, older-height forgery rejected)",
        okp && okv && okneg);
    nrec++;
    rpos = pend;
  }
  chk("14 receipts", nrec == 14);
  size_t cp = js.find("\"capacity\"");
  uint64_t ec = nfield(js, "entering_count", cp);
  specie_core::HistFrontier cf;
  cf.count = ec;
  for (int i = 0; i < 24; i++)
    if ((ec >> i) & 1) {
      uint8_t id[32];
      for (int b = 0; b < 32; b++)
        id[b] = 0;
      uint64_t v = (uint64_t)i;
      for (int b = 0; b < 8; b++)
        id[b] = (uint8_t)(v >> (8 * b));
      id[31] = 0xA5;
      specie_core::hist_leaf(id, cf.peaks[i].data());
    }
  chk("capacity: entering root", cf.root() == word_from_hex(sfield(js, "entering_root", cp)));
  uint8_t aid[32];
  id_from_hex(sfield(js, "appended_leaf_id", cp), aid);
  W12 al;
  specie_core::hist_leaf(aid, al.data());
  chk("capacity: 2^24-2 appends", cf.append(al.data()) && cf.count == nfield(js, "exit_count", cp));
  chk("capacity: exit root (all slots occupied)", cf.root() == word_from_hex(sfield(js, "exit_root", cp)));
  chk("capacity: 2^24-1 REJECTED", !cf.append(al.data()));
  specie_core::HistFrontier big;
  big.count = 1ull << 24;
  chk("capacity: 2^24 REJECTED (not only the carry case)", !big.append(al.data()));
  std::printf("==== C++ history-accumulator KATs: %d passed, %d failed ====\n", pass, fail);
  return fail ? 1 : 0;
}
