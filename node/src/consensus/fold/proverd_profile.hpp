// Copyright (c) 2026 The Specie developers
// Chooses which specie-proverd build to run on this machine.
//
// The fold prover can be built for several CPU profiles (cmake SPECIE_PROVERD_PROFILES). Every
// profile computes identical proofs; they differ only in speed, and a build that uses instructions
// the CPU lacks dies with SIGILL. The choice is therefore: never a profile the CPU cannot run, then
// the profile measured fastest for this CPU, then the best one that was built.
//
//   SPECIE_PROVERD=<path>           run this binary, no selection
//   SPECIE_PROVERD_PROFILE=<name>   run that profile's build; refused if unbuilt or unsupported
//   (neither)                       automatic choice from the table in PreferredProfile
#pragma once

#include <string>
#include <utility>
#include <vector>

#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#include <cstring>
#endif

namespace specie::consensus::fold {

struct CpuInfo {
  bool x86_64 = false;
  bool avx2 = false;
  bool avx512 = false;  // the x86-64-v4 AVX-512 set: F, BW, CD, DQ, VL
  bool amd = false;
  unsigned family = 0;  // display family (base + extended)
};

inline CpuInfo DetectCpu() {
  CpuInfo c;
#if defined(__x86_64__) || defined(_M_X64)
  c.x86_64 = true;
  __builtin_cpu_init();
  c.avx2 = __builtin_cpu_supports("avx2");
  c.avx512 = __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
             __builtin_cpu_supports("avx512cd") && __builtin_cpu_supports("avx512dq") &&
             __builtin_cpu_supports("avx512vl");
  unsigned a = 0, b = 0, cx = 0, d = 0;
  if (__get_cpuid(0, &a, &b, &cx, &d)) {
    char vendor[13] = {};
    std::memcpy(vendor, &b, 4);
    std::memcpy(vendor + 4, &d, 4);
    std::memcpy(vendor + 8, &cx, 4);
    c.amd = std::strcmp(vendor, "AuthenticAMD") == 0;
  }
  if (__get_cpuid(1, &a, &b, &cx, &d)) {
    const unsigned base = (a >> 8) & 0xF;
    c.family = base == 0xF ? base + ((a >> 20) & 0xFF) : base;
  }
#endif
  return c;
}

inline bool ProfileRuns(const CpuInfo& c, const std::string& p) {
  if (p == "baseline")
    return true;
  if (p == "avx2")
    return c.x86_64 && c.avx2;
  if (p == "avx512")
    return c.x86_64 && c.avx512;
  return false;
}

// The profile measured fastest for this CPU. AVX-512 proved faster only on AMD Zen 5 (family
// 0x1A); on the Intel parts measured it was slower than AVX2, so other AVX-512 CPUs get avx2.
// Add a row here when a measurement shows another family is faster under a different profile.
inline std::string PreferredProfile(const CpuInfo& c) {
  if (c.x86_64 && c.amd && c.family == 0x1A && c.avx512)
    return "avx512";
  if (c.x86_64 && c.avx2)
    return "avx2";
  return "baseline";
}

// Parses "name=path,name=path" (the compiled-in SPECIE_PROVERD_PROFILES table).
inline std::vector<std::pair<std::string, std::string>> ParseProfileTable(const std::string& s) {
  std::vector<std::pair<std::string, std::string>> out;
  size_t i = 0;
  while (i < s.size()) {
    size_t end = s.find(',', i);
    if (end == std::string::npos)
      end = s.size();
    const std::string item = s.substr(i, end - i);
    const size_t eq = item.find('=');
    if (eq != std::string::npos && eq > 0 && eq + 1 < item.size())
      out.emplace_back(item.substr(0, eq), item.substr(eq + 1));
    i = end + 1;
  }
  return out;
}

struct ProfileChoice {
  std::string profile;  // empty when nothing can run
  std::string path;
  std::string why;
};

// `requested` is SPECIE_PROVERD_PROFILE (empty or "auto" for the automatic choice).
inline ProfileChoice ChooseProfile(const CpuInfo& c,
                                   const std::vector<std::pair<std::string, std::string>>& built,
                                   const std::string& requested) {
  auto find = [&](const std::string& p) -> const std::string* {
    for (const auto& [name, path] : built)
      if (name == p)
        return &path;
    return nullptr;
  };
  if (!requested.empty() && requested != "auto") {
    const std::string* path = find(requested);
    if (!path)
      return {"", "", "profile " + requested + " was not built (SPECIE_PROVERD_PROFILES)"};
    if (!ProfileRuns(c, requested))
      return {"", "", "this CPU cannot run the " + requested + " profile"};
    return {requested, *path, "requested by SPECIE_PROVERD_PROFILE"};
  }
  const std::string preferred = PreferredProfile(c);
  for (const std::string& p : {preferred, std::string("avx2"), std::string("baseline")}) {
    const std::string* path = find(p);
    if (path && ProfileRuns(c, p))
      return {p, *path, p == preferred ? "preferred for this CPU" : "best built profile this CPU runs"};
  }
  return {"", "", "no built profile runs on this CPU"};
}

}  // namespace specie::consensus::fold
