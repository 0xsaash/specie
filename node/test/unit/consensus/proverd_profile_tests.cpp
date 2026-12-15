// Copyright (c) 2026 The Specie developers
// Tests the choice of specie-proverd CPU profile. A profile whose instructions the CPU lacks is
// never chosen, an explicit request is refused rather than downgraded, AVX-512 is preferred only on
// AMD family 0x1A, and the choice falls back to the best profile that was built.

#include <consensus/fold/proverd_profile.hpp>

#include <boost/test/unit_test.hpp>

#include <string>
#include <utility>
#include <vector>

using namespace specie::consensus::fold;

namespace {
CpuInfo Cpu(bool avx2, bool avx512, bool amd, unsigned family) {
  CpuInfo c;
  c.x86_64 = true;
  c.avx2 = avx2;
  c.avx512 = avx512;
  c.amd = amd;
  c.family = family;
  return c;
}
const CpuInfo kZen5 = Cpu(true, true, true, 0x1A);
const CpuInfo kZen4 = Cpu(true, true, true, 0x19);
const CpuInfo kIntelAvx512 = Cpu(true, true, false, 6);
const CpuInfo kAvx2Only = Cpu(true, false, false, 6);
const CpuInfo kOldX86 = Cpu(false, false, false, 6);
const CpuInfo kArm{};

const std::vector<std::pair<std::string, std::string>> kAll = {{"baseline", "/b"}, {"avx2", "/a2"}, {"avx512", "/a5"}};
}  // namespace

BOOST_AUTO_TEST_SUITE(proverd_profile)

BOOST_AUTO_TEST_CASE(automatic_choice_follows_the_measured_table) {
  BOOST_CHECK_EQUAL(ChooseProfile(kZen5, kAll, "").profile, "avx512");
  BOOST_CHECK_EQUAL(ChooseProfile(kZen4, kAll, "").profile, "avx2");
  BOOST_CHECK_EQUAL(ChooseProfile(kIntelAvx512, kAll, "auto").profile, "avx2");
  BOOST_CHECK_EQUAL(ChooseProfile(kAvx2Only, kAll, "").profile, "avx2");
  BOOST_CHECK_EQUAL(ChooseProfile(kOldX86, kAll, "").profile, "baseline");
  BOOST_CHECK_EQUAL(ChooseProfile(kArm, kAll, "").profile, "baseline");
  BOOST_CHECK_EQUAL(ChooseProfile(kZen5, kAll, "").path, "/a5");
}

BOOST_AUTO_TEST_CASE(falls_back_to_the_best_built_profile) {
  const std::vector<std::pair<std::string, std::string>> no512 = {{"baseline", "/b"}, {"avx2", "/a2"}};
  BOOST_CHECK_EQUAL(ChooseProfile(kZen5, no512, "").profile, "avx2");
  const std::vector<std::pair<std::string, std::string>> base = {{"baseline", "/b"}};
  BOOST_CHECK_EQUAL(ChooseProfile(kZen5, base, "").profile, "baseline");
}

BOOST_AUTO_TEST_CASE(never_chooses_a_profile_the_cpu_cannot_run) {
  const std::vector<std::pair<std::string, std::string>> only512 = {{"avx512", "/a5"}};
  BOOST_CHECK(ChooseProfile(kAvx2Only, only512, "").profile.empty());
  const std::vector<std::pair<std::string, std::string>> only2 = {{"avx2", "/a2"}};
  BOOST_CHECK(ChooseProfile(kOldX86, only2, "").profile.empty());
  BOOST_CHECK(ChooseProfile(kArm, only2, "").profile.empty());
}

BOOST_AUTO_TEST_CASE(explicit_request_is_honoured_or_refused) {
  BOOST_CHECK_EQUAL(ChooseProfile(kIntelAvx512, kAll, "avx512").profile, "avx512");
  BOOST_CHECK_EQUAL(ChooseProfile(kZen5, kAll, "baseline").profile, "baseline");
  BOOST_CHECK(ChooseProfile(kAvx2Only, kAll, "avx512").profile.empty());
  const std::vector<std::pair<std::string, std::string>> no512 = {{"baseline", "/b"}, {"avx2", "/a2"}};
  BOOST_CHECK(ChooseProfile(kZen5, no512, "avx512").profile.empty());
  BOOST_CHECK(ChooseProfile(kZen5, kAll, "sse9").profile.empty());
}

BOOST_AUTO_TEST_CASE(parses_the_compiled_in_table) {
  const auto t =
      ParseProfileTable("baseline=/x/target/release/specie-proverd,avx2=/x/target/avx2/release/specie-proverd,");
  BOOST_REQUIRE_EQUAL(t.size(), 2u);
  BOOST_CHECK_EQUAL(t[0].first, "baseline");
  BOOST_CHECK_EQUAL(t[1].second, "/x/target/avx2/release/specie-proverd");
  BOOST_CHECK(ParseProfileTable("").empty());
  BOOST_CHECK(ParseProfileTable("=x,avx2=,junk").empty());
}

BOOST_AUTO_TEST_CASE(detection_is_consistent) {
  const CpuInfo c = DetectCpu();
  BOOST_CHECK(!c.avx512 || c.avx2);
  BOOST_CHECK(ProfileRuns(c, PreferredProfile(c)));
}

BOOST_AUTO_TEST_SUITE_END()
