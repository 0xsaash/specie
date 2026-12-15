// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests how specie-cli handles upstream flags it keeps on its command-line surface.
// A flag that is kept must have help and behaviour aligned: -generate is refused with guidance naming
// the RPC that replaces it, and -ipcconnect is a documented no-op that must not be refused. Ordinary
// and negated forms must pass untouched. -rpcwallet is not covered here because it is rejected early
// in startup, before any command is dispatched.
#include <cli/cli_unsupported_flags.h>

#include <common/args.h>
#include <vector>

#include <boost/test/unit_test.hpp>
#include <string>

using specie::cli::UnsupportedFlagGuidance;

namespace {
void ArgsFor(ArgsManager& args, const std::vector<std::string>& argv_in) {
  args.AddArg("-generate", "", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
  args.AddArg("-rpcwallet=<walletname>", "", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
  args.AddArg("-ipcconnect=<address>", "", ArgsManager::ALLOW_ANY, OptionsCategory::OPTIONS);
  std::vector<const char*> argv{"specie-cli"};
  for (const auto& a : argv_in)
    argv.push_back(a.c_str());
  std::string err;
  BOOST_REQUIRE_MESSAGE(args.ParseParameters(static_cast<int>(argv.size()), argv.data(), err),
                        "the command line must parse: " << err);
}
std::optional<std::string> GuidanceFor(const std::vector<std::string>& argv_in) {
  ArgsManager args;
  ArgsFor(args, argv_in);
  return UnsupportedFlagGuidance(args);
}
}

BOOST_AUTO_TEST_SUITE(cli_unsupported_flags)

BOOST_AUTO_TEST_CASE(the_generate_flag_names_its_specie_replacement) {
  const auto gen = GuidanceFor({"-generate"});
  BOOST_REQUIRE_MESSAGE(gen.has_value(), "-generate must be refused, not attempted");
  BOOST_CHECK_MESSAGE(
      gen->find("generatetoowner") != std::string::npos,
      "the -generate guidance must name the RPC that DOES work, or the flag is worse than removed: " << *gen);
}

BOOST_AUTO_TEST_CASE(ipcconnect_is_a_documented_no_op_and_must_not_be_refused) {
  BOOST_CHECK_MESSAGE(!GuidanceFor({"-ipcconnect=/tmp/sock"}).has_value(),
                      "-ipcconnect is documented as a no-op that falls back to HTTP, so it must be allowed to proceed");
}

BOOST_AUTO_TEST_CASE(supported_and_negated_forms_are_not_refused) {
  BOOST_CHECK_MESSAGE(!GuidanceFor({}).has_value(), "a plain command line must not be refused");
  BOOST_CHECK_MESSAGE(!GuidanceFor({"-nogenerate"}).has_value(),
                      "-nogenerate is not a request to generate, so it is not an error either");
  BOOST_CHECK_MESSAGE(!GuidanceFor({"-generate=0"}).has_value(), "-generate=0 is not a request to generate");
  BOOST_CHECK_MESSAGE(GuidanceFor({"-generate=1"}).has_value(), "-generate=1 is refused like -generate");
}

BOOST_AUTO_TEST_SUITE_END()
