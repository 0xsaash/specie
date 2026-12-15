// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests terminal sanitising of untrusted text in specie-cli.
// Peer subversion strings, peer addresses and server warnings are removed of terminal-control bytes
// before printing. The cases cover OSC 52 clipboard writes and CSI sequences, C0, DEL and C1 controls,
// warning formatting and the multiline variant, while printable content is preserved.
#include <cli/cli_terminal_sanitize.h>

#include <boost/test/unit_test.hpp>

#include <string>

using specie::cli::SanitizeForTerminal;
using specie::cli::SanitizeForTerminalMultiline;
using specie::cli::FormatWarnings;

BOOST_AUTO_TEST_SUITE(cli_terminal_sanitize)

BOOST_AUTO_TEST_CASE(printable_ascii_is_untouched) {
  const std::string ua{"/Satoshi:27.0.0(specie)/"};
  BOOST_CHECK_EQUAL(SanitizeForTerminal(ua), ua);
  BOOST_CHECK_EQUAL(SanitizeForTerminal("192.168.1.10:8333"), "192.168.1.10:8333");
  BOOST_CHECK_EQUAL(SanitizeForTerminal(""), "");
}

BOOST_AUTO_TEST_CASE(esc_introducer_is_stripped_defeating_osc_and_csi) {
  const std::string osc52{"\x1b]52;c;ZXZpbA==\x07"};
  const std::string cleaned{SanitizeForTerminal(osc52)};
  BOOST_CHECK(cleaned.find('\x1b') == std::string::npos);
  BOOST_CHECK(cleaned.find('\x07') == std::string::npos);
  BOOST_CHECK_EQUAL(cleaned, "]52;c;ZXZpbA==");

  BOOST_CHECK_EQUAL(SanitizeForTerminal("\x1b[2J/UA/"), "[2J/UA/");
}

BOOST_AUTO_TEST_CASE(c0_del_and_c1_controls_all_removed) {
  std::string s;
  s += 'a';
  s += '\x00';
  s += '\t';
  s += '\n';
  s += '\r';
  s += 'b';
  s += '\x7f';
  s += '\x9b';
  s += 'c';
  BOOST_CHECK_EQUAL(SanitizeForTerminal(s), "abc");
  BOOST_CHECK(SanitizeForTerminal(std::string(1, '\x9b')).empty());
}

BOOST_AUTO_TEST_CASE(format_warnings_joins_the_array) {
  UniValue empty(UniValue::VARR);
  BOOST_CHECK_MESSAGE(FormatWarnings(empty).empty(), "no warnings -> empty (caller prints \"(none)\")");

  UniValue one(UniValue::VARR);
  one.push_back("chain is stalled");
  BOOST_CHECK_EQUAL(FormatWarnings(one), "chain is stalled");

  UniValue two(UniValue::VARR);
  two.push_back("warning A");
  two.push_back("warning B");
  BOOST_CHECK_MESSAGE(FormatWarnings(two) == "warning A; warning B",
                      "multiple array warnings are joined (the old getValStr() rendered NOTHING for a VARR)");

  UniValue esc(UniValue::VARR);
  esc.push_back(std::string("bad\x1b[2Jwarn"));
  BOOST_CHECK_EQUAL(FormatWarnings(esc), "bad[2Jwarn");

  BOOST_CHECK_EQUAL(FormatWarnings(UniValue("legacy warning")), "legacy warning");
}

BOOST_AUTO_TEST_CASE(multiline_preserves_tab_and_newline_but_strips_escapes) {
  BOOST_CHECK_EQUAL(SanitizeForTerminalMultiline("line1\nline2\n\tindented"), "line1\nline2\n\tindented");
  BOOST_CHECK_EQUAL(SanitizeForTerminalMultiline("a\n\x1b]52;c;ZXZpbA==\x07"
                                                 "b"),
                    "a\n]52;c;ZXZpbA==b");
  BOOST_CHECK_EQUAL(SanitizeForTerminalMultiline("x\x1b[2Jy"), "x[2Jy");
  {
    std::string s;
    s += 'a';
    s += '\r';
    s += 'b';
    s += '\x9b';
    s += 'c';
    s += '\x7f';
    s += 'd';
    BOOST_CHECK_EQUAL(SanitizeForTerminalMultiline(s), "abcd");
  }
  BOOST_CHECK_EQUAL(SanitizeForTerminalMultiline("usage:\n  foo <arg>\n"), "usage:\n  foo <arg>\n");
}

BOOST_AUTO_TEST_CASE(every_byte_value_is_classified_exactly) {
  // Kept: 0x20..0x7E and 0xA0..0xFF. Dropped: 0x00..0x1F, 0x7F and 0x80..0x9F. The multiline form
  // also keeps TAB and LF.
  for (int v = 0; v < 256; ++v) {
    const unsigned char c = static_cast<unsigned char>(v);
    const bool printable = (c >= 0x20 && c <= 0x7e) || c >= 0xa0;
    const std::string in(1, static_cast<char>(c));
    BOOST_CHECK_MESSAGE(SanitizeForTerminal(in) == (printable ? in : std::string()),
                        "single-line handling of byte " << v);
    const bool keep_multi = printable || c == '\t' || c == '\n';
    BOOST_CHECK_MESSAGE(SanitizeForTerminalMultiline(in) == (keep_multi ? in : std::string()),
                        "multiline handling of byte " << v);
  }
  BOOST_CHECK_EQUAL(SanitizeForTerminal("a b"), "a b");
}

BOOST_AUTO_TEST_CASE(format_warnings_skips_entries_that_sanitize_to_nothing) {
  UniValue w(UniValue::VARR);
  w.push_back("");
  w.push_back("first");
  w.push_back(std::string("\x1b\x07"));
  w.push_back("second");
  BOOST_CHECK_EQUAL(FormatWarnings(w), "first; second");
  BOOST_CHECK_EQUAL(FormatWarnings(UniValue(std::string("legacy\x1b[1m"))), "legacy[1m");
}

BOOST_AUTO_TEST_SUITE_END()
