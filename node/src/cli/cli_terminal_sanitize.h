// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Terminal-safety sanitizers for strings from outside the node that specie-cli prints.
// Peer subversions, addresses and server warnings reach the operator's terminal through -netinfo and
// -getinfo, and nothing constrains them to printable text. A hostile peer could embed ANSI/OSC escape
// sequences, up to an OSC 52 clipboard write. These helpers strip C0 controls (including ESC and BEL),
// DEL and raw C1 controls (0x80-0x9F). Dropping C1 also drops UTF-8 continuation bytes; the guarded
// fields are expected to be ASCII.
#ifndef SPECIE_CLI_TERMINAL_SANITIZE_H
#define SPECIE_CLI_TERMINAL_SANITIZE_H

#include <univalue.h>

#include <string>

namespace specie::cli {

// Strips all control bytes, including TAB and newline, for single-line table cells.
inline std::string SanitizeForTerminal(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (const unsigned char c : s) {
    const bool is_c0 = c < 0x20;
    const bool is_del = c == 0x7f;
    const bool is_c1 = c >= 0x80 && c <= 0x9f;
    if (!is_c0 && !is_del && !is_c1)
      out.push_back(static_cast<char>(c));
  }
  return out;
}

// Strips control bytes but keeps TAB and newline; CR is dropped so lines cannot be overwritten.
inline std::string SanitizeForTerminalMultiline(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (const unsigned char c : s) {
    const bool keep_ws = (c == '\t' || c == '\n');
    const bool is_c0 = c < 0x20;
    const bool is_del = c == 0x7f;
    const bool is_c1 = c >= 0x80 && c <= 0x9f;
    if (keep_ws || (!is_c0 && !is_del && !is_c1))
      out.push_back(static_cast<char>(c));
  }
  return out;
}

// Joins the warnings array (or legacy string) sanitized with "; "; empty if there are none.
inline std::string FormatWarnings(const UniValue& warnings) {
  if (!warnings.isArray())
    return SanitizeForTerminal(warnings.getValStr());
  std::string out;
  for (size_t i = 0; i < warnings.size(); ++i) {
    const std::string w{SanitizeForTerminal(warnings[i].getValStr())};
    if (w.empty())
      continue;
    if (!out.empty())
      out += "; ";
    out += w;
  }
  return out;
}

}

#endif
