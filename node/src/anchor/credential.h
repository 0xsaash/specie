// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Resolves an RPC credential given either literally or as a reference to a file.
// A bare 'user:pass' is used as-is; '@<path>' reads the credential from that file, which fits a
// node's cookie file (e.g. '@<datadir>/.cookie') so no secret appears on the command line.
// Command-line arguments are readable by other local users (ps, /proc/<pid>/cmdline) and leak
// into shell history and process monitoring.
// This matters most for the anchor publishing tools, whose Bitcoin wallet credential can spend.
// Only a leading '@' changes behaviour, so literal credentials keep working.

#ifndef SPECIE_ANCHOR_CREDENTIAL_H
#define SPECIE_ANCHOR_CREDENTIAL_H

#include <fstream>
#include <iterator>
#include <stdexcept>
#include <string>

namespace specie::anchor {

// Returns arg, or the trimmed file contents when arg starts with '@'; throws if unreadable or empty.
inline std::string ResolveCredential(const std::string& arg) {
  if (arg.empty() || arg[0] != '@')
    return arg;
  const std::string path = arg.substr(1);
  std::ifstream f(path, std::ios::binary);
  if (!f)
    throw std::runtime_error("cannot read credential file: " + path);
  std::string cred((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  while (!cred.empty() && (cred.back() == '\n' || cred.back() == '\r' || cred.back() == ' '))
    cred.pop_back();
  if (cred.empty())
    throw std::runtime_error("credential file is empty: " + path);
  return cred;
}

}

#endif
