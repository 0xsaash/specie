// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The single HTTP(S) GET transport for the Esplora BitcoinSource.
// It runs curl via fork and execvp with no shell and caps the response size, so every consumer
// gets the same guarantees from one implementation.
// It is deliberately not part of libspecie_anchor: the node links that library for the
// submitanchor RPC and should not carry code that spawns subprocesses. Only the sidecar tools
// link it.

#ifndef SPECIE_ANCHOR_CURL_FETCH_H
#define SPECIE_ANCHOR_CURL_FETCH_H

#include <string>

namespace specie::anchor {

// GETs url and returns the body; throws on failure, non-2xx status, or over 16 MiB or 30 s.
std::string CurlGet(const std::string& url);

}

#endif
