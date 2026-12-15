// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reply-id validation for specie-cli.
// A JSON-RPC server echoes the request id in its reply; the CLI checks it to detect a reply that does
// not belong to the request it sent. A success reply must echo the id exactly.
// An error reply may carry
// a null or absent id: JSON-RPC 2.0 servers return id=null when they cannot parse the request.
// Accepting null for success replies would let {"result":42} pass for a request with a specific id.
#ifndef SPECIE_CLI_CLI_REPLY_VALIDATE_H
#define SPECIE_CLI_CLI_REPLY_VALIDATE_H

#include <univalue.h>

#include <stdexcept>
#include <string>

namespace specie::cli {

// Throws std::runtime_error unless the reply id matches request_id (null allowed on errors only).
inline void CheckReplyId(const UniValue& reply, const UniValue& request_id) {
  const UniValue& reply_id{reply.find_value("id")};
  const bool is_error{reply.isObject() && reply.exists("error") && !reply.find_value("error").isNull()};
  const bool id_present_and_matches{!reply_id.isNull() && reply_id.write() == request_id.write()};

  if (is_error) {
    if (!reply_id.isNull() && !id_present_and_matches) {
      throw std::runtime_error("reply id (" + reply_id.write() + ") does not match request id (" + request_id.write() +
                               ")");
    }
    return;
  }
  if (!id_present_and_matches) {
    throw std::runtime_error("successful reply id (" + reply_id.write() + ") does not match request id (" +
                             request_id.write() + ")");
  }
}

}

#endif
