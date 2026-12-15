// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Batch-reply validation for specie-cli.
// The compound commands (-getinfo, -netinfo) send a fixed set of JSON-RPC requests as one batch and
// read the reply slots by fixed id. JSONRPCProcessBatchReply sizes its result from the received array,
// not from the number of requests, so a bad server could return [], a short or long array,
// or duplicate ids and make those indexed reads go out of bounds.
// ProcessBatchReplyChecked validates the shape before any indexing.
#ifndef SPECIE_CLI_CLI_BATCH_REPLY_H
#define SPECIE_CLI_CLI_BATCH_REPLY_H

#include <rpc/request.h>
#include <univalue.h>

#include <cstddef>
#include <stdexcept>
#include <string>
#include <vector>

namespace specie::cli {

// Returns exactly `expected` well-formed reply slots by id, or throws std::runtime_error.
inline std::vector<UniValue> ProcessBatchReplyChecked(const UniValue& batch_in, size_t expected) {
  if (!batch_in.isArray()) {
    throw std::runtime_error("malformed batch reply: server did not return a JSON array");
  }
  if (batch_in.size() != expected) {
    throw std::runtime_error("malformed batch reply: expected " + std::to_string(expected) + " members, got " +
                             std::to_string(batch_in.size()));
  }
  std::vector<UniValue> batch{JSONRPCProcessBatchReply(batch_in)};
  if (batch.size() != expected) {
    throw std::runtime_error("malformed batch reply: member count changed after id mapping");
  }
  for (size_t i = 0; i < expected; ++i) {
    if (!batch[i].isObject()) {
      throw std::runtime_error("malformed batch reply: no member with id " + std::to_string(i) +
                               " (missing or duplicate id)");
    }
    if (!batch[i].exists("result") && !batch[i].exists("error")) {
      throw std::runtime_error("malformed batch reply: member id " + std::to_string(i) +
                               " has neither result nor error");
    }
  }
  return batch;
}

}

#endif
