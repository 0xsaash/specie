// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests batch reply validation in specie-cli.
// Compound commands such as -getinfo and -netinfo send a fixed batch of JSON-RPC requests and read
// fixed reply slots. A broken or hostile endpoint could return an empty, short, over-long, duplicated
// or misnumbered array, which would make those reads go out of bounds. These cases check that
// ProcessBatchReplyChecked rejects every such shape before any indexing.
#include <cli/cli_batch_reply.h>

#include <boost/test/unit_test.hpp>

#include <string>

using specie::cli::ProcessBatchReplyChecked;

namespace {
UniValue Member(int id, const UniValue& result = UniValue{UniValue::VOBJ}) {
  UniValue m{UniValue::VOBJ};
  m.pushKV("result", result);
  m.pushKV("id", id);
  return m;
}
UniValue Batch(std::initializer_list<UniValue> members) {
  UniValue a{UniValue::VARR};
  for (const auto& m : members)
    a.push_back(m);
  return a;
}
}

BOOST_AUTO_TEST_SUITE(cli_batch_reply)

BOOST_AUTO_TEST_CASE(well_formed_batch_maps_by_id) {
  const UniValue in{Batch({Member(1), Member(0)})};
  const std::vector<UniValue> batch{ProcessBatchReplyChecked(in, 2)};
  BOOST_REQUIRE_EQUAL(batch.size(), 2u);
  BOOST_CHECK_EQUAL(batch[0]["id"].getInt<int>(), 0);
  BOOST_CHECK_EQUAL(batch[1]["id"].getInt<int>(), 1);
}

BOOST_AUTO_TEST_CASE(empty_array_is_rejected_not_read_out_of_bounds) {
  const UniValue empty{UniValue::VARR};
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(empty, 4), std::runtime_error);
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(empty, 2), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(short_and_overlong_arrays_are_rejected) {
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(Batch({Member(0)}), 2), std::runtime_error);
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(Batch({Member(0), Member(1), Member(2)}), 2), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(duplicate_id_leaves_a_gap_and_is_rejected) {
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(Batch({Member(0), Member(0)}), 2), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(id_out_of_range_is_rejected) {
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(Batch({Member(0), Member(5)}), 2), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(member_without_result_or_error_is_rejected) {
  UniValue bogus{UniValue::VOBJ};
  bogus.pushKV("id", 1);
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(Batch({Member(0), bogus}), 2), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(error_members_are_accepted) {
  UniValue err_member{UniValue::VOBJ};
  UniValue err{UniValue::VOBJ};
  err.pushKV("code", -32601);
  err.pushKV("message", "method not found");
  err_member.pushKV("error", err);
  err_member.pushKV("id", 1);
  const std::vector<UniValue> batch{ProcessBatchReplyChecked(Batch({Member(0), err_member}), 2)};
  BOOST_REQUIRE_EQUAL(batch.size(), 2u);
  BOOST_CHECK(!batch[1]["error"].isNull());
}

BOOST_AUTO_TEST_CASE(non_array_reply_is_rejected) {
  UniValue obj{UniValue::VOBJ};
  obj.pushKV("unexpected", true);
  BOOST_CHECK_THROW(ProcessBatchReplyChecked(obj, 2), std::runtime_error);
}

BOOST_AUTO_TEST_SUITE_END()
