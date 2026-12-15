// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests JSON-RPC reply id validation in specie-cli.
// A success reply must echo the request id exactly. Only an error reply may carry a null or absent id,
// as JSON-RPC allows when the server could not determine the request id. These cases check that a
// success reply with a missing, null or mismatched id is rejected, and that error replies tolerate a
// null id but still reject a present, mismatched one.
#include <cli/cli_reply_validate.h>

#include <boost/test/unit_test.hpp>

using specie::cli::CheckReplyId;

namespace {
const UniValue REQ_ID{UniValue::VSTR, "1"};

UniValue Success(const UniValue& id, bool with_id = true) {
  UniValue o{UniValue::VOBJ};
  o.pushKV("result", 42);
  if (with_id)
    o.pushKV("id", id);
  return o;
}
UniValue Error(const UniValue& id, bool with_id = true) {
  UniValue o{UniValue::VOBJ};
  UniValue e{UniValue::VOBJ};
  e.pushKV("code", -32601);
  e.pushKV("message", "boom");
  o.pushKV("error", e);
  if (with_id)
    o.pushKV("id", id);
  return o;
}
}

BOOST_AUTO_TEST_SUITE(cli_reply_validate)

BOOST_AUTO_TEST_CASE(success_with_matching_id_passes) {
  BOOST_CHECK_NO_THROW(CheckReplyId(Success(UniValue{UniValue::VSTR, "1"}), REQ_ID));
}

BOOST_AUTO_TEST_CASE(success_with_missing_id_is_rejected) {
  BOOST_CHECK_THROW(CheckReplyId(Success(NullUniValue, false), REQ_ID), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(success_with_null_id_is_rejected) {
  BOOST_CHECK_THROW(CheckReplyId(Success(NullUniValue, true), REQ_ID), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(success_with_mismatched_id_is_rejected) {
  BOOST_CHECK_THROW(CheckReplyId(Success(UniValue{UniValue::VSTR, "999"}), REQ_ID), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(error_with_null_or_missing_id_is_tolerated) {
  BOOST_CHECK_NO_THROW(CheckReplyId(Error(NullUniValue, true), REQ_ID));
  BOOST_CHECK_NO_THROW(CheckReplyId(Error(NullUniValue, false), REQ_ID));
  BOOST_CHECK_NO_THROW(CheckReplyId(Error(UniValue{UniValue::VSTR, "1"}), REQ_ID));
}

BOOST_AUTO_TEST_CASE(error_with_present_mismatched_id_is_still_rejected) {
  BOOST_CHECK_THROW(CheckReplyId(Error(UniValue{UniValue::VSTR, "999"}), REQ_ID), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(id_type_must_match_not_just_its_text) {
  BOOST_CHECK_THROW(CheckReplyId(Success(UniValue{1}), REQ_ID), std::runtime_error);
  BOOST_CHECK_NO_THROW(CheckReplyId(Success(UniValue{1}), UniValue{1}));
  BOOST_CHECK_THROW(CheckReplyId(Error(UniValue{1}), REQ_ID), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(a_null_error_field_is_treated_as_a_success_reply) {
  UniValue o{UniValue::VOBJ};
  o.pushKV("result", 42);
  o.pushKV("error", NullUniValue);
  // error:null with no id is a success reply, so the missing id is rejected.
  BOOST_CHECK_THROW(CheckReplyId(o, REQ_ID), std::runtime_error);
  o.pushKV("id", REQ_ID);
  BOOST_CHECK_NO_THROW(CheckReplyId(o, REQ_ID));
}

BOOST_AUTO_TEST_SUITE_END()
