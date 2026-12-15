// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for HTTPClient, the minimal client the Bitcoin RPC sidecar uses to reach a
// Bitcoin node (the anchor daemons).
// Checks that the response body, header block, chunk header lines and trailers are capped, so a
// hostile or mis-pointed host cannot force unbounded buffering; and that CR/LF in the endpoint, host
// or header values is rejected, so a credential cannot splice extra request lines onto the wire.
// Tests run over a StaticContentsSock, which serves a fixed response and ignores writes.
#include <util/http_client.h>

#include <consensus/consensus_constants.h>
#include <test/util/net.h>

#include <boost/test/unit_test.hpp>

#include <cerrno>
#include <chrono>
#include <memory>
#include <string>
#include <utility>
#include <vector>

using namespace specie::http;

BOOST_AUTO_TEST_SUITE(http_client)

static HTTPClient ClientOver(const std::string& served) {
  return HTTPClient::FromSocket(std::make_unique<StaticContentsSock>(served), "btc-host", std::chrono::seconds{5});
}

static HTTPClient ClientOverWithCap(const std::string& served, size_t cap) {
  return HTTPClient::FromSocket(std::make_unique<StaticContentsSock>(served), "btc-host", std::chrono::seconds{5}, cap);
}

class KeepAliveSock : public StaticContentsSock {
public:
  using StaticContentsSock::StaticContentsSock;
  ssize_t Recv(void* buf, size_t len, int flags) const override {
    const ssize_t n = StaticContentsSock::Recv(buf, len, flags);
    if (n == 0) {
      errno = EWOULDBLOCK;
      return -1;
    }
    return n;
  }
};

BOOST_AUTO_TEST_CASE(oversized_content_length_is_rejected_before_allocation) {
  const std::string huge = std::to_string(static_cast<uint64_t>(HTTPClient::MAX_RESPONSE_BODY) + 1);
  auto client = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: " + huge + "\r\n\r\n");
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_BODY") != std::string::npos;
  };
  BOOST_CHECK_EXCEPTION(client.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto ok = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello");
  const auto res = ok.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_EQUAL(res.body, "hello");
}

static bool IsCrlfReject(const CConnectionFailed& e) {
  return std::string(e.what()).find("CR/LF") != std::string::npos;
}

BOOST_AUTO_TEST_CASE(crlf_in_a_header_value_is_rejected) {
  auto client = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
  const std::vector<std::pair<std::string, std::string>> bad_hdr = {{"Authorization", "user\r\nX-Evil: 1"}};
  BOOST_CHECK_EXCEPTION(client.Post("/", bad_hdr, ""), CConnectionFailed, IsCrlfReject);
  const std::vector<std::pair<std::string, std::string>> lf_only = {{"Authorization", "user\nX-Evil: 1"}};
  BOOST_CHECK_EXCEPTION(client.Post("/", lf_only, ""), CConnectionFailed, IsCrlfReject);
}

BOOST_AUTO_TEST_CASE(crlf_in_a_header_name_or_host_is_rejected) {
  auto client = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
  const std::vector<std::pair<std::string, std::string>> bad_name = {{"X-A\r\nX-Evil", "1"}};
  BOOST_CHECK_EXCEPTION(client.Post("/", bad_name, ""), CConnectionFailed, IsCrlfReject);

  auto bad_host =
      HTTPClient::FromSocket(std::make_unique<StaticContentsSock>("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"),
                             "btc-host\r\nX-Evil: 1",
                             std::chrono::seconds{5});
  BOOST_CHECK_EXCEPTION(bad_host.Post("/", {}, ""), CConnectionFailed, IsCrlfReject);

  auto ok = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
  const std::vector<std::pair<std::string, std::string>> good = {{"Authorization", "Basic dXNlcjpwYXNz"}};
  BOOST_CHECK_EQUAL(ok.Post("/", good, "{}").body, "ok");
}

BOOST_AUTO_TEST_CASE(crlf_in_the_endpoint_is_rejected) {
  auto client = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
  BOOST_CHECK_EXCEPTION(client.Post("/x HTTP/1.1\r\nX-Evil: 1", {}, ""), CConnectionFailed, IsCrlfReject);
}

BOOST_AUTO_TEST_CASE(response_headers_over_the_cap_are_rejected) {
  const std::string flood = "HTTP/1.1 200 OK\r\nX-Pad: " + std::string(HTTPClient::MAX_RESPONSE_HEADERS + 4096, 'A');
  auto client = ClientOver(flood);
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_HEADERS") != std::string::npos;
  };
  BOOST_CHECK_EXCEPTION(client.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto ok = ClientOver("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi");
  const auto res = ok.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_EQUAL(res.body, "hi");
}

BOOST_AUTO_TEST_CASE(content_length_zero_returns_empty_body_not_an_eof_wait) {
  HTTPClient client =
      HTTPClient::FromSocket(std::make_unique<KeepAliveSock>("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"),
                             "btc-host",
                             std::chrono::seconds{2});
  const auto res = client.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_MESSAGE(res.body.empty(), "Content-Length: 0 -> empty body, not a close-delimited EOF read");
}

BOOST_AUTO_TEST_CASE(chunk_header_line_over_the_cap_is_rejected) {
  const std::string flood =
      "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" + std::string(HTTPClient::MAX_CHUNK_METADATA + 4096, 'f');
  HTTPClient client =
      HTTPClient::FromSocket(std::make_unique<KeepAliveSock>(flood), "btc-host", std::chrono::seconds{2});
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_CHUNK_METADATA") != std::string::npos;
  };
  BOOST_CHECK_EXCEPTION(client.Post("/", {}, ""), CConnectionFailed, is_cap);
}

BOOST_AUTO_TEST_CASE(chunk_trailer_over_the_cap_is_rejected) {
  const std::string flood = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n" +
                            std::string(HTTPClient::MAX_CHUNK_METADATA + 4096, 'X');
  HTTPClient client =
      HTTPClient::FromSocket(std::make_unique<KeepAliveSock>(flood), "btc-host", std::chrono::seconds{2});
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_CHUNK_METADATA") != std::string::npos;
  };
  BOOST_CHECK_EXCEPTION(client.Post("/", {}, ""), CConnectionFailed, is_cap);
}

BOOST_AUTO_TEST_CASE(well_formed_chunked_with_extension_and_trailer_decodes) {
  const std::string served = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
                             "5;name=value\r\nhello\r\n"
                             "0\r\n"
                             "X-Trailer: 1\r\n"
                             "\r\n";
  auto client = ClientOver(served);
  const auto res = client.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_EQUAL(res.body, "hello");
}

BOOST_AUTO_TEST_CASE(response_body_cap_is_per_client_configurable) {
  const size_t cli_cap = static_cast<size_t>(specie::consensus::MAX_PAYLOAD_BYTES) * 4;
  BOOST_REQUIRE(cli_cap > HTTPClient::MAX_RESPONSE_BODY);

  const std::string big_body(HTTPClient::MAX_RESPONSE_BODY + 100, 'x');
  const std::string served =
      "HTTP/1.1 200 OK\r\nContent-Length: " + std::to_string(big_body.size()) + "\r\n\r\n" + big_body;

  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_BODY") != std::string::npos;
  };

  auto def_client = ClientOver(served);
  BOOST_CHECK_EXCEPTION(def_client.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto cli_client = ClientOverWithCap(served, cli_cap);
  const auto res = cli_client.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_EQUAL(res.body.size(), big_body.size());
  BOOST_CHECK(res.body == big_body);

  const std::string over = std::to_string(static_cast<uint64_t>(cli_cap) + 1);
  auto over_client = ClientOverWithCap("HTTP/1.1 200 OK\r\nContent-Length: " + over + "\r\n\r\n", cli_cap);
  BOOST_CHECK_EXCEPTION(over_client.Post("/", {}, ""), CConnectionFailed, is_cap);
}

BOOST_AUTO_TEST_CASE(eof_delimited_initial_buffer_over_the_cap_is_rejected) {
  const std::string body(128, 'y');
  const std::string served = "HTTP/1.1 200 OK\r\n\r\n" + body;

  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_BODY") != std::string::npos;
  };

  auto small = ClientOverWithCap(served, 64);
  BOOST_CHECK_EXCEPTION(small.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto ok = ClientOverWithCap(served, 4096);
  const auto res = ok.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.status, 200);
  BOOST_CHECK_EQUAL(res.body, body);
}

BOOST_AUTO_TEST_CASE(content_length_cap_is_inclusive) {
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_BODY") != std::string::npos;
  };
  auto at_cap = ClientOverWithCap("HTTP/1.1 200 OK\r\nContent-Length: 8\r\n\r\nabcdefgh", 8);
  BOOST_CHECK_EQUAL(at_cap.Post("/", {}, "").body, "abcdefgh");

  auto over = ClientOverWithCap("HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nabcdefghi", 8);
  BOOST_CHECK_EXCEPTION(over.Post("/", {}, ""), CConnectionFailed, is_cap);
}

BOOST_AUTO_TEST_CASE(chunked_body_over_the_cap_is_rejected) {
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("chunked body exceeds MAX_RESPONSE_BODY") != std::string::npos;
  };
  const std::string head = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n";

  auto at_cap = ClientOverWithCap(head + "5\r\nhello\r\n3\r\nabc\r\n0\r\n\r\n", 8);
  BOOST_CHECK_EQUAL(at_cap.Post("/", {}, "").body, "helloabc");

  auto over = ClientOverWithCap(head + "5\r\nhello\r\n4\r\nabcd\r\n0\r\n\r\n", 8);
  BOOST_CHECK_EXCEPTION(over.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto one_chunk_over = ClientOverWithCap(head + "9\r\nabcdefghi\r\n0\r\n\r\n", 8);
  BOOST_CHECK_EXCEPTION(one_chunk_over.Post("/", {}, ""), CConnectionFailed, is_cap);
}

BOOST_AUTO_TEST_CASE(eof_delimited_body_growing_past_the_cap_is_rejected) {
  // The first read takes 4096 bytes, so a 10000-byte body crosses the 6000-byte cap only while streaming.
  auto is_cap = [](const CConnectionFailed& e) {
    return std::string(e.what()).find("MAX_RESPONSE_BODY") != std::string::npos;
  };
  const std::string head = "HTTP/1.1 200 OK\r\n\r\n";
  BOOST_REQUIRE(head.size() + 6000 > 4096);

  auto over = ClientOverWithCap(head + std::string(10000, 'z'), 6000);
  BOOST_CHECK_EXCEPTION(over.Post("/", {}, ""), CConnectionFailed, is_cap);

  auto at_cap = ClientOverWithCap(head + std::string(6000, 'z'), 6000);
  const auto res = at_cap.Post("/", {}, "");
  BOOST_CHECK_EQUAL(res.body.size(), 6000u);
  BOOST_CHECK(res.body == std::string(6000, 'z'));
}

BOOST_AUTO_TEST_SUITE_END()
