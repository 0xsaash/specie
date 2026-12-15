// Copyright (c) 2011-2022 The Bitcoin Core developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A small synchronous HTTP/1.1 client over the vendored Sock, in namespace specie::http.
// It is the same client Bitcoin Core added to bitcoin-cli; this shared header is the single copy
// for node-side outbound HTTP, such as the Bitcoin-anchor RPC watcher.
// Responses are bounded: body size, header block size and chunked-transfer framing are all capped.

#ifndef SPECIE_UTIL_HTTP_CLIENT_H
#define SPECIE_UTIL_HTTP_CLIENT_H

#include <netbase.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/string.h>
#include <util/time.h>

#include <chrono>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace specie::http {

struct HTTPError : std::runtime_error {
    explicit inline HTTPError(const std::string& msg) : std::runtime_error(msg) {}
};

class HTTPResponseHeaders
{
    std::vector<std::pair<std::string, std::string>> m_headers;

public:
    void Read(util::LineReader& reader);
    std::optional<std::string> FindFirst(std::string_view key) const;
};

inline void HTTPResponseHeaders::Read(util::LineReader& reader)
{
    while (auto maybe_line = reader.ReadLine()) {
        const std::string_view line = *maybe_line;

        if (line.empty()) return;

        const size_t pos{line.find(':')};
        if (pos == std::string::npos) throw HTTPError{"Header missing colon (:)"};

        std::string key = util::TrimString(std::string_view(line).substr(0, pos));
        std::string value = util::TrimString(std::string_view(line).substr(pos + 1));

        if (key.empty()) throw HTTPError{"Empty header name"};

        m_headers.emplace_back(std::move(key), std::move(value));
    }
}

inline std::optional<std::string> HTTPResponseHeaders::FindFirst(std::string_view key) const
{
    for (const auto& item : m_headers) {
        if (CaseInsensitiveEqual(key, item.first)) {
            return item.second;
        }
    }
    return std::nullopt;
}

// Thrown on connection error; callers use it to decide when to wait under -rpcwait.
struct CConnectionFailed : std::runtime_error {
    explicit inline CConnectionFailed(const std::string& msg) :
        std::runtime_error(msg)
    {}
};

struct HTTPResponse
{
    int status{0};
    std::string body;
};

// Simple synchronous HTTP client over a Sock.
class HTTPClient
{
public:
    // Default cap on the response body, so a hostile server cannot force unbounded buffering.
    static constexpr size_t MAX_RESPONSE_BODY = 16 * 1024 * 1024;

    // Cap on the response header block, so a missing blank line cannot grow the buffer forever.
    static constexpr size_t MAX_RESPONSE_HEADERS = 64 * 1024;

    // Cap on chunked-transfer framing bytes (size lines and trailers) that are not decoded body.
    static constexpr size_t MAX_CHUNK_METADATA = 64 * 1024;

    static HTTPClient Connect(const std::string& host, uint16_t port, std::chrono::seconds timeout,
                              size_t max_response_body = MAX_RESPONSE_BODY);

    // Test seam: builds a client over a caller-supplied socket instead of a network connection.
    static HTTPClient FromSocket(std::unique_ptr<Sock>&& socket, const std::string& host, std::chrono::seconds timeout,
                                 size_t max_response_body = MAX_RESPONSE_BODY)
    {
        return HTTPClient{std::move(socket), host, timeout, max_response_body};
    }

    HTTPResponse Post(const std::string& endpoint,
                      std::span<const std::pair<std::string, std::string>> headers,
                      const std::string& body);

private:
    struct RecvEOF : CConnectionFailed { using CConnectionFailed::CConnectionFailed; };

    std::unique_ptr<Sock> m_socket;
    std::string m_host;
    std::chrono::seconds m_timeout;
    size_t m_max_response_body;

    HTTPClient(std::unique_ptr<Sock>&& socket, const std::string& host, std::chrono::seconds timeout,
               size_t max_response_body = MAX_RESPONSE_BODY)
        : m_socket(std::move(socket)), m_host(host), m_timeout(timeout), m_max_response_body(max_response_body) {}
    bool SendRequest(std::string_view request);
    HTTPResponse ReadResponse();
    std::optional<std::string> Recv(std::chrono::time_point<std::chrono::steady_clock> deadline);
};

inline HTTPClient HTTPClient::Connect(const std::string& host, uint16_t port, std::chrono::seconds timeout,
                                     size_t max_response_body)
{
    std::vector<CService> services = Lookup(host, port, true, 256);
    if (services.empty()) {
        throw CConnectionFailed(strprintf("Could not resolve host: %s", host));
    }

    const auto deadline{std::chrono::steady_clock::now() + timeout};
    for (const CService& service : services) {
        const auto time_left{std::chrono::duration_cast<std::chrono::milliseconds>(deadline - std::chrono::steady_clock::now())};
        if (time_left.count() <= 0) break;

        auto sock = ConnectDirectly(service, true, time_left);
        if (sock) return HTTPClient{std::move(sock), host, timeout, max_response_body};
    }

    throw CConnectionFailed{"Could not connect to the server"};
}

inline HTTPResponse HTTPClient::Post(const std::string& endpoint,
                              std::span<const std::pair<std::string, std::string>> headers,
                              const std::string& body)
{
    try {
        auto has_crlf = [](std::string_view s) {
            return s.find('\r') != std::string_view::npos || s.find('\n') != std::string_view::npos;
        };
        if (has_crlf(endpoint) || has_crlf(m_host)) throw HTTPError{"CR/LF in HTTP endpoint or host"};
        for (const auto& [name, value] : headers) {
            if (has_crlf(name) || has_crlf(value)) throw HTTPError{"CR/LF in HTTP header"};
        }

        std::string request = strprintf("POST %s HTTP/1.1\r\n"
                                        "Host: %s\r\n"
                                        "Connection: close\r\n"
                                        "Content-Length: %d\r\n",
                                        endpoint, m_host, body.size());

        for (const auto& [name, value] : headers) {
            request += strprintf("%s: %s\r\n", name, value);
        }
        request += "\r\n";
        request += body;

        if (!SendRequest(request)) {
            throw CConnectionFailed("Failed to send HTTP request");
        }

        return ReadResponse();
    } catch (const HTTPError& e) {
        throw CConnectionFailed(strprintf("HTTP error: %s", e.what()));
    }
}

inline bool HTTPClient::SendRequest(std::string_view request)
{
    const auto deadline{std::chrono::steady_clock::now() + m_timeout};

    while (!request.empty()) {
        Sock::Event event{0};
        auto time_left = std::chrono::duration_cast<std::chrono::milliseconds>(
            deadline - std::chrono::steady_clock::now());
        if (time_left.count() <= 0 || !m_socket->Wait(time_left, Sock::SendEvent, &event)) {
            return false;
        }

        if (!(event & Sock::SendEvent)) {
            continue;
        }

        ssize_t sent = m_socket->Send(request.data(), request.size(), MSG_NOSIGNAL);
        if (sent < 0) {
            int err = WSAGetLastError();
            if (!IOErrorIsPermanent(err)) {
                std::this_thread::yield();
                continue;
            }
            return false;
        }
        request.remove_prefix(sent);
    }
    return true;
}

inline HTTPResponse HTTPClient::ReadResponse()
{
    HTTPResponse response;
    std::string buffer;
    const auto deadline{std::chrono::steady_clock::now() + m_timeout};

    size_t headers_end = 0;

    while (headers_end == 0) {
        if (auto result{Recv(deadline)}) {
            buffer.append(*result);
        } else {
            std::this_thread::yield();
            continue;
        }

        size_t pos = buffer.find("\r\n\r\n");
        if (pos != std::string::npos) {
            headers_end = pos + 4;
        } else if (buffer.size() > MAX_RESPONSE_HEADERS) {
            throw HTTPError{"Response headers exceed MAX_RESPONSE_HEADERS"};
        }
    }

    util::LineReader reader(std::string_view{buffer.data(), headers_end}, headers_end);
    auto status_line = reader.ReadLine();
    if (!status_line) {
        throw HTTPError{"Failed to read status line"};
    }

    const std::string_view status_str = *status_line;
    if (status_str.size() < 12 || !status_str.starts_with("HTTP/")) {
        throw HTTPError{"Invalid status line"};
    }

    size_t space1 = status_str.find(' ');
    if (space1 == std::string::npos || space1 + 4 > status_str.size()) {
        throw HTTPError{"Invalid status line format"};
    }

    std::string_view status_code_str = status_str.substr(space1 + 1, 3);
    auto status_code = ToIntegral<int>(status_code_str);
    if (!status_code) {
        throw HTTPError{"Invalid status code"};
    }
    response.status = *status_code;

    HTTPResponseHeaders headers;
    headers.Read(reader);

    size_t content_length = 0;
    bool chunked = false;
    bool has_content_length = false;

    auto transfer_encoding = headers.FindFirst("transfer-encoding");
    if (transfer_encoding && ToLower(*transfer_encoding).find("chunked") != std::string::npos) {
        chunked = true;
    } else {
        auto content_length_header = headers.FindFirst("content-length");
        if (content_length_header) {
            auto maybe_len = ToIntegral<size_t>(*content_length_header);
            if (!maybe_len) {
                throw HTTPError{"Invalid Content-Length"};
            }
            content_length = *maybe_len;
            has_content_length = true;
            if (content_length > m_max_response_body) {
                throw HTTPError{"Content-Length exceeds MAX_RESPONSE_BODY"};
            }
        }
    }

    buffer.erase(0, headers_end);

    if (chunked) {
        std::string body;

        while (true) {
            std::string_view chunk_data{buffer};
            size_t line_end = chunk_data.find("\r\n");

            if (line_end == std::string::npos) {
                if (buffer.size() > MAX_CHUNK_METADATA) {
                    throw HTTPError{"chunk header exceeds MAX_CHUNK_METADATA"};
                }
            } else {
                std::string_view size_str = chunk_data.substr(0, line_end);
                size_t semi = size_str.find(';');
                if (semi != std::string::npos) {
                    size_str = size_str.substr(0, semi);
                }

                const auto chunk_size{ToIntegral<uint64_t>(util::TrimStringView(size_str), 16)};
                if (!chunk_size) {
                    throw HTTPError{"Invalid chunk size"};
                }

                if (*chunk_size == 0) {
                    buffer.erase(0, line_end + 2);
                    size_t trailer_bytes = 0;
                    while (true) {
                        size_t crlf_pos = buffer.find("\r\n");
                        if (crlf_pos == std::string::npos) {
                            if (trailer_bytes + buffer.size() > MAX_CHUNK_METADATA) {
                                throw HTTPError{"chunk trailer exceeds MAX_CHUNK_METADATA"};
                            }
                            if (auto result{Recv(deadline)}) {
                                buffer.append(*result);
                            } else {
                                std::this_thread::yield();
                            }
                            continue;
                        }
                        trailer_bytes += crlf_pos + 2;
                        if (trailer_bytes > MAX_CHUNK_METADATA) {
                            throw HTTPError{"chunk trailer exceeds MAX_CHUNK_METADATA"};
                        }
                        buffer.erase(0, crlf_pos + 2);
                        if (crlf_pos == 0) break;
                    }
                    break;
                }

                size_t chunk_start = line_end + 2;
                if (*chunk_size > std::numeric_limits<size_t>::max() - chunk_start - 2) {
                    throw HTTPError{"Chunk size too large"};
                }
                size_t chunk_end = chunk_start + *chunk_size + 2;

                if (*chunk_size > m_max_response_body - body.size()) {
                    throw HTTPError{"chunked body exceeds MAX_RESPONSE_BODY"};
                }
                if (buffer.size() >= chunk_end) {
                    body.append(buffer, chunk_start, *chunk_size);

                    buffer.erase(0, chunk_end);
                    continue;
                }
            }

            while (true) {
                if (auto result{Recv(deadline)}) {
                    buffer.append(*result);
                    break;
                } else {
                    std::this_thread::yield();
                }
            }
        }

        response.body = std::move(body);
    } else if (has_content_length) {
        while (buffer.size() < content_length) {
            if (auto result{Recv(deadline)}) {
                buffer.append(*result);
            } else {
                std::this_thread::yield();
            }
        }

        buffer.resize(content_length);
        response.body = std::move(buffer);
    } else {
        if (buffer.size() > m_max_response_body) {
            throw HTTPError{"body exceeds MAX_RESPONSE_BODY"};
        }
        try {
            while (true) {
                if (auto result{Recv(deadline)}) {
                    buffer.append(*result);
                    if (buffer.size() > m_max_response_body) {
                        throw HTTPError{"body exceeds MAX_RESPONSE_BODY"};
                    }
                } else {
                    std::this_thread::yield();
                }
            }
        } catch (const RecvEOF&) {}
        response.body = std::move(buffer);
    }

    return response;
}

inline std::optional<std::string> HTTPClient::Recv(const std::chrono::time_point<std::chrono::steady_clock> deadline)
{
    auto wait_for_readable{[this](std::chrono::milliseconds timeout) -> bool {
        Sock::Event event{0};
        if (!m_socket->Wait(timeout, Sock::RecvEvent, &event)) {
            return false;
        }
        return (event & Sock::RecvEvent) != 0;
    }};

    auto time_left = std::chrono::duration_cast<std::chrono::milliseconds>(
        deadline - std::chrono::steady_clock::now());
    if (time_left.count() <= 0 || !wait_for_readable(time_left)) {
        throw CConnectionFailed{"timeout"};
    }

    char recv_buf[4096];
    ssize_t nrecv = m_socket->Recv(recv_buf, sizeof(recv_buf), 0);

    if (nrecv < 0) {
        int err = WSAGetLastError();
        if (!IOErrorIsPermanent(err)) {
            return std::nullopt;
        }
        throw CConnectionFailed{strprintf("Read error: %s", NetworkErrorString(err))};
    }

    if (nrecv == 0) {
        throw RecvEOF{"EOF"};
    }

    return std::string{recv_buf, static_cast<size_t>(nrecv)};
}

}

#endif
