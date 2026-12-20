// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Command-line client for specie-walletd JSON-RPC.
// Reads the daemon cookie, sends one method with typed positional or named parameters,
// and prints the JSON result. Passphrases and mnemonics are prompted (or read from stdin)
// and are refused as command-line arguments.

#include "wallet_cli_convert.hpp"

#include <rpc/request.h>
#include <univalue.h>

#include "specie/wallet/secure_wipe.h"

#include <sodium.h>

#include <event2/buffer.h>
#include <event2/event.h>
#include <event2/http.h>

#include <termios.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

constexpr const char* kDefaultHost = "127.0.0.1";
constexpr int kDefaultPort = 18645;
constexpr int kHttpTimeoutSec = 180;

void Wipe(std::string& s) {
  specie::wallet::secure_wipe(s);
  s.clear();
}

// UniValue keeps string payloads in a private buffer; getValStr is that buffer.
void WipeJsonStrings(UniValue& v) {
  if (v.isStr()) {
    Wipe(const_cast<std::string&>(v.getValStr()));
    return;
  }
  if (!v.isArray() && !v.isObject())
    return;
  for (UniValue& child : const_cast<std::vector<UniValue>&>(v.getValues()))
    WipeJsonStrings(child);
}

struct JsonWipeGuard {
  UniValue& v;
  ~JsonWipeGuard() { WipeJsonStrings(v); }
};

std::string HomeDatadir() {
  const char* home = std::getenv("HOME");
  if (!home || !*home)
    throw std::runtime_error("HOME is unset; pass --datadir");
  return (std::filesystem::path(home) / ".specie-walletd").string();
}

std::string Base64(const std::string& in) {
  static const char* T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  std::string out;
  int val = 0, bits = -6;
  for (unsigned char c : in) {
    val = (val << 8) + c;
    bits += 8;
    while (bits >= 0) {
      out.push_back(T[(val >> bits) & 0x3f]);
      bits -= 6;
    }
  }
  if (bits > -6)
    out.push_back(T[((val << 8) >> (bits + 8)) & 0x3f]);
  while (out.size() % 4)
    out.push_back('=');
  return out;
}

bool StdinIsTty() {
  return ::isatty(STDIN_FILENO) == 1;
}

std::string ReadLine(bool echo) {
  struct termios oldt{};
  bool restored = true;
  if (!echo && StdinIsTty()) {
    if (tcgetattr(STDIN_FILENO, &oldt) != 0)
      throw std::runtime_error("cannot disable terminal echo for secret prompt");
    struct termios newt = oldt;
    newt.c_lflag &= static_cast<decltype(newt.c_lflag)>(~ECHO);
    if (tcsetattr(STDIN_FILENO, TCSANOW, &newt) != 0)
      throw std::runtime_error("cannot disable terminal echo for secret prompt");
    restored = false;
  }
  std::string line;
  std::getline(std::cin, line);
  if (!restored)
    tcsetattr(STDIN_FILENO, TCSANOW, &oldt);
  if (!echo && StdinIsTty())
    std::fputc('\n', stderr);
  while (!line.empty() && (line.back() == '\r' || line.back() == '\n'))
    line.pop_back();
  return line;
}

std::string PromptSecret(const char* prompt, const char* what) {
  if (StdinIsTty())
    std::fputs(prompt, stderr);
  std::string s = ReadLine(/*echo=*/false);
  if (s.empty())
    throw std::runtime_error(std::string(what) + " must not be empty");
  return s;
}

std::string PromptOptionalSecret(const char* prompt) {
  if (StdinIsTty())
    std::fputs(prompt, stderr);
  return ReadLine(/*echo=*/false);
}

std::string PromptNewPassphrase() {
  std::string a = PromptSecret("Passphrase: ", "passphrase");
  if (!StdinIsTty())
    return a;
  std::string b = PromptSecret("Confirm passphrase: ", "passphrase");
  if (a != b) {
    Wipe(a);
    Wipe(b);
    throw std::runtime_error("passphrases do not match");
  }
  Wipe(b);
  return a;
}

bool IsSecretMethod(std::string_view m) {
  return m == "createwallet" || m == "walletunlock" || m == "exportmnemonic" || m == "importmnemonic" ||
         m == "vaultsetlocation" || m == "retirehandoff" || m == "activatehandoff";
}

bool LooksNamedSecret(const std::string& a) {
  return a.rfind("passphrase=", 0) == 0 || a.rfind("mnemonic=", 0) == 0;
}

bool IsJsonBool(const std::string& a) {
  return a == "true" || a == "false";
}

bool LooksLikeAddress(std::string_view s) {
  return (s.rfind("spc1", 0) == 0 || s.rfind("tspc1", 0) == 0 || s.rfind("rspc1", 0) == 0) &&
         s.find_first_of(" \t\r\n") == std::string_view::npos;
}

bool LooksLikeJsonObject(std::string_view s) {
  const auto i = s.find_first_not_of(" \t\r\n");
  return i != std::string_view::npos && s[i] == '{';
}

void RefuseSecretArgs(const std::string& method, bool named, const std::vector<std::string>& args) {
  if (!IsSecretMethod(method))
    return;
  if (named) {
    for (const auto& a : args) {
      if (LooksNamedSecret(a) || a.find('=') == std::string::npos)
        throw std::runtime_error(method + " refuses passphrase and mnemonic as arguments");
    }
    return;
  }
  if (method == "createwallet") {
    if (args.size() > 1)
      throw std::runtime_error("createwallet refuses a passphrase as an argument");
    if (args.size() == 1 && args[0] != "12" && args[0] != "24")
      throw std::runtime_error("createwallet refuses a passphrase as an argument");
    return;
  }
  if (method == "importmnemonic") {
    if (args.size() > 4)
      throw std::runtime_error("importmnemonic refuses a mnemonic or passphrase as an argument");
    for (size_t i = 0; i < args.size(); ++i) {
      const bool ok = (i < 3) ? IsJsonBool(args[i]) : LooksLikeAddress(args[i]);
      if (!ok)
        throw std::runtime_error("importmnemonic refuses a mnemonic or passphrase as an argument");
    }
    return;
  }
  if (method == "vaultsetlocation") {
    if (args.size() > 1)
      throw std::runtime_error("vaultsetlocation refuses a passphrase as an argument");
    if (args.empty())
      throw std::runtime_error("vaultsetlocation expects <dir> (passphrase is prompted when needed)");
    return;
  }
  if (method == "retirehandoff") {
    if (args.size() > 3)
      throw std::runtime_error("retirehandoff refuses a passphrase as an argument");
    if (args.size() < 3)
      throw std::runtime_error("retirehandoff expects <destination_id> <receiver_request> <transfer_id> "
                               "(passphrase is prompted)");
    return;
  }
  if (method == "activatehandoff") {
    if (args.size() > 1 || (args.size() == 1 && !LooksLikeJsonObject(args[0])))
      throw std::runtime_error("activatehandoff refuses a passphrase as an argument");
    if (args.empty())
      throw std::runtime_error("activatehandoff expects <handoff-json> (passphrase is prompted)");
    return;
  }
  if (!args.empty())
    throw std::runtime_error(method + " refuses a passphrase as an argument");
}

struct HttpResp {
  int code = 0;
  std::string body;
};

void OnHttp(evhttp_request* req, void* arg) {
  auto* r = static_cast<HttpResp*>(arg);
  if (!req) {
    r->code = -1;
    return;
  }
  r->code = evhttp_request_get_response_code(req);
  evbuffer* buf = evhttp_request_get_input_buffer(req);
  const size_t n = evbuffer_get_length(buf);
  r->body.resize(n);
  if (n)
    evbuffer_remove(buf, r->body.data(), n);
}

HttpResp HttpPost(int port, const std::string& auth, const std::string& body) {
  HttpResp r;
  event_base* base = event_base_new();
  evhttp_connection* conn = evhttp_connection_base_new(base, nullptr, kDefaultHost, static_cast<uint16_t>(port));
  evhttp_connection_set_timeout(conn, kHttpTimeoutSec);
  evhttp_request* req = evhttp_request_new(OnHttp, &r);
  auto* oh = evhttp_request_get_output_headers(req);
  evhttp_add_header(oh, "Host", kDefaultHost);
  evhttp_add_header(oh, "Authorization", ("Basic " + auth).c_str());
  evhttp_add_header(oh, "Content-Type", "application/json");
  evhttp_add_header(oh, "Connection", "close");
  evbuffer* ob = evhttp_request_get_output_buffer(req);
  evbuffer_add(ob, body.data(), body.size());
  evhttp_make_request(conn, req, EVHTTP_REQ_POST, "/");
  event_base_dispatch(base);
  evhttp_connection_free(conn);
  event_base_free(base);
  return r;
}

std::string ReadCookie(const std::filesystem::path& path) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    throw std::runtime_error("cannot read cookie " + path.string() + "; is specie-walletd running?");
  std::string s((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
  while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' '))
    s.pop_back();
  if (s.empty())
    throw std::runtime_error("cookie file is empty: " + path.string());
  return s;
}

bool ConsumeOpt(int& i, int argc, char** argv, const char* key, std::string& out) {
  const std::string a = argv[i];
  const std::string pfx = std::string(key) + "=";
  if (a.rfind(pfx, 0) == 0) {
    out = a.substr(pfx.size());
    return true;
  }
  if (a == key) {
    if (i + 1 >= argc)
      throw std::runtime_error(std::string(key) + " needs a value");
    out = argv[++i];
    return true;
  }
  return false;
}

void Usage(std::ostream& o) {
  o << "specie-wallet-cli — JSON-RPC client for specie-walletd\n\n"
    << "  specie-wallet-cli [options] <method> [params...]\n\n"
    << "  --datadir=<dir>         walletd datadir (default ~/.specie-walletd)\n"
    << "  --rpccookiefile=<path>  cookie file (default <datadir>/.cookie)\n"
    << "  --rpcport=<n>           walletd RPC port (default 18645)\n"
    << "  --named                 named parameters (name=value)\n"
    << "  Connects to 127.0.0.1 only. Passphrases and mnemonics are prompted.\n";
}

}  // namespace

int main(int argc, char** argv) {
  if (sodium_init() < 0) {
    std::cerr << "sodium_init failed\n";
    return 1;
  }
  try {
    std::string datadir;
    std::string cookiefile;
    std::string port_s;
    bool named = false;
    std::vector<std::string> rest;
    for (int i = 1; i < argc; ++i) {
      const std::string a = argv[i];
      if (a == "--help" || a == "-h") {
        Usage(std::cout);
        return 0;
      }
      if (a == "--named") {
        named = true;
        continue;
      }
      if (ConsumeOpt(i, argc, argv, "--datadir", datadir))
        continue;
      if (ConsumeOpt(i, argc, argv, "--rpccookiefile", cookiefile))
        continue;
      if (ConsumeOpt(i, argc, argv, "--rpcport", port_s))
        continue;
      if (a.rfind("--", 0) == 0) {
        const auto eq = a.find('=');
        const std::string opt_name = (eq == std::string::npos) ? a : a.substr(0, eq);
        throw std::runtime_error("unknown option " + opt_name + " (try --help)");
      }
      rest.emplace_back(a);
    }
    if (rest.empty()) {
      Usage(std::cerr);
      return 1;
    }
    const std::string method = rest.front();
    rest.erase(rest.begin());
    RefuseSecretArgs(method, named, rest);

    if (datadir.empty())
      datadir = HomeDatadir();
    if (cookiefile.empty())
      cookiefile = (std::filesystem::path(datadir) / ".cookie").string();
    int port = kDefaultPort;
    if (!port_s.empty()) {
      port = std::stoi(port_s);
      if (port <= 0 || port > 65535)
        throw std::runtime_error("invalid --rpcport");
    }

    std::string passphrase;
    std::string mnemonic;
    specie::wallet::ScopeWipe<std::string> wipe_pass(passphrase);
    specie::wallet::ScopeWipe<std::string> wipe_mn(mnemonic);
    if (method == "createwallet")
      passphrase = PromptNewPassphrase();
    else if (method == "walletunlock" || method == "exportmnemonic" || method == "retirehandoff" ||
             method == "activatehandoff")
      passphrase = PromptSecret("Passphrase: ", "passphrase");
    else if (method == "vaultsetlocation")
      passphrase = PromptOptionalSecret("Passphrase (leave empty for default/cloud dir): ");
    else if (method == "importmnemonic") {
      mnemonic = PromptSecret("Recovery phrase: ", "mnemonic");
      passphrase = PromptNewPassphrase();
    }

    const std::string cookie = ReadCookie(cookiefile);
    int start = 0;
    if (method == "createwallet" || method == "walletunlock" || method == "exportmnemonic" ||
        method == "retirehandoff" || method == "activatehandoff")
      start = 1;
    else if (method == "importmnemonic")
      start = 2;
    UniValue params = named ? specie::walletd::WalletCliConvertNamed(method, rest, start)
                            : specie::walletd::WalletCliConvertValues(method, rest, start);
    JsonWipeGuard wipe_params{params};
    if (!passphrase.empty() || !mnemonic.empty()) {
      if (named) {
        if (!mnemonic.empty())
          params.pushKV("mnemonic", mnemonic);
        if (!passphrase.empty())
          params.pushKV("passphrase", passphrase);
      } else if (method == "vaultsetlocation") {
        params.push_back(passphrase);
      } else {
        UniValue filled(UniValue::VARR);
        if (!mnemonic.empty())
          filled.push_back(mnemonic);
        if (!passphrase.empty())
          filled.push_back(passphrase);
        for (const auto& v : params.getValues())
          filled.push_back(v);
        params = std::move(filled);
      }
    }

    UniValue request = JSONRPCRequestObj(method, params, "1");
    JsonWipeGuard wipe_request{request};
    std::string body = request.write();
    specie::wallet::ScopeWipe<std::string> wipe_body(body);
    Wipe(passphrase);
    Wipe(mnemonic);
    WipeJsonStrings(params);
    WipeJsonStrings(request);
    const HttpResp r = HttpPost(port, Base64(cookie), body);
    Wipe(body);
    if (r.code < 0)
      throw std::runtime_error("connection to 127.0.0.1:" + std::to_string(port) + " failed");
    if (r.code == 401)
      throw std::runtime_error("authentication failed (HTTP 401); cookie " + cookiefile);
    if (r.code == 403)
      throw std::runtime_error("method '" + method + "' is not permitted for this cookie role (HTTP 403)");
    UniValue reply;
    if (!reply.read(r.body) || !reply.isObject())
      throw std::runtime_error("invalid JSON-RPC reply (HTTP " + std::to_string(r.code) + ")");
    const UniValue& err = reply.find_value("error");
    if (!err.isNull() && !err.isFalse()) {
      const UniValue& msg = err.isObject() ? err.find_value("message") : err;
      std::cerr << (msg.isStr() ? msg.get_str() : err.write()) << "\n";
      return 1;
    }
    const UniValue& result = reply.find_value("result");
    if (result.isStr())
      std::cout << result.get_str() << "\n";
    else
      std::cout << result.write(2) << "\n";
    return 0;
  } catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
