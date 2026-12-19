// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet binding vault import, export, storage location, and device enrollment RPCs.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_vault_store.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/sha256.h"
#include <filesystem>
#include <cstdlib>
#include <span>
#include <sodium.h>
#include <crypto/hex_base.h>

namespace specie::walletd {
using namespace specie::wallet;

namespace sfs = std::filesystem;

static std::vector<std::pair<std::string, std::string>> detect_cloud_dirs() {
  std::vector<std::pair<std::string, std::string>> out;
  const char* home = std::getenv("HOME");
  if (!home)
    return out;
  const std::filesystem::path h(home);
  std::error_code ec;
  auto add_if = [&](const std::string& label, const std::filesystem::path& p) {
    if (std::filesystem::is_directory(p, ec))
      out.emplace_back(label, p.string());
  };
  add_if("iCloud Drive", h / "Library/Mobile Documents/com~apple~CloudDocs");
  const std::filesystem::path cs = h / "Library/CloudStorage";
  if (std::filesystem::is_directory(cs, ec)) {
    for (const auto& e : std::filesystem::directory_iterator(cs, ec)) {
      if (ec)
        break;
      const std::string n = e.path().filename().string();
      std::string label;
      if (n.rfind("GoogleDrive-", 0) == 0)
        label = "Google Drive";
      else if (n.rfind("Dropbox", 0) == 0)
        label = "Dropbox";
      else if (n.rfind("OneDrive", 0) == 0)
        label = "OneDrive";
      if (!label.empty() && std::filesystem::is_directory(e.path(), ec))
        out.emplace_back(label, e.path().string());
    }
  }
  add_if("Dropbox", h / "Dropbox");
  add_if("Google Drive", h / "Google Drive");
  return out;
}

RPCMethod enroldevice() {
  return RPCMethod{
      "enroldevice",
      "Grant a SECOND device a disjoint slice of this wallet's leaf ranges (wallet spec wr:multidevice).\n"
      "One seed on two devices is safe only when each holds its own disjoint leaf range: without it both\n"
      "pick the same next leaf, sign two different messages under it, and — because the XMSS auth path is\n"
      "public — forfeit EVERY coin at that address. A device that was never enrolled refuses to sign\n"
      "rather than defaulting to the whole tree, so run this BEFORE restoring the seed elsewhere.\n"
      "The slice is carved from the TOP of this device's effective range (farthest from its cursor); the\n"
      "grantee's record is added and replicated through the vault (records are write-once: this device's own\n"
      "record is not rewritten — its effective interval shrinks by the slice).\n",
      {
          {"device_id",
           RPCArg::Type::STR,
           RPCArg::Optional::NO,
           "the new device ID reported by importmnemonic or unlock"},
          {"leaves",
           RPCArg::Type::NUM,
           RPCArg::Default{16384},
           "normal-payment leaves to grant per branch; the uppermost grant also receives the available sweep tail"},
      },
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "device_id", "the enrolled device"},
                    {RPCResult::Type::ARR,
                     "granted",
                     "the intervals now held by that device",
                     {
                         {RPCResult::Type::OBJ,
                          "",
                          "",
                          {
                              {RPCResult::Type::NUM, "branch", "0 = receive, 1 = internal/change"},
                              {RPCResult::Type::NUM, "lo", "first leaf granted"},
                              {RPCResult::Type::NUM, "hi", "one past the last leaf granted"},
                          }},
                     }},
                    {RPCResult::Type::STR, "note", "how to complete the enrolment"},
                }},
      RPCExamples{HelpExampleCli("enroldevice", "\"a1b2c3...\" 16384")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.km || !w.signer)
          throw JSONRPCError(RPC_WALLET_ERROR, "wallet not ready");
        const std::string peer = req.params[0].get_str();
        const uint64_t leaves =
            req.params.size() > 1 && !req.params[1].isNull() ? uint64_t(req.params[1].getInt<int64_t>()) : 16384;
        const std::vector<specie::wallet::RangeGrant> grants = enroll_device(w, peer, leaves);
        UniValue arr(UniValue::VARR);
        for (const auto& g : grants) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("branch", int64_t(g.grantee.change));
          o.pushKV("lo", int64_t(g.grantee.range.lo));
          o.pushKV("hi", int64_t(g.grantee.range.hi));
          arr.push_back(o);
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("device_id", peer);
        r.pushKV("granted", arr);
        r.pushKV("note", "copy the vault replica to the new device; it refuses to sign until it sees this grant");
        return r;
      }};
}

RPCMethod vaultstatus() {
  return RPCMethod{
      "vaultstatus",
      "Binding-vault status: bound-key count + vault-key fingerprint.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "bindings", "one-time keys bound (frozen) in the live map"},
                    {RPCResult::Type::BOOL, "vault_key_ready", "the seed-derived vault key is available (unlocked)"},
                    {RPCResult::Type::STR_HEX, "vault_key_fp", "first 4 bytes of the SHA-256 digest of the vault key"},
                }},
      RPCExamples{HelpExampleCli("vaultstatus", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("bindings", int64_t(w.signer ? w.signer->size() : 0));
        r.pushKV("vault_key_ready", w.vault_key_ready);
        std::string fingerprint;
        if (w.vault_key_ready) {
          const auto digest = sha256(w.vault_key.data(), w.vault_key.size());
          fingerprint = HexStr(std::span(digest).first(4));
        }
        r.pushKV("vault_key_fp", fingerprint);
        r.pushKV("autosaved", !w.vault_path.empty() && !(w.signer && w.signer->recovery_destination()));
        return r;
      }};
}

RPCMethod vaultexport() {
  return RPCMethod{
      "vaultexport",
      "Seal the binding-map replica under the seed-derived vault key. Returns the encrypted\n"
      "blob hex — the CLIENT writes it wherever it wants. Portable only between THIS wallet's own devices\n"
      "(same seed) — the container is ours, but the replay bytes inside are frozen. (No server-side file\n"
      "path: the daemon must not be an arbitrary filesystem write primitive for a cookie holder; configured\n"
      "vault backups go to the retargetable vault_path via autosave.)\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "bindings", "records sealed"},
                    {RPCResult::Type::NUM, "blob_bytes", ""},
                    {RPCResult::Type::STR_HEX, "blob_hex", "the sealed vault blob"},
                }},
      RPCExamples{HelpExampleCli("vaultexport", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.signer || !w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault unavailable (wallet locked?)");
        if (w.signer->recovery_destination())
          throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: a recovery wallet cannot export a writer snapshot");
        VaultContent vc;
        const std::vector<uint8_t> blob = seal_writer_snapshot(w, vc);
        UniValue r(UniValue::VOBJ);
        r.pushKV("bindings", int64_t(vc.bindings.size()));
        r.pushKV("blob_bytes", int64_t(blob.size()));
        r.pushKV("blob_hex", HexStr(blob));
        wlog(LogLevel::Info, "vault", "exported " + std::to_string(vc.bindings.size()) + " binding(s)");
        return r;
      }};
}

RPCMethod vaultimport() {
  return RPCMethod{
      "vaultimport",
      "Open a binding-vault blob, merge it into the live binding map by SET UNION, and apply\n"
      "the new bindings durably. A same-path/different-dig record is a DOUBLE-SIGN alarm — reported in\n"
      "`conflicts`, never merged (the local binding is KEPT). Supply `blob_hex` (the client reads any file\n"
      "itself — the daemon takes no server-side path, to avoid an arbitrary-read/existence-oracle primitive).\n",
      {{"blob_hex", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the sealed vault blob hex"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "added", "new bindings adopted (union)"},
                    {RPCResult::Type::NUM,
                     "range_conflicts",
                     "leaf-range overlaps this merge surfaced (the affected branches are now FROZEN)"},
                    {RPCResult::Type::NUM, "bindings", "live binding count after merge"},
                    {RPCResult::Type::ARR,
                     "conflicts",
                     "DOUBLE-SIGN alarms (same path, different dig)",
                     {{RPCResult::Type::OBJ,
                       "",
                       "",
                       {{RPCResult::Type::NUM, "change", ""},
                        {RPCResult::Type::NUM, "index", ""},
                        {RPCResult::Type::STR_HEX, "local_dig", ""},
                        {RPCResult::Type::STR_HEX, "incoming_dig", ""}}}}},
                }},
      RPCExamples{HelpExampleCli("vaultimport", "\"<blob_hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.signer || !w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault unavailable (wallet locked?)");
        std::vector<uint8_t> blob;
        if (req.params.empty() || req.params[0].isNull())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "provide blob_hex");
        const std::vector<unsigned char> b = ParseHexV(req.params[0], "blob_hex");
        blob.assign(b.begin(), b.end());
        const VaultImportResult vr = import_vault(w, blob);
        UniValue carr(UniValue::VARR);
        for (const auto& c : vr.conflicts) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("change", int64_t(c.path.change));
          o.pushKV("index", int64_t(c.path.index));
          o.pushKV("leaf", int64_t(c.path.leaf));
          o.pushKV("local_dig", HexStr(c.local));
          o.pushKV("incoming_dig", HexStr(c.incoming));
          carr.push_back(o);
        }
        UniValue frozen(UniValue::VARR);
        for (const auto& cm : vr.frozen_coins)
          frozen.push_back(HexStr(cm));
        UniValue r(UniValue::VOBJ);
        r.pushKV("added", int64_t(vr.added));
        r.pushKV("bindings", int64_t(w.signer->size()));
        r.pushKV("conflicts", carr);
        r.pushKV("range_conflicts", int64_t(vr.range_conflicts));
        r.pushKV("frozen_coins", frozen);
        r.pushKV("restore_tier", int64_t(restore_tier(w)));
        r.pushKV("tier1_enabled", vr.tier1_armed);
        if (!vr.tier1_armed)
          r.pushKV("note", vr.checkpoint_note + " Records merged without advancing recovery authority.");
        wlog(LogLevel::Info,
             "vault",
             "imported: +" + std::to_string(vr.added) + " binding(s), " + std::to_string(vr.conflicts.size()) +
                 " conflict(s)");
        return r;
      }};
}

RPCMethod vaultlocation() {
  return RPCMethod{
      "vaultlocation",
      "Where the encrypted vault auto-saves, plus detected cloud folders you can retarget it to. The\n"
      "vault is encrypted+authenticated under your seed, so syncing it via iCloud / Google Drive / Dropbox\n"
      "is safe — the folder host never sees a spendable secret.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "dir", "the directory vault.bin auto-saves into"},
                    {RPCResult::Type::STR, "path", "the full vault.bin path"},
                    {RPCResult::Type::BOOL, "autosaved", "auto-save is on"},
                    {RPCResult::Type::ARR,
                     "candidates",
                     "detected cloud folders",
                     {{RPCResult::Type::OBJ,
                       "",
                       "",
                       {{RPCResult::Type::STR, "label", ""},
                        {RPCResult::Type::STR, "dir", ""},
                        {RPCResult::Type::BOOL, "current", "this is the active location"}}}}},
                }},
      RPCExamples{HelpExampleCli("vaultlocation", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const std::string cur_dir =
            w.vault_path.empty() ? std::string() : std::filesystem::path(w.vault_path).parent_path().string();
        UniValue cands(UniValue::VARR);
        for (const auto& [label, dir] : detect_cloud_dirs()) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("label", label);
          o.pushKV("dir", dir);
          o.pushKV("current", dir == cur_dir);
          cands.push_back(o);
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("dir", cur_dir);
        r.pushKV("path", w.vault_path);
        r.pushKV("autosaved", !w.vault_path.empty() && !(w.signer && w.signer->recovery_destination()));
        r.pushKV("candidates", cands);
        return r;
      }};
}

RPCMethod vaultsetlocation() {
  return RPCMethod{
      "vaultsetlocation",
      "Point the vault auto-save at a directory — e.g. a folder your iCloud / Google Drive / Dropbox\n"
      "client syncs — so the encrypted replica reaches your other devices automatically. Writes this device's replica\n"
      "there immediately. The choice is durable across restarts.\n",
      {{"dir", RPCArg::Type::STR, RPCArg::Optional::NO, "existing backup directory"},
       {"passphrase", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "required for a custom backup directory"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR, "path", "this device's replica path"},
                    {RPCResult::Type::NUM, "bindings", "records written"},
                }},
      RPCExamples{HelpExampleCli("vaultsetlocation", "\"~/Library/Mobile Documents/com~apple~CloudDocs\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.vault_key_ready)
          throw JSONRPCError(RPC_WALLET_ERROR, "vault key unavailable (locked?)");
        std::string dir = req.params[0].get_str();
        if (!dir.empty() && dir[0] == '~') {
          const char* home = std::getenv("HOME");
          if (home)
            dir = std::string(home) + dir.substr(1);
        }
        std::error_code ec;
        if (!std::filesystem::is_directory(dir, ec))
          throw JSONRPCError(RPC_INVALID_PARAMETER, "not a directory: " + dir);
        dir = sfs::canonical(dir).string();
        bool approved = dir == sfs::canonical(sfs::path(w.keys_dir).parent_path()) ||
                        dir == sfs::weakly_canonical(sfs::path(w.vault_path).parent_path());
        for (const auto& candidate : detect_cloud_dirs())
          approved |= dir == sfs::weakly_canonical(candidate.second);
        if (!approved) {
          if (req.params.size() < 2 || req.params[1].isNull() || w.seed_path.empty())
            throw JSONRPCError(RPC_INVALID_PARAMETER, "a custom backup location requires the wallet passphrase");
          throw_if_passphrase_cooldown(w);
          auto secret = at_rest_read(w.seed_path, req.params[1].get_str());
          if (!secret) {
            note_passphrase_miss(w);
            throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "wrong passphrase");
          }
          sodium_memzero(secret->data(), secret->size());
          note_passphrase_ok(w);
        }
        select_vault_directory(w, dir);
        wlog(LogLevel::Info, "vault", "backup location set to " + dir);
        UniValue r(UniValue::VOBJ);
        r.pushKV("path", w.vault_path);
        r.pushKV("bindings", int64_t(w.signer ? w.signer->size() : 0));
        return r;
      }};
}
}
