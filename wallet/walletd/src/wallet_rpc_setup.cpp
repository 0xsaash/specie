// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet creation, mnemonic import and export, key generation, and backup confirmation.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include "handoff_request.hpp"
#include "handoff_activation.hpp"
#include "wallet_disaster_restore.hpp"
#include "node_tx.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_log.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/secure_wipe.h"
#include <sodium.h>
#include <algorithm>
#include <filesystem>

namespace specie::walletd {
using namespace specie::wallet;

static std::string vet_new_passphrase(const std::string& p) {
  if (p.empty())
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "passphrase must not be empty — an empty passphrase leaves seed.enc effectively unencrypted "
                       "(anyone with the file can decrypt it)");
  if (p.size() < 8)
    return "WEAK_PASSPHRASE: fewer than 8 characters — use a longer passphrase; seed.enc is only as "
           "strong as this passphrase";
  return {};
}

RPCMethod generatemnemonic() {
  return RPCMethod{"generatemnemonic",
                   "Recovery phrase. walletd is seed-configured at launch; reports that.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "mnemonic", ""},
                                 {RPCResult::Type::NUM, "words", ""},
                                 {RPCResult::Type::STR, "note", ""},
                             }},
                   RPCExamples{HelpExampleCli("generatemnemonic", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("mnemonic", "");
                     r.pushKV("words", int64_t(0));
                     r.pushKV("note",
                              "This walletd is provisioned from its configured BIP39 seed; the XMSS key "
                              "was generated at daemon start. No new recovery phrase is created here.");
                     return r;
                   }};
}

RPCMethod startkeygen() {
  return RPCMethod{"startkeygen",
                   "Keygen status. The daemon generates the key at startup, so this reflects it.\n",
                   {{"address_index", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "account address index"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "job", ""},
                                 {RPCResult::Type::NUM, "progress_bp", "0..10000"},
                                 {RPCResult::Type::BOOL, "done", ""},
                             }},
                   RPCExamples{HelpExampleCli("startkeygen", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const bool ready = w.km->has_root(w.km->active_index());
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("job", int64_t(1));
                     r.pushKV("progress_bp", int64_t(ready ? 10000 : 0));
                     r.pushKV("done", ready);
                     return r;
                   }};
}

RPCMethod keygenstatus() {
  return RPCMethod{"keygenstatus",
                   "Poll a keygen job (the daemon's key is generated at startup).\n",
                   {{"job", RPCArg::Type::NUM, RPCArg::Optional::NO, "job id from startkeygen"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "job", ""},
                                 {RPCResult::Type::NUM, "progress_bp", ""},
                                 {RPCResult::Type::BOOL, "done", ""},
                             }},
                   RPCExamples{HelpExampleCli("keygenstatus", "1")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const bool ready = w.km->has_root(w.km->active_index());
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("job", req.params[0].isNull() ? int64_t(1) : req.params[0].getInt<int64_t>());
                     r.pushKV("progress_bp", int64_t(ready ? 10000 : 0));
                     r.pushKV("done", ready);
                     return r;
                   }};
}

RPCMethod createwallet() {
  return RPCMethod{
      "createwallet",
      "Create a new wallet: generate a BIP39 recovery phrase, seal it under the passphrase, unlock.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "passphrase that encrypts the seed at rest"},
       {"words", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "phrase length: 12 or 24 (default 24)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "mnemonic", "the recovery phrase — write it down; shown once"},
                 {RPCResult::Type::NUM, "words", ""},
                 {RPCResult::Type::STR, "address", "active address"}}},
      RPCExamples{HelpExampleCli("createwallet", "\"<passphrase>\" 24")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "a wallet is already unlocked");
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "legacy --seed-hex mode: no at-rest wallet");
        if (std::filesystem::exists(w.seed_path))
          throw JSONRPCError(RPC_MISC_ERROR, "a wallet already exists; use walletunlock or importmnemonic");
        const std::string passphrase = req.params[0].get_str();
        const std::string pass_warning = vet_new_passphrase(passphrase);
        const int words = req.params[1].isNull() ? 24 : req.params[1].getInt<int>();
        if (words != 12 && words != 24)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "words must be 12 or 24");
        std::string mnemonic = specie::wallet::bip39_generate(words == 12 ? 128 : 256);
        {
          specie::wallet::Bip39Seed cs = specie::wallet::bip39_to_seed(mnemonic);
          std::string cerr;
          bool okc = declare_wallet_creation(w, cs, cerr);
          if (okc)
            okc = declare_backup_pending(w, cs, cerr);
          sodium_memzero(cs.data(), cs.size());
          if (!okc)
            throw JSONRPCError(RPC_MISC_ERROR, cerr);
        }
        std::vector<uint8_t> payload{'M'};
        payload.insert(payload.end(), mnemonic.begin(), mnemonic.end());
        specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
        sodium_memzero(payload.data(), payload.size());
        std::string err;
        if (!wallet_unlock(w, passphrase, err))
          throw JSONRPCError(RPC_MISC_ERROR, err);
        wlog(LogLevel::Info, "createwallet", "new wallet sealed + unlocked (" + std::to_string(words) + " words)");
        UniValue r(UniValue::VOBJ);
        r.pushKV("mnemonic", mnemonic);
        r.pushKV("words", int64_t(words));
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        if (!pass_warning.empty())
          r.pushKV("warning", pass_warning);
        return r;
      }};
}

static UniValue prepare_receiver(WalletContext& w, const std::string& phrase, const std::string& passphrase) {
  require_empty_handoff_receiver(w);
  const auto installation = w.signing_installation();
  auto seed = bip39_to_seed(phrase);
  ScopeWipe wipe_seed(seed);
  const bool sealed = has_state_file(w.seed_path);
  if (sealed) {
    auto blob = at_rest_read(w.seed_path, passphrase);
    if (!blob)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: cannot authenticate the existing seed");
    ScopeWipe wipe_blob(*blob);
    if (blob->empty() || blob->front() != 'H')
      throw JSONRPCError(RPC_WALLET_ERROR,
                         "HANDOFF_DESTINATION_IN_USE: this seed was not sealed by handoff preparation");
    blob->front() = 'M';
    auto existing = seed_from_blob(*blob, nullptr);
    if (!existing)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: invalid existing seed");
    ScopeWipe wipe_existing(*existing);
    if (*existing != seed)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_IN_USE: the existing seed differs");
  }
  const auto id = prepare_wallet_handoff(installation, w.keys_dir, seed, w.net, !sealed);
  if (!sealed) {
    std::vector<uint8_t> payload{'H'};
    payload.insert(payload.end(), phrase.begin(), phrase.end());
    ScopeWipe wipe_payload(payload);
    at_rest_write(w.seed_path, passphrase, payload);
  }
  UniValue result(UniValue::VOBJ);
  result.pushKV("status", "awaiting_handoff");
  result.pushKV("destination_id", id);
  result.pushKV("account", uint64_t(w.account));
  result.pushKV("receiver_request", make_handoff_request(seed, w.net, w.account, id));
  result.pushKV("network", std::string(node_chain_name(w.net)));
  return result;
}

RPCMethod importmnemonic() {
  return RPCMethod{
      "importmnemonic",
      "Restore a wallet from a BIP39 recovery phrase (seal under passphrase + unlock).\n",
      {{"mnemonic", RPCArg::Type::STR, RPCArg::Optional::NO, "the 12/24-word recovery phrase"},
       {"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "passphrase to encrypt the restored seed"},
       {"overwrite",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "confirm PERMANENTLY overwriting a DIFFERENT wallet already installed here (default false — refused). "
        "Ignored for a same-seed re-import or a fresh restore (never destructive)."},
       {"sole_device",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "confirm this is the ONLY device holding this phrase (default false — refused for a new seed). Without "
        "it, a restore that would claim the whole signing tree is refused (SECOND_DEVICE_UNCONFIRMED) to "
        "prevent two devices double-signing. To move a wallet between devices, use planned handoff "
        "(importmnemonic prepare_handoff=true, previewhandoff, stagehandoff, retirehandoff, activatehandoff). "
        "On a moved sole wallet, sole_device=true authorizes reclaiming primary after a full recovery scan "
        "against a synced node. Retire all older copies."},
       {"prepare_handoff",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "Prepare a locked receiving installation in a fresh wallet directory. Returns the destination ID and scoped receiver request. "
        "Requires overwrite and sole_device to be false."},
       {"recovery_destination",
        RPCArg::Type::STR,
        RPCArg::Optional::OMITTED,
        "Restore for disaster recovery in a fresh directory. Confirm a fixed independent address on the daemon terminal. "
        "Excludes overwrite, sole_device and prepare_handoff."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL, "restored", true, "ordinary import completed"},
                 {RPCResult::Type::STR, "address", true, "active address after ordinary import"},
                 {RPCResult::Type::STR, "status", true, "awaiting_handoff or recovery_only"},
                 {RPCResult::Type::STR, "destination_id", true, "prepared receiver ID"},
                 {RPCResult::Type::STR, "recovery_destination", true, "fixed disaster recovery address"},
                 {RPCResult::Type::NUM, "account", true, "prepared receiver account"},
                 {RPCResult::Type::STR_HEX, "receiver_request", true, "authenticated request for source preview"},
                 {RPCResult::Type::STR, "network", true, "prepared receiver network"}}},
      RPCExamples{HelpExampleCli("importmnemonic", "\"word1 word2 … word24\" \"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "lock the wallet before restoring");
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "legacy --seed-hex mode: cannot restore");
        std::string mnemonic = bip39_canonicalize(req.params[0].get_str());
        ScopeWipe wipe_mnemonic(mnemonic);
        std::string passphrase = req.params[1].get_str();
        ScopeWipe wipe_passphrase(passphrase);
        const std::string pass_warning = vet_new_passphrase(passphrase);
        if (!specie::wallet::bip39_validate(mnemonic))
          throw JSONRPCError(RPC_INVALID_PARAMETER, "invalid recovery phrase (unknown word or bad checksum)");
        const bool overwrite = req.params.size() > 2 && !req.params[2].isNull() && req.params[2].get_bool();
        const bool sole_device = req.params.size() > 3 && !req.params[3].isNull() && req.params[3].get_bool();
        const bool handoff = !req.params[4].isNull() && req.params[4].get_bool();
        if (!req.params[5].isNull()) {
          if (handoff || overwrite || sole_device)
            throw JSONRPCError(RPC_INVALID_PARAMETER,
                               "disaster recovery excludes overwrite, sole_device and prepare_handoff");
          auto result = prepare_recovery_wallet(w, _rpct, mnemonic, passphrase, req.params[5].get_str());
          if (!pass_warning.empty())
            result.pushKV("warning", pass_warning);
          return result;
        }
        if (handoff) {
          if (overwrite || sole_device)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "handoff preparation excludes overwrite and sole_device");
          return prepare_receiver(w, mnemonic, passphrase);
        }
        std::string err;
        const bool ok = restore_from_mnemonic(w, mnemonic, passphrase, err, overwrite, sole_device);
        sodium_memzero(mnemonic.data(), mnemonic.size());
        if (!ok)
          throw JSONRPCError(RPC_MISC_ERROR, err);
        UniValue r(UniValue::VOBJ);
        r.pushKV("restored", true);
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        if (!pass_warning.empty())
          r.pushKV("warning", pass_warning);
        return r;
      }};
}

RPCMethod exportmnemonic() {
  return RPCMethod{
      "exportmnemonic",
      "Reveal the recovery phrase (re-enter the passphrase). Back it up offline.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "the wallet passphrase (re-auth)"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "mnemonic", "the recovery phrase"}, {RPCResult::Type::NUM, "words", ""}}},
      RPCExamples{HelpExampleCli("exportmnemonic", "\"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (w.seed_path.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "this wallet has no recovery phrase (legacy --seed-hex mode)");
        throw_if_passphrase_cooldown(w);
        auto blob = specie::wallet::at_rest_read(w.seed_path, req.params[0].get_str());
        if (!blob) {
          note_passphrase_miss(w);
          throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "wrong passphrase");
        }
        note_passphrase_ok(w);
        std::string mnemonic;
        if (!blob->empty() && w.installation_device &&
            ((blob->front() == 'H' &&
              (w.installation_device->primary || w.installation_device->recovery_destination)) ||
             (blob->front() == 'R' && w.installation_device->recovery_destination)))
          blob->front() = 'M';
        auto seed_opt = seed_from_blob(*blob, &mnemonic);
        sodium_memzero(blob->data(), blob->size());
        if (seed_opt)
          sodium_memzero(seed_opt->data(), seed_opt->size());
        if (mnemonic.empty())
          throw JSONRPCError(RPC_MISC_ERROR, "this wallet has no recovery phrase (raw-seed wallet)");
        const auto nwords = std::count(mnemonic.begin(), mnemonic.end(), ' ') + 1;
        UniValue r(UniValue::VOBJ);
        r.pushKV("mnemonic", mnemonic);
        r.pushKV("words", int64_t(nwords));
        return r;
      }};
}

RPCMethod markbackupdone() {
  return RPCMethod{
      "markbackupdone",
      "Confirm the recovery-phrase backup (the word challenge passed). Clears getinfo.backup_pending\n"
      "so onboarding completes; until then the App keeps the backup step mounted and resumes it after a restart.\n",
      {},
      RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::BOOL, "backup_pending", "now false"}}},
      RPCExamples{HelpExampleCli("markbackupdone", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        clear_backup_pending(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("backup_pending", false);
        return r;
      }};
}
}
