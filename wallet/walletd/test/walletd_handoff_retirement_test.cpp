// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Exercise the source's irreversible transition on both sides of the installation-record rename.
#include "bbox_harness.hpp"
#include "handoff_retirement.hpp"
#include "handoff_request.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_state_files.hpp"

using namespace specie::walletd;

template <class F> static bool refused(F&& call, const std::string& reason) {
  try {
    call();
  } catch (const std::exception& e) {
    return std::string(e.what()).find(reason) != std::string::npos;
  } catch (const UniValue& e) {
    return e["message"].get_str().find(reason) != std::string::npos;
  }
  return false;
}

static void check_move(const sfs::path& base, Rpc& rpc, bool interrupt_commit) {
  FakeChain chain;
  Bip39Seed seed{};
  seed.fill(0x5a);
  Device source;
  source.setup("source", base / "source", seed, chain, rpc, "", 3);
  auto& w = source.ctx;
  w.installation_dir = base / "registry";
  if (!source.unlock()) {
    Check(false, "open the active source");
    return;
  }
  const auto scope = w.vault_scope();
  const auto original = w.installation_device->id;
  const std::string destination(32, '9');
  const auto request = make_handoff_request(seed, w.net, w.account, destination);
  auto stage = [&] {
    JSONRPCRequest req;
    RpcTrace trace{req};
    return stage_handoff(w, destination, request, std::nullopt);
  };
  auto retire = [&](const std::string& id) {
    JSONRPCRequest req;
    RpcTrace trace{req};
    return retire_handoff(w, seed, destination, request, id);
  };

  auto saved = stage();
  Check(refused([&] { redeliver_retired_handoff(w, seed, destination, saved.id); }, "HANDOFF_RETIREMENT_MISMATCH"),
        "staging alone cannot release activation authority");
  w.signer->freeze_conflicts({1}, {});
  Check(refused([&] { retire(saved.id); }, "HANDOFF_STAGE_STALE") && w.signer,
        "an intervening signing-state change refuses retirement and leaves the source active");
  saved = stage();
  auto interrupt = [&](const char* point) {
    set_crash_hook([&](const char* where) {
      if (std::string_view(where) == point)
        throw std::runtime_error("interrupted");
    });
    const auto rejected = refused([&] { retire(saved.id); }, "interrupted");
    clear_crash_hook();
    return rejected;
  };
  Check(interrupt("pre_rename") && !w.signer, "an ambiguous storage failure closes the in-memory signer");
  Check(refused([&] { redeliver_retired_handoff(w, seed, destination, saved.id); }, "HANDOFF_RETIREMENT_MISMATCH"),
        "no activation record is available before the retirement rename");
  if (!source.unlock()) {
    Check(false, "open the active source");
    return;
  }
  const auto fresh = stage();
  RetiredHandoff initial;
  saved = fresh;
  if (interrupt_commit) {
    Check(interrupt("post_rename") && !w.signer, "failure after rename cannot leave the original signing");
  } else {
    initial = retire(saved.id);
    Check(!w.signer && !w.km && initial.transfer.bytes == saved.bytes && !initial.authority.empty(),
          "retirement closes the source before delivering authority for the staged bytes");
  }
  Device restarted;
  restarted.reopen("restart", source.dir, chain, rpc, "");
  auto& cold = restarted.ctx;
  cold.account = scope.account;
  cold.installation_dir = w.installation_dir;
  std::string err;
  Check(!wallet_unlock(cold, PASS, err) && err.starts_with("HANDOFF_SOURCE_RETIRED") && !cold.signer,
        "the retired original cannot sign after restart");
  const auto other_keys = base / "other/keys";
  sfs::create_directories(other_keys);
  Check(refused(
            [&] {
              register_wallet_device(cold.installation_dir,
                                     other_keys,
                                     seed,
                                     cold.net,
                                     cold.account + 1,
                                     DeviceRegistration::Reclaim);
            },
            "HANDOFF_SOURCE_RETIRED"),
        "another account or sole-device reclaim cannot reopen a retired installation");
  const auto delivery = redeliver_retired_handoff(cold, seed, destination, saved.id);
  const auto again = redeliver_retired_handoff(cold, seed, destination, saved.id);
  Check(!cold.km && !cold.signer && delivery.source == original && delivery.destination == destination &&
            delivery.transfer.bytes == saved.bytes && delivery.authority == again.authority &&
            (interrupt_commit || initial.authority == again.authority),
        "a fresh locked context redelivers the identical package and authority");
  const auto seed_for = [&](const Path& path) {
    SecretSeed derived;
    if (specie_derive_seed(seed.data(), cold.account, path.change, path.index, derived.data()) != 1)
      throw std::runtime_error("account seed derivation failed");
    return derived.array();
  };
  const std::string third(32, '7'), wrong_id(64, '0');
  auto changed = delivery.authority;
  changed.back() ^= 1;
  Check(verify_handoff_authority(delivery.authority, scope, original, destination, saved.id, seed_for) &&
            !verify_handoff_authority(delivery.authority, scope, original, third, saved.id, seed_for) &&
            !verify_handoff_authority(delivery.authority, scope, original, destination, wrong_id, seed_for) &&
            !verify_handoff_authority(changed, scope, original, destination, saved.id, seed_for),
        "activation authority authenticates only the selected destination and package");
  Check(
      refused([&] { redeliver_retired_handoff(cold, seed, third, saved.id); }, "HANDOFF_RETIREMENT_MISMATCH") &&
          refused([&] { redeliver_retired_handoff(cold, seed, destination, wrong_id); }, "HANDOFF_RETIREMENT_MISMATCH"),
      "retry cannot retarget or substitute the transfer");
}

int main() {
  const auto base = sfs::temp_directory_path() / ("specie-source-retirement-" + std::to_string(::getpid()));
  Rpc rpc;
  check_move(base / "normal", rpc, false);
  check_move(base / "interrupted", rpc, true);
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
