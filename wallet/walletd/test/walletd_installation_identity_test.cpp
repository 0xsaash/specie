// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "bbox_harness.hpp"
#include "installation.hpp"
#include "specie/wallet/bip39.h"
#include <future>
#include <latch>
#include <sys/wait.h>

int main() {
  const auto base = sfs::temp_directory_path() / ("wallet-installation-" + std::to_string(getpid()));
  sfs::create_directories(base);
  const auto installation = base / "installation";
  const std::string phrase =
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
  const auto seed = bip39_to_seed(phrase);
  FakeChain chain;
  Rpc rpc;
  Device original;
  original.setup("original", base / "original", seed, chain, rpc, "");
  original.ctx.installation_dir = installation;
  if (!original.unlock())
    return 1;
  const auto original_id = original.ctx.device_id;
  original.restart();
  Check(original.ctx.device_id == original_id && original.own_records(0) == 1,
        "the original keeps its grants on restart");

  Device second;
  second.setup("second network", base / "other", seed, chain, rpc, "");
  second.ctx.installation_dir = installation;
  second.ctx.net = Network::Testnet;
  second.ctx.account = 7;
  std::string error;
  Check(!specie::walletd::wallet_unlock(second.ctx, PASS, error) && !second.ctx.signer &&
            error.find("SEED_NETWORK_MISMATCH") != std::string::npos && !sfs::exists(second.dir / "keys" / "keychain"),
        "another datadir and account cannot open the same seed on a second network");
  std::vector<uint8_t> before, after;
  read_file(second.ctx.seed_path, before);
  Check(!specie::walletd::restore_from_mnemonic(second.ctx, phrase, PASS, error, true, true) &&
            error.find("SEED_NETWORK_MISMATCH") != std::string::npos && read_file(second.ctx.seed_path, after) &&
            before == after,
        "overwrite and sole-device confirmation cannot bypass the reservation or replace the sealed seed");

  second.ctx.net = Network::Regtest;
  Check(!specie::walletd::wallet_unlock(second.ctx, PASS, error) && !second.ctx.signer &&
            error.find("DEVICE_ENROLMENT_REQUIRED") != std::string::npos,
        "an empty second directory on the same installation cannot self-enrol another whole-tree signer");

  original.lock();
  const auto copy = base / "copy";
  sfs::copy(original.dir, copy, sfs::copy_options::recursive);
  Device clone;
  clone.reopen("copy", copy, chain, rpc, "");
  clone.ctx.installation_dir = installation;
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("DEVICE_ENROLMENT_REQUIRED") != std::string::npos,
        "a complete same-host copy is refused");
  const auto new_id = clone.ctx.device_id;
  Check(new_id != original_id && new_id.size() == 32 && error.find(new_id) != std::string::npos,
        "the refusal supplies the new enrolment ID");
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && error.find(new_id) != std::string::npos,
        "retrying a pending enrolment reports the same new ID");
  if (!original.unlock())
    return 1;
  std::vector<uint8_t> prior_vault;
  Check(read_file(clone.ctx.vault_path, prior_vault), "read the pre-grant backup");
  const auto grants = specie::walletd::enroll_device(original.ctx, new_id, 2048);
  sfs::copy_file(original.ctx.vault_path, clone.ctx.vault_path, sfs::copy_options::overwrite_existing);
  if (!clone.unlock())
    return 1;
  Check(clone.ctx.device_id == new_id && grants.size() == 2, "the grant admits the new identity");
  for (const auto& grant : grants) {
    const auto br = grant.grantee.change;
    Check(clone.ctx.signer->next_leaf_for(br, 0) == grant.grantee.range.lo &&
              original.ctx.signer->next_leaf_for(br, 0) < grant.grantee.range.lo,
          "each signer selects within its own disjoint range");
  }
  clone.lock();
  atomic_write(clone.ctx.vault_path, prior_vault);
  if (!clone.unlock())
    return 1;
  Check(clone.ctx.device_id == new_id, "the enrolled copy keeps its grants across restart with a pre-grant vault");
  clone.lock();
  clone.ctx.installation_dir = base / "other-installation";
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("DEVICE_ENROLMENT_REQUIRED") != std::string::npos && clone.ctx.device_id != new_id,
        "a copy on another installation is refused even at the same path");
  atomic_write((clone.dir / "keys" / "device.ticket").string(), {0});
  Check(!specie::walletd::wallet_unlock(clone.ctx, PASS, error) && !clone.ctx.signer &&
            error.find("unauthenticated") != std::string::npos,
        "a damaged registration is refused");

  // Both CLI signing paths must consult the same registry as RPC unlock/import.
  const auto cli_seed = bip39_to_seed(phrase, "cli fixture");
  specie::walletd::reserve_wallet_network(installation, cli_seed, Network::Testnet);
  const auto seed_arg = "--seed-hex=" + hex(std::vector<uint8_t>(cli_seed.begin(), cli_seed.end()));
  for (const bool sealed : {false, true}) {
    const auto dir = base / (sealed ? "cli-sealed" : "cli-raw");
    const auto arg = "--datadir=" + dir.string();
    const auto log = base / "cli.log";
    const auto pid = fork();
    if (pid < 0)
      return 1;
    if (pid == 0) {
      alarm(15);
      setenv("SPECIE_FIXTURE_INSTALLATION", installation.c_str(), 1);
      if (!std::freopen(log.c_str(), "w", stdout) || dup2(fileno(stdout), STDERR_FILENO) < 0)
        _exit(126);
      execl(SPECIE_WALLETD_BIN,
            SPECIE_WALLETD_BIN,
            arg.c_str(),
            "--chain=regtest",
            seed_arg.c_str(),
            sealed ? "--passphrase=test-only" : nullptr,
            static_cast<char*>(nullptr));
      _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0)
      if (errno != EINTR)
        return 1;
    std::vector<uint8_t> log_bytes;
    Check(WIFEXITED(status) && WEXITSTATUS(status) == 1 && read_file(log.string(), log_bytes) &&
              std::string(log_bytes.begin(), log_bytes.end()).find("SEED_NETWORK_MISMATCH") != std::string::npos &&
              !sfs::exists(dir / "keys" / "keychain") && !sfs::exists(dir / "seed.enc"),
          "daemon boot refuses the other network before generating a signing tree or sealing a seed");
  }

  std::latch ready(2);
  auto race = [&](Network net) {
    ready.arrive_and_wait();
    try {
      specie::walletd::reserve_wallet_network(base / "race", seed, net);
      return true;
    } catch (const std::runtime_error& e) {
      if (std::string(e.what()).find("SEED_NETWORK_MISMATCH") == std::string::npos)
        throw;
      return false;
    }
  };
  auto one = std::async(std::launch::async, race, Network::Mainnet);
  auto two = std::async(std::launch::async, race, Network::Regtest);
  Check(one.get() != two.get(), "concurrent first claims admit exactly one network");
  original.lock();
  sfs::remove_all(base);
  return g_fail ? 1 : 0;
}
