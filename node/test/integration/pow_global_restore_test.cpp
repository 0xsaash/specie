// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// pow_global_restore_test: HasValidProofOfWork tracks the live peer stack and is restored on teardown.
//
// HasValidProofOfWork() takes no manager argument; it reads process-global handles that the shim
// ChainstateManager constructor publishes. With overlapping in-process stacks the constructor saves
// the prior handles and the destructor restores them, so tearing down an inner stack hands the
// verdict back to the outer one.
// The test runs two regtest nodes with opposite verdicts (A skips PoW, B enforces it), stacks B
// inside A's lifetime, and checks the verdict follows the top of the stack. Two headers are used: one
// that fails PoW and one ground (independently of the code under test) to meet the regtest target.
// B must reject the first and accept the second, so its verdict comes from a real check against live
// params. After B is destroyed it must be A's again. With every stack gone even the valid header must
// be refused: that is only true when both the manager and the params handle are cleared, since
// leftover params would still accept it.

#include <node/node_context.hpp>
#include <node/peer_stack.hpp>

#include <validation.h>
#include <chainstate_manager.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/validation.hpp>
#include <kernel/cs_main.h>
#include <primitives/block.h>
#include <consensus/params.h>
#include <sync.h>

#include <cstdio>
#include <filesystem>
#include <vector>

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  namespace fs = std::filesystem;

  const fs::path dirA = fs::temp_directory_path() / "specie_powrestore_A";
  const fs::path dirB = fs::temp_directory_path() / "specie_powrestore_B";
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  auto A = specie::node::NodeContext::Create("regtest", dirA);
  auto B = specie::node::NodeContext::Create("regtest", dirB);
  if (!A || !A->Startup() || !B || !B->Startup()) {
    std::fprintf(stderr, "FAIL: NodeContext startup\n");
    return 1;
  }

  {
    LOCK(::cs_main);
    A->Chainstate().TestSetSkipPoWChecks(true);
    B->Chainstate().TestSetSkipPoWChecks(false);
  }

  CBlockHeader h;
  std::vector<CBlockHeader> hv{h};
  const Consensus::Params ignored{};

  // A header meeting the regtest target, found with the chainstate's own PoW check (not the shim).
  std::vector<CBlockHeader> good{B->Chainstate().GetParams().GenesisBlock()};
  good[0].nTime += 1;
  good[0].nNonce = 0;
  bool found = false;
  for (int i = 0; i < 4096 && !found; ++i) {
    good[0].nNonce = static_cast<uint32_t>(i);
    found = specie::validation::CheckHeadersPoW(good, B->Chainstate().GetParams());
  }
  if (!found || specie::validation::CheckHeadersPoW(hv, B->Chainstate().GetParams())) {
    std::fprintf(stderr, "FAIL: could not stage one passing and one failing header\n");
    return 1;
  }

  int rc = 0;
  auto check = [&](const char* when, bool expect, const std::vector<CBlockHeader>& hdrs) {
    const bool got = HasValidProofOfWork(hdrs, ignored);
    if (got != expect) {
      std::fprintf(stderr, "FAIL: %s: HasValidProofOfWork=%d, expected=%d\n", when, got, expect);
      rc = 1;
    } else {
      std::printf("  ok: %-40s -> %d\n", when, got);
    }
  };

  check("no stack yet: valid header refused", false, good);
  {
    specie::node::PeerStack sA(*A);
    check("A on top (skip=true)", true, hv);
    {
      specie::node::PeerStack sB(*B);
      check("B stacked on top (skip=false): bad PoW", false, hv);
      check("B stacked on top (skip=false): good PoW", true, good);
    }
    // Without the restore the globals still point at B and this returns false.
    check("A on top again after B torn down", true, hv);
  }

  check("no stack live (globals cleared): bad PoW", false, hv);
  check("no stack live (globals cleared): good PoW", false, good);

  fs::remove_all(dirA);
  fs::remove_all(dirB);
  if (rc == 0)
    std::printf("pow_global_restore_test OK: HasValidProofOfWork tracks the live stack and is restored on teardown\n");
  return rc;
}
