// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that SubmitBlock reports a block whose parent body has not arrived as STORED, not CONNECTED.
// With headers-first sync a node can receive block B while its parent A has only a header. B's body
// is stored but parked: it is neither connected nor validated, so it must not refresh the stall timer.
// The test builds A->B on one node, feeds a second node A's header then B's body, and expects STORED.
// It then submits A's body and expects both to connect, with B as the active tip. It also checks the
// two conditions the getdata gate serves on (on the active chain, or BLOCK_VALID_SCRIPTS): a parked
// block meets neither until it validly connects. The gate itself is not driven here.

#include <node/node_context.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/validation.hpp>
#include <chainstate/pow.hpp>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <cstdio>
#include <filesystem>
#include <vector>

namespace sfs = std::filesystem;
using O = specie::chainstate::BlockSubmitOutcome;

// Grinds the nonce of a template block in place until its regtest PoW is valid.
static bool GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  if (!h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE))
    return false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      const auto ser = h.Serialize();
      std::copy(ser.begin(), ser.end(), blk.begin());
      return true;
    }
  }
  return false;
}

static int fails = 0;
static void Check(bool ok, const char* what) {
  if (!ok) {
    std::printf("  [FAIL] %s\n", what);
    fails = 1;
  } else
    std::printf("  [PASS] %s\n", what);
}

int main() {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  std::vector<uint8_t> a_bytes, b_bytes;
  {
    const sfs::path d1 = sfs::temp_directory_path() / "specie-m6-builder";
    sfs::remove_all(d1);
    auto n1 = specie::node::NodeContext::Create("regtest", d1);
    if (!n1->Startup()) {
      std::printf("FAILED: node1 startup\n");
      return 1;
    }
    auto a = n1->AssembleTemplateBlockBytes(owner);
    if (!a || !GrindTemplate(*a)) {
      std::printf("FAILED: build A\n");
      return 1;
    }
    a_bytes = *a;
    if (n1->SubmitBlock(a_bytes) != O::CONNECTED) {
      std::printf("FAILED: connect A on builder\n");
      return 1;
    }
    auto b = n1->AssembleTemplateBlockBytes(owner);
    if (!b || !GrindTemplate(*b)) {
      std::printf("FAILED: build B\n");
      return 1;
    }
    b_bytes = *b;
    sfs::remove_all(d1);
  }

  const sfs::path d2 = sfs::temp_directory_path() / "specie-m6-receiver";
  sfs::remove_all(d2);
  auto n2 = specie::node::NodeContext::Create("regtest", d2);
  if (!n2->Startup()) {
    std::printf("FAILED: node2 startup\n");
    return 1;
  }

  CBlockHeader ah;
  Check(ah.Deserialize(a_bytes.data(), CBlockHeader::HEADER_SIZE), "parse A header");
  {
    specie::validation::ValidationState vst;
    ::CBlockIndex* ai = WITH_LOCK(::cs_main, return n2->Chainstate().AcceptBlockHeader(ah, vst));
    Check(ai != nullptr, "A's header accepted (header-only: no body yet)");
  }

  CBlockHeader bh;
  Check(bh.Deserialize(b_bytes.data(), CBlockHeader::HEADER_SIZE), "parse B header");
  const uint256 b_hash = bh.GetHash();

  const O ob = n2->SubmitBlock(b_bytes);
  Check(ob == O::STORED, "B with a body-less parent is STORED, not CONNECTED (structural)");
  Check(n2->Height() == 0, "the parked block did NOT advance the tip");

  {
    LOCK(::cs_main);
    const ::CBlockIndex* bi = n2->Chainstate().LookupBlockIndex(b_hash);
    Check(bi != nullptr, "B's index exists (header known, body STORED)");
    const bool on_chain = bi && n2->Chainstate().ActiveChain().Contains(*bi);
    const bool scripts = bi && bi->IsValid(BLOCK_VALID_SCRIPTS);
    Check(!on_chain, "STORED B is NOT on the active chain");
    Check(!scripts, "STORED B has NOT reached BLOCK_VALID_SCRIPTS");
    Check(bi && (bi->nStatus & BLOCK_HAVE_DATA), "STORED B's body is on disk (BLOCK_HAVE_DATA)");
    Check(!(on_chain || scripts), "STORED B meets neither getdata-gate condition");
  }

  const O oa = n2->SubmitBlock(a_bytes);
  Check(oa == O::CONNECTED, "A connects once its body arrives");
  Check(n2->Height() == 2, "the deferred B connected too — the deferral lost nothing");
  Check(n2->BlockHashAtHeightHex(2) == b_hash.GetHex(), "the active tip at height 2 is B");
  Check(n2->BlockHashAtHeightHex(1) == ah.GetHash().GetHex(), "the block at height 1 is A");

  {
    LOCK(::cs_main);
    const ::CBlockIndex* bi = n2->Chainstate().LookupBlockIndex(b_hash);
    Check(bi != nullptr, "B's index exists after connect");
    const bool on_chain = bi && n2->Chainstate().ActiveChain().Contains(*bi);
    const bool scripts = bi && bi->IsValid(BLOCK_VALID_SCRIPTS);
    Check(on_chain, "connected B is on the active chain");
    Check(scripts, "connected B reached BLOCK_VALID_SCRIPTS");
    Check(on_chain || scripts, "connected B meets a getdata-gate condition (servable only after valid connection)");
  }

  sfs::remove_all(d2);
  if (fails) {
    std::printf("submitblock_deferred FAILED\n");
    return 1;
  }
  std::printf("submitblock_deferred OK: parent-body-missing block reported STORED, then connects on body arrival\n");
  return 0;
}
