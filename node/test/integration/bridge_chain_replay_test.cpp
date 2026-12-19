// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_chain_replay_test: the shipping node replays the canonical bridge chain.
//
// formal/kat/chain132_release_vectors.json is the 133-block mainnet-parameter chain whose
// block 130 registers a chain (rule:bridgeregister), block 131 locks into it and block 132
// releases from it with a real wrapped burn proof (rule:bridgein, def:release). The Lean RefChain
// lanes check the same bytes against the model. This test feeds them, unchanged, to an
// in-process NodeContext on mainnet parameters. The fixture chain starts from a fixture genesis:
// the mainnet genesis header with a different payload root, which the spec leaves to the network
// definition. The test substitutes that one field and keeps every other mainnet parameter:
//
//   1. Every block connects, its id is the vector's id, and the bytes the producer adapter hands
//      the prover (header then producer body, def:bodygrammar) equal the vector's bytes.
//   2. After each bridge block the node's registry, reserve, bridge root and released coin equal
//      the values the vector records for it.
//   3. The release is checked at connect by the production release verifier. A recording wrapper
//      captures the trust inputs it was given: the registered release key commitment, burn
//      contract and anchor. Controls rerun the same call with one proof byte flipped and with the
//      registered key commitment changed; both must be refused.
//
// The node runs with rule:aggproof enforcement off, a test-only setting that mainnet startup
// refuses, so the run shows native acceptance only. No aggregate is folded: the fold pins no
// mainnet genesis yet and refuses every mainnet chain at its base step.
// SPECIE_CHAIN_VECTORS overrides the vector path.

#include <chain.h>
#include <chainstate/chainparams.hpp>
#include <sync.h>
#include <consensus/consensus_constants.h>
#include <consensus/registry_tree.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <node/node_context.hpp>
#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <span>
#include <sstream>
#include <string>
#include <univalue.h>
#include <vector>

namespace sfs = std::filesystem;
using Bytes = std::vector<uint8_t>;
using specie::consensus::fold::ReleaseVerifier;

namespace {

constexpr int kRegisterHeight = 130;
constexpr int kLockHeight = 131;
constexpr int kReleaseHeight = 132;

int g_fail = 0;
void Check(bool c, const std::string& what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what.c_str());
  std::fflush(stdout);
  if (!c)
    ++g_fail;
}

Bytes Unhex(const std::string& s) {
  Bytes out(s.size() / 2);
  for (size_t i = 0; i < out.size(); ++i)
    out[i] = static_cast<uint8_t>(std::stoi(s.substr(2 * i, 2), nullptr, 16));
  return out;
}

std::string Hex(std::span<const uint8_t> b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s.push_back(d[x >> 4]);
    s.push_back(d[x & 15]);
  }
  return s;
}

void PutLE(Bytes& b, uint64_t v, int n) {
  for (int i = 0; i < n; ++i)
    b.push_back(static_cast<uint8_t>(v >> (8 * i)));
}

void PutHex(Bytes& b, const UniValue& v, size_t len) {
  const Bytes x = Unhex(v.get_str());
  if (x.size() != len)
    throw std::runtime_error("header field has the wrong width");
  b.insert(b.end(), x.begin(), x.end());
}

// A 48-byte Word from the vector's twelve u32 limbs, little-endian, as the node stores it.
specie::tx::Word WordOf(const UniValue& limbs) {
  specie::tx::Word w{};
  if (limbs.size() != 12)
    throw std::runtime_error("a Word needs twelve limbs");
  for (size_t i = 0; i < 12; ++i) {
    const uint64_t x = limbs[i].getInt<uint64_t>();
    for (int k = 0; k < 4; ++k)
      w[i * 4 + k] = static_cast<uint8_t>(x >> (8 * k));
  }
  return w;
}

// The 292-byte header in serialization order (def:header).
Bytes HeaderBytes(const UniValue& h) {
  Bytes b;
  PutLE(b, h["n_version"].getInt<uint32_t>(), 4);
  PutHex(b, h["hash_prev"], 32);
  PutHex(b, h["payload_root"], 32);
  PutLE(b, h["n_time"].getInt<uint32_t>(), 4);
  PutLE(b, h["n_bits"].getInt<uint32_t>(), 4);
  PutLE(b, h["n_nonce"].getInt<uint32_t>(), 4);
  PutHex(b, h["state_root"], 48);
  PutLE(b, h["rules_version"].getInt<uint32_t>(), 4);
  PutLE(b, h["extra_nonce"].getInt<uint64_t>(), 8);
  PutHex(b, h["ring_root"], 48);
  PutHex(b, h["execution_root"], 48);
  PutHex(b, h["bridge_root"], 48);
  PutLE(b, h["base_fee"].getInt<uint64_t>(), 8);
  return b;
}

// The node's display form of a raw 32-byte id (byte-reversed).
std::string DisplayId(const std::string& raw_hex) {
  Bytes r = Unhex(raw_hex);
  std::reverse(r.begin(), r.end());
  return Hex(r);
}

void PutCompactSize(Bytes& b, uint64_t n) {
  if (n < 0xFD) {
    b.push_back(static_cast<uint8_t>(n));
  } else if (n <= 0xFFFF) {
    b.push_back(0xFD);
    PutLE(b, n, 2);
  } else if (n <= 0xFFFFFFFF) {
    b.push_back(0xFE);
    PutLE(b, n, 4);
  } else {
    b.push_back(0xFF);
    PutLE(b, n, 8);
  }
}

// One call to the release verifier, with every input copied.
struct ReleaseCall {
  uint64_t height{0};
  Bytes releases, proof, vk, params, vk_commit, burn_contract, anchor;
  int32_t rc{0};
};

// Delegates to the production verifier and records each call, so the test can show the connect path
// verified this release and name the trust inputs it used.
struct RecordingReleaseVerifier final : ReleaseVerifier {
  std::unique_ptr<ReleaseVerifier> inner;
  std::vector<ReleaseCall> calls;
  int32_t VerifyBatch(uint32_t network_id,
                      uint64_t height,
                      std::span<const uint8_t> releases_bytes,
                      std::span<const uint8_t> proof,
                      std::span<const uint8_t> vk,
                      std::span<const uint8_t> param_words,
                      std::span<const uint8_t> reg_vk_commit,
                      std::span<const uint8_t> reg_burn_contract,
                      std::span<const uint8_t> reg_anchor) override {
    ReleaseCall c;
    c.height = height;
    c.releases.assign(releases_bytes.begin(), releases_bytes.end());
    c.proof.assign(proof.begin(), proof.end());
    c.vk.assign(vk.begin(), vk.end());
    c.params.assign(param_words.begin(), param_words.end());
    c.vk_commit.assign(reg_vk_commit.begin(), reg_vk_commit.end());
    c.burn_contract.assign(reg_burn_contract.begin(), reg_burn_contract.end());
    c.anchor.assign(reg_anchor.begin(), reg_anchor.end());
    c.rc = inner->VerifyBatch(network_id,
                              height,
                              releases_bytes,
                              proof,
                              vk,
                              param_words,
                              reg_vk_commit,
                              reg_burn_contract,
                              reg_anchor);
    calls.push_back(c);
    return c.rc;
  }
  int32_t Replay(const ReleaseCall& c) {
    return inner
        ->VerifyBatch(3u, c.height, c.releases, c.proof, c.vk, c.params, c.vk_commit, c.burn_contract, c.anchor);
  }
};

// Mainnet parameters whose genesis carries the fixture's payload root; nothing else changes.
struct FixtureGenesisMainParams final : specie::chainstate::CMainParams {
  explicit FixtureGenesisMainParams(const Bytes& payload_root) {
    std::memcpy(genesis.payloadRoot.begin(), payload_root.data(), 32);
    consensus.hashGenesisBlock = genesis.GetHash();
  }
};

bool SameWord(std::span<const uint8_t> got, const specie::tx::Word& want) {
  return got.size() == want.size() && std::memcmp(got.data(), want.data(), want.size()) == 0;
}

specie_core::W12 LimbsOf(const UniValue& limbs) {
  specie_core::W12 w{};
  for (size_t i = 0; i < 12; ++i)
    w[i] = limbs[i].getInt<uint32_t>();
  return w;
}

specie::tx::Word WordOfLimbs(const specie_core::W12& w) {
  specie::tx::Word out{};
  for (size_t i = 0; i < 12; ++i)
    for (int k = 0; k < 4; ++k)
      out[i * 4 + k] = static_cast<uint8_t>(w[i] >> (8 * k));
  return out;
}

// The header's bridge root (def:bridgeroot) hashes the registry root, the nullifier root and the
// block's bridge-op digest. The node's state root uses an empty digest. Both are recomputed here
// with the node's hash from the roots the vector records, so a node registry or nullifier tree
// that differed from the vector's would fail the first check.
void CheckBridgeRoot(specie::node::NodeContext& node, const UniValue& rec, const char* nul_key, const char* what) {
  const auto reg = LimbsOf(rec["registry_root_after"]);
  const auto nul = LimbsOf(rec[nul_key]);
  Check(node.BridgeRoot() == WordOfLimbs(specie_core::bridge_root(reg, nul, specie_core::W12{})),
        std::string(what) + ": the node's registry and nullifier roots are the vector's");
  Check(WordOfLimbs(specie_core::bridge_root(reg, nul, LimbsOf(rec["bridge_op_digest"]))) ==
            WordOf(rec["bridge_root_after"]),
        std::string(what) + ": with the block's op digest they give the header's bridge root");
}

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("bridge_chain_replay: canonical register/lock/release chain through the mainnet node\n");

  const char* env_path = std::getenv("SPECIE_CHAIN_VECTORS");
  const std::string path = env_path ? env_path : SPECIE_SOURCE_DIR "/formal/kat/chain132_release_vectors.json";
  std::ifstream in(path);
  if (!in) {
    std::printf("FAILED: cannot read %s\n", path.c_str());
    return 1;
  }
  std::stringstream ss;
  ss << in.rdbuf();
  UniValue v;
  if (!v.read(ss.str())) {
    std::printf("FAILED: %s is not JSON\n", path.c_str());
    return 1;
  }
  Check(!v["smoke"].get_bool(), "the vector was mined at the real target, not a smoke target");
  Check(v["tip_height"].getInt<int>() == kReleaseHeight, "the vector's tip is the release block");
  const UniValue& headers = v["headers"];
  const UniValue& bodies = v["bodies"];
  const UniValue& reg = v["register"];
  const UniValue& lock = v["lock"];
  const UniValue& rel = v["release"];

  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-chain-replay";
  sfs::remove_all(dir);
  const Bytes genesis_payload = Unhex(headers[0]["payload_root"].get_str());
  const FixtureGenesisMainParams params(genesis_payload);
  {
    // Bytes 36..68 of the 292-byte header are the payload root (def:header).
    const auto main_hdr = specie::chainstate::ChainParams::CreateMainNet()->GenesisBlock().Serialize();
    const auto fix_hdr = params.GenesisBlock().Serialize();
    Check(main_hdr.size() == fix_hdr.size() && std::memcmp(main_hdr.data(), fix_hdr.data(), 36) == 0 &&
              std::memcmp(main_hdr.data() + 36, fix_hdr.data() + 36, 32) != 0 &&
              std::memcmp(main_hdr.data() + 68, fix_hdr.data() + 68, main_hdr.size() - 68) == 0,
          "the fixture genesis differs from the mainnet genesis in the payload root only");
  }
  auto node = std::make_unique<specie::node::NodeContext>(params, dir);
  // A value-bearing network refuses to start without a release verifier, so it goes in first.
  std::string fri_err;
  Check(specie::consensus::fold::SelectAndAssertReleaseFriMode(0, fri_err), "release verifier on production FRI");
  auto recorder = std::make_unique<RecordingReleaseVerifier>();
  recorder->inner = specie::consensus::fold::MakeFoldReleaseVerifier();
  RecordingReleaseVerifier* rec = recorder.get();
  node->SetOwnedReleaseVerifier(std::move(recorder));
  if (!node->Startup()) {
    std::printf("FAILED: node startup\n");
    return 1;
  }
  Check(node->RingDepth() == 7, "mainnet parameters: ring depth 7");
  Check(node->BlockHashAtHeightHex(0) == DisplayId(headers[0]["id"].get_str()),
        "the node's genesis is the vector's genesis");

  node->SetAggproofEnforce(false);
  if (g_fail)
    return 1;

  const int agg_lag = static_cast<int>(specie::consensus::AGG_LAG);
  for (int h = 1; h <= kReleaseHeight; ++h) {
    const UniValue& hdr = headers[h];
    const Bytes header = HeaderBytes(hdr);
    const Bytes canonical = Unhex(bodies[h].get_str());
    const std::string at = "height " + std::to_string(h);

    specie::tx::BlockBody bb;
    if (!specie::node::DeserializeProducerBody(canonical, bb) || specie::node::SerializeProducerBody(bb) != canonical) {
      Check(false, at + ": the node parses the canonical body and re-serializes it byte for byte");
      break;
    }
    Bytes raw = header;
    const Bytes node_body = specie::tx::SerializeBlockBody(bb);
    PutCompactSize(raw, node_body.size());
    raw.insert(raw.end(), node_body.begin(), node_body.end());

    const size_t calls_before = rec->calls.size();
    const auto outcome = node->SubmitBlock(raw);
    const bool connected = outcome == specie::chainstate::BlockSubmitOutcome::CONNECTED && node->Height() == h;
    if (!connected || h >= kRegisterHeight || h == 1 || h == agg_lag + 1) {
      Check(connected,
            at + ": the node connects the canonical block (outcome " + std::to_string(static_cast<int>(outcome)) + ")");
    }
    if (!connected)
      break;
    const std::string id = DisplayId(hdr["id"].get_str());
    if (node->BlockHashAtHeightHex(h) != id) {
      Check(false, at + ": the connected block's id is the vector's id");
      break;
    }
    Bytes wire;
    const uint256 hash = uint256::FromHex(id).value_or(uint256{});
    Bytes want = header;
    want.insert(want.end(), canonical.begin(), canonical.end());
    if (!node->BlockWireByHash(hash, wire) || wire != want) {
      Check(false, at + ": the producer adapter's block wire is the vector's header and body");
      break;
    }
    if (h < kReleaseHeight && rec->calls.size() != calls_before) {
      Check(false, at + ": no release verification before the release block");
      break;
    }

    if (h == kRegisterHeight) {
      specie::tx::Word vk_commit{}, burn{}, anchor{};
      const auto cid = WordOf(reg["chain_id"]);
      Check(node->GetBridgeRegistration(cid, vk_commit, burn, anchor), "register: the chain is registered");
      Check(vk_commit == WordOf(reg["release_vk_commit"]), "register: registered release key commitment");
      Check(burn == WordOf(reg["burn_contract"]), "register: registered burn contract");
      Check(anchor == WordOf(reg["anchor_genesis"]), "register: registered anchor");
      Check(node->BridgeBalanceForTest(cid) == 0, "register: the reserve starts empty");
      CheckBridgeRoot(*node, reg, "nullifier_root", "register");
    } else if (h == kLockHeight) {
      const auto cid = WordOf(lock["chain_id"]);
      Check(node->BridgeBalanceForTest(cid) == lock["reserve_after"].getInt<uint64_t>(),
            "lock: the reserve is credited by a_lock");
      CheckBridgeRoot(*node, lock, "nullifier_root", "lock");
    } else if (h == kReleaseHeight) {
      const auto cid = WordOf(rel["chain_id"]);
      Check(node->BridgeBalanceForTest(cid) == rel["reserve_after"].getInt<uint64_t>(),
            "release: the reserve is debited by the gross amount");
      CheckBridgeRoot(*node, rel, "nullifier_root_after", "release");
      const auto coin = WordOf(rel["coin"]);
      Check(node->CoinIsLive(coin.data()) == 1, "release: the released coin is live");
      Check(rec->calls.size() == calls_before + 1, "release: the connect path called the release verifier once");
    }
    if (h % 16 == 0)
      std::printf("  .. height %d connected\n", h);
  }
  if (g_fail)
    return 1;

  std::printf("  trust inputs of the release check\n");
  const ReleaseCall& c = rec->calls.back();
  Check(c.rc == 0, "the production release verifier accepted the release");
  Check(c.height == kReleaseHeight, "it verified at the release height");
  Check(SameWord(c.vk_commit, WordOf(reg["release_vk_commit"])),
        "the registered release key commitment from block 130 was the root of trust");
  Check(SameWord(c.burn_contract, WordOf(reg["burn_contract"])), "the registered burn contract was bound");
  Check(SameWord(c.anchor, WordOf(reg["anchor_genesis"])), "the registered anchor was bound");
  Check(c.proof.size() == rel["witness_proof_bytes"].getInt<size_t>(), "the proof is the vector's proof");
  Check(c.vk.size() == rel["witness_vk_bytes"].getInt<size_t>(), "the key is the vector's key");
  std::printf("    vk_commit %s\n    burn      %s\n    anchor    %s\n    proof %zu B, key %zu B\n",
              Hex(c.vk_commit).c_str(),
              Hex(c.burn_contract).c_str(),
              Hex(c.anchor).c_str(),
              c.proof.size(),
              c.vk.size());

  ReleaseCall flipped = c;
  flipped.proof[flipped.proof.size() / 2] ^= 0x01;
  const int32_t rc_proof = rec->Replay(flipped);
  Check(rc_proof > 0, "control: one flipped proof byte is refused (rc " + std::to_string(rc_proof) + ")");
  ReleaseCall rekeyed = c;
  rekeyed.vk_commit[0] ^= 0x01;
  const int32_t rc_key = rec->Replay(rekeyed);
  Check(rc_key > 0, "control: a different registered key commitment is refused (rc " + std::to_string(rc_key) + ")");
  Check(rec->Replay(c) == 0, "control: the unchanged call is still accepted");

  std::printf("  register@%d lock@%d release@%d; tip=%d\n",
              kRegisterHeight,
              kLockHeight,
              kReleaseHeight,
              node->Height());
  std::printf("%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
