// Copyright (c) 2026 The Specie developers
// Seed tool for the block-body fuzzers. The bridge-release fixture stores producer bodies (the
// format handed to the fold prover, src/node/producer_body.hpp), not the block bodies peers relay.
// This parses each producer body given on the command line and writes it to OUT_DIR re-encoded
// with SerializeBlockBody, after checking that the result parses back with DeserializeBlockBody.
// When the register, lock and release bodies are among them, it also writes K-scale bodies at the
// bridge-op ceiling and one past it (k32_*.bin), built by copying those ops with distinct salts,
// slots and nullifiers; some name one chain, others spread the ops over M chains, one of them after
// an ordinary spend. The fixture predates the current registration fee and the coinbase-funded
// release fee, so the K-scale bodies are brought to the current rules: the register tx pays
// REGISTRATION_FEE and the coinbase funds the release fees. Signatures are not re-made.
// Usage: fixture_bodies OUT_DIR PRODUCER_BODY_FILE...

#include <consensus/consensus_constants.h>
#include <consensus/ledger.hpp>
#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <iterator>
#include <map>
#include <string>
#include <vector>

namespace {

using specie::tx::BlockBody;

// A canonical word: limb 0 is tag (below p), the other limbs are kept.
void Retag(specie::tx::Word& w, uint32_t tag) {
  for (int k = 0; k < 4; ++k)
    w[k] = static_cast<uint8_t>((tag >> (8 * k)) & 0xFFu);
}

// Copies tx n times; copy i spends and creates distinct coins in distinct slots.
void AppendCopies(BlockBody& out, const specie::tx::SpecieTransaction& tx, uint32_t n, uint32_t tag_base) {
  for (uint32_t i = 0; i < n; ++i) {
    specie::tx::SpecieTransaction t = tx;
    for (auto& in : t.inputs) {
      Retag(in.salt, tag_base + i);
      in.index = tag_base + 2 * i;
    }
    for (auto& o : t.outputs) {
      Retag(o.salt, tag_base + 0x8000u + i);
      o.index = tag_base + 2 * i + 1;
    }
    out.txs.push_back(std::move(t));
  }
}

// Appends n copies of the release record r in batches of at most per_batch, each covered by a copy
// of witness w; copy i gets a distinct nullifier and slot, numbered from first.
void AppendReleases(BlockBody& out,
                    const specie::tx::BlockRelease& r,
                    const specie::tx::ReleaseWitness& w,
                    uint32_t n,
                    uint32_t per_batch,
                    uint32_t first = 0) {
  for (uint32_t i = 0; i < n; ++i) {
    specie::tx::BlockRelease c = r;
    Retag(c.nf, 0x100u + first + i);
    c.index = 0x4000u + first + i;
    out.releases.push_back(c);
  }
  for (uint32_t done = 0; done < n; done += per_batch) {
    specie::tx::ReleaseWitness b = w;
    b.b_cnt = std::min(per_batch, n - done);
    out.witnesses.push_back(b);
  }
}

// The fixture's chain id moved to chain number c, so one body can name several chains.
specie::tx::Word OnChain(specie::tx::Word cid, uint32_t c) {
  Retag(cid, 0x5000u + c);
  return cid;
}

// Appends, for each of the chains, `locks` lock copies and one batch of `releases` releases, all
// naming that chain (a batch covers one chain).
void AppendOnChains(BlockBody& out,
                    const specie::tx::SpecieTransaction& lock_tx,
                    const specie::tx::BlockRelease& r,
                    const specie::tx::ReleaseWitness& w,
                    uint32_t chains,
                    const std::vector<uint32_t>& locks,
                    const std::vector<uint32_t>& releases) {
  uint32_t first = 0;
  for (uint32_t c = 0; c < chains; ++c) {
    const size_t before = out.txs.size();
    AppendCopies(out, lock_tx, locks[c], 0x30000u + 0x400u * c);
    for (size_t t = before; t < out.txs.size(); ++t)
      out.txs[t].chain_id = OnChain(lock_tx.chain_id, c);
  }
  for (uint32_t c = 0; c < chains; ++c) {
    if (releases[c] == 0)
      continue;
    specie::tx::BlockRelease rc = r;
    rc.chain_id = OnChain(r.chain_id, c);
    AppendReleases(out, rc, w, releases[c], releases[c], first);
    first += releases[c];
  }
}

// Sets the coinbase to emission plus the security fees of the txs and the fees of the releases.
void FundCoinbase(BlockBody& bb, uint64_t height) {
  uint64_t fees = 0;
  for (const auto& t : bb.txs) {
    uint64_t sin = 0;
    for (const auto& i : t.inputs)
      sin += i.amount;
    fees += specie_core::sec_fee(height, sin);
  }
  for (const auto& r : bb.releases)
    fees += specie_core::release_fee(height, r.gross);
  bb.coinbase.resize(1);
  bb.coinbase[0].amount = specie_core::emission(height) + fees;
}

// The register tx with its change reduced so that it pays the current REGISTRATION_FEE.
specie::tx::SpecieTransaction CurrentRegister(specie::tx::SpecieTransaction t, uint64_t base_fee, uint64_t height) {
  uint64_t sin = 0, sout = 0;
  for (const auto& i : t.inputs)
    sin += i.amount;
  for (const auto& o : t.outputs)
    sout += o.amount;
  const uint64_t vsz = specie_core::vsize(t.version, t.inputs.size(), t.outputs.size());
  const uint64_t pay =
      specie_core::REGISTRATION_FEE + specie_core::realized_fee(base_fee, vsz) + specie_core::sec_fee(height, sin);
  t.outputs.back().amount += sin - sout - pay;
  return t;
}

// Writes bb; a body at or under the ceiling must parse back, one past it may be refused by the parser.
bool Write(const std::string& path, const BlockBody& bb, const char* what, bool must_parse) {
  const std::vector<uint8_t> wire = specie::tx::SerializeBlockBody(bb);
  BlockBody back;
  const bool parses = specie::tx::DeserializeBlockBody(wire, back);
  if (must_parse && !parses) {
    std::fprintf(stderr, "%s does not parse as a block body\n", what);
    return false;
  }
  std::ofstream o(path, std::ios::binary);
  o.write(reinterpret_cast<const char*>(wire.data()), static_cast<std::streamsize>(wire.size()));
  std::printf("  %s: %zu-byte block body, %zu tx, %zu release(s), %zu batch(es)%s\n",
              what,
              wire.size(),
              bb.txs.size(),
              bb.releases.size(),
              bb.witnesses.size(),
              parses ? "" : ", refused by the parser");
  return static_cast<bool>(o);
}

// Writes the K-scale bodies; heights and the base fee are those of the fixture (release height 7,
// base fee 2), which the seed prefixes in ci/block_validate_fuzz.sh repeat.
bool WriteKScale(const std::string& dir, const std::map<std::string, BlockBody>& in) {
  const auto reg = in.find("block1_register.bin"), lock = in.find("block2_lock.bin"),
             rel = in.find("block_release.bin");
  if (reg == in.end() || lock == in.end() || rel == in.end() || reg->second.txs.empty() || lock->second.txs.empty() ||
      rel->second.releases.empty() || rel->second.witnesses.empty())
    return true;
  constexpr uint64_t kHeight = 7, kBaseFee = 2;
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  const uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
  const auto& lock_tx = lock->second.txs[0];
  const auto& r0 = rel->second.releases[0];
  const auto& w0 = rel->second.witnesses[0];

  for (uint32_t n : {K, K + 1}) {
    BlockBody b;
    b.coinbase = lock->second.coinbase;
    AppendCopies(b, lock_tx, n, 0x10000u);
    FundCoinbase(b, kHeight);
    if (!Write(dir + "/k32_locks_" + std::to_string(n) + ".bin", b, ("k32_locks_" + std::to_string(n)).c_str(), n == K))
      return false;
  }
  for (uint32_t n : {K, K + 1}) {
    BlockBody b;
    AppendReleases(b, r0, w0, n, (n + M - 1) / M);
    FundCoinbase(b, kHeight);
    if (!Write(dir + "/k32_releases_" + std::to_string(n) + ".bin",
               b,
               ("k32_releases_" + std::to_string(n)).c_str(),
               n == K))
      return false;
  }
  {
    // One batch past MAX_RELEASE_BATCHES with the release count unchanged: the serializer refuses to
    // write it, so the last witness record is split in two on the wire. A record is b_cnt, the proof
    // and vk with u32 length prefixes, and the params; the witness records end the body.
    BlockBody b;
    AppendReleases(b, r0, w0, K, K / M);
    FundCoinbase(b, kHeight);
    std::vector<uint8_t> wire = specie::tx::SerializeBlockBody(b);
    const std::size_t rec = 4 + 4 + w0.proof.size() + 4 + w0.vk.size() + w0.params.size() * sizeof(specie::tx::Word);
    const std::size_t last = wire.size() - rec, count_at = wire.size() - M * rec - 4;
    const uint32_t half = K / M / 2;
    std::vector<uint8_t> tail(wire.begin() + static_cast<std::ptrdiff_t>(last), wire.end());
    for (int k = 0; k < 4; ++k) {
      tail[k] = static_cast<uint8_t>((half >> (8 * k)) & 0xFFu);
      wire[last + k] = tail[k];
      wire[count_at + k] = static_cast<uint8_t>(((M + 1) >> (8 * k)) & 0xFFu);
    }
    wire.insert(wire.end(), tail.begin(), tail.end());
    BlockBody back;
    if (specie::tx::DeserializeBlockBody(wire, back)) {
      std::fprintf(stderr, "a body with %u batches parsed\n", M + 1);
      return false;
    }
    std::ofstream o(dir + "/k32_batches_" + std::to_string(M + 1) + ".bin", std::ios::binary);
    o.write(reinterpret_cast<const char*>(wire.data()), static_cast<std::streamsize>(wire.size()));
    std::printf("  k32_batches_%u: %zu-byte block body, %u release(s), %u batch(es), refused by the parser\n",
                M + 1,
                wire.size(),
                K,
                M + 1);
    if (!o)
      return false;
  }
  // The same ops spread over M chains, one batch per chain: 2 locks and 6 releases per chain (K),
  // and one lock more on the last chain (K+1).
  for (uint32_t n : {K, K + 1}) {
    BlockBody b;
    b.coinbase = lock->second.coinbase;
    std::vector<uint32_t> locks(M, 2), releases(M, (K - 2 * M) / M);
    locks.back() += n - K;
    AppendOnChains(b, lock_tx, r0, w0, M, locks, releases);
    FundCoinbase(b, kHeight);
    if (!Write(dir + "/k32_multichain_" + std::to_string(n) + ".bin",
               b,
               ("k32_multichain_" + std::to_string(n)).c_str(),
               n == K))
      return false;
  }
  // An ordinary spend first, then the bridge ops over M chains: 4 locks and 4 releases per chain (K),
  // one lock more on the last chain (K+1).
  const auto spend = in.find("block_spend.bin");
  if (spend != in.end() && !spend->second.txs.empty()) {
    for (uint32_t n : {K, K + 1}) {
      BlockBody b;
      b.coinbase = lock->second.coinbase;
      b.txs.push_back(spend->second.txs[0]);
      std::vector<uint32_t> locks(M, K / M / 2), releases(M, K / M / 2);
      locks.back() += n - K;
      AppendOnChains(b, lock_tx, r0, w0, M, locks, releases);
      FundCoinbase(b, kHeight);
      if (!Write(dir + "/k32_ordinary_first_" + std::to_string(n) + ".bin",
                 b,
                 ("k32_ordinary_first_" + std::to_string(n)).c_str(),
                 n == K))
        return false;
    }
  }
  for (uint32_t n : {K, K + 1}) {
    BlockBody b;
    b.txs.push_back(CurrentRegister(reg->second.txs[0], kBaseFee, kHeight));
    const uint32_t locks = (n - 1) / 2, releases = n - 1 - locks;
    AppendCopies(b, lock_tx, locks, 0x20000u);
    AppendReleases(b, r0, w0, releases, (releases + M - 1) / M);
    FundCoinbase(b, kHeight);
    if (!Write(dir + "/k32_mixed_" + std::to_string(n) + ".bin", b, ("k32_mixed_" + std::to_string(n)).c_str(), n == K))
      return false;
  }
  return true;
}

}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: %s OUT_DIR PRODUCER_BODY_FILE...\n", argv[0]);
    return 2;
  }
  const std::string dir = argv[1];
  std::map<std::string, specie::tx::BlockBody> parsed;
  for (int a = 2; a < argc; ++a) {
    std::ifstream f(argv[a], std::ios::binary);
    const std::vector<uint8_t> raw((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    specie::tx::BlockBody bb;
    if (!specie::node::DeserializeProducerBody(raw, bb)) {
      std::fprintf(stderr, "%s is not a producer body\n", argv[a]);
      return 1;
    }
    const std::vector<uint8_t> wire = specie::tx::SerializeBlockBody(bb);
    specie::tx::BlockBody back;
    if (!specie::tx::DeserializeBlockBody(wire, back) || specie::tx::SerializeBlockBody(back) != wire) {
      std::fprintf(stderr, "%s does not round-trip as a block body\n", argv[a]);
      return 1;
    }
    const std::string base = std::string(argv[a]).substr(std::string(argv[a]).find_last_of('/') + 1);
    std::ofstream o(dir + "/" + base, std::ios::binary);
    o.write(reinterpret_cast<const char*>(wire.data()), static_cast<std::streamsize>(wire.size()));
    if (!o) {
      std::fprintf(stderr, "cannot write %s/%s\n", dir.c_str(), base.c_str());
      return 1;
    }
    std::printf("  %s: %zu-byte block body, %zu tx, %zu release(s), %zu batch(es)\n",
                base.c_str(),
                wire.size(),
                bb.txs.size(),
                bb.releases.size(),
                bb.witnesses.size());
    parsed.emplace(base, std::move(bb));
  }
  return WriteKScale(dir, parsed) ? 0 : 1;
}
