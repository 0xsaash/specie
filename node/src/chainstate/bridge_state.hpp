// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BridgeState: the node's durable bridge registry and nullifier engines, and the source of the
// header's bridgeRoot.
//
// It owns the vendored registry and nullifier trees, makes them durable in a snapshot file, and
// applies
// a block's bridge ops: registration adds a registry leaf, lock credits a reserve, release debits the
// gross amount and adds a nullifier. bridgeRoot is derived from both roots and the header commits the
// post-block value. The root is checked at connect, not at receipt, because deriving it needs the
// parent's bridge state. Rollback uses Mark/RevertTo within a block and per-block snapshots across
// connect/disconnect. See def:execroot for the execution order.
#ifndef SPECIE_CHAINSTATE_BRIDGE_STATE_HPP
#define SPECIE_CHAINSTATE_BRIDGE_STATE_HPP

#include <consensus/registry_tree.hpp>
#include <consensus/nullifier_tree.hpp>
#include <consensus/bridge_release.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <crypto/siphash.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <cstdint>
#include <filesystem>
#include <functional>
#include <deque>
#include <map>
#include <memory>
#include <optional>
#include <random>
#include <unordered_set>
#include <span>
#include <utility>
#include <vector>

namespace specie::chainstate {

class BridgeState {
public:
  using Word = specie::tx::Word;
  using RegParams = specie::tx::SpecieTransaction::RegParams;

  BridgeState() = default;

  // Opens the durable state in dir; a missing file means the genesis state.
  explicit BridgeState(std::filesystem::path dir);

  [[nodiscard]] Word RegistryRoot() const;
  [[nodiscard]] Word NullifierRoot() const;

  // Returns the pure-state root, independent of which block last touched the state.
  [[nodiscard]] Word BridgeStateRoot() const;
  [[nodiscard]] Word BridgeRoot(const Word& bridge_op_digest) const;

  // Adds a chain to the registry; passes through to the vendored engine.
  bool RegisterChain(const Word& chain_id, const Word& anchor_genesis);
  // Credits a chain's reserve; passes through to the vendored engine.
  bool CreditReserve(const Word& chain_id, uint64_t amount);
  [[nodiscard]] uint64_t Balance(const Word& chain_id) const;
  [[nodiscard]] bool IsRegistered(const Word& chain_id) const;
  [[nodiscard]] bool IsNullifierSpent(const Word& chain_id, const Word& nf) const;

  struct RegWords {
    Word vk_commit{};
    Word burn_contract{};
    bool operator==(const RegWords&) const = default;
  };
  // Returns the registered release verifier commitment and burn contract, if recorded.
  [[nodiscard]] std::optional<RegWords> RegWordsFor(const Word& chain_id) const;
  [[nodiscard]] std::optional<Word> AnchorFor(const Word& chain_id) const;
  // True iff every non-sentinel registered chain has its registration words recorded.
  [[nodiscard]] bool HasCompleteRegWords() const;

#ifdef SPECIE_TEST_SEAMS
  // Test only: sets registration words in memory; does not survive reopen.
  void SeedRegWordsForTest(const Word& chain_id, const Word& vk_commit, const Word& burn_contract) {
    RegParams p{};
    p.release_vk_commit = vk_commit;
    p.burn_contract = burn_contract;
    m_reg_words[chain_id] = p;
    InvalidateRegWords();
  }
  // Test only: registers a chain with full params and returns its derived chain id.
  Word SeedRegParamsForTest(const RegParams& p) {
    const Word cid = specie::tx::RegParamsChainId(p);
    RegisterChain(cid, p.anchor_genesis);
    m_reg_words[cid] = p;
    InvalidateRegWords();
    return cid;
  }
  [[nodiscard]] uint64_t RegRootComputeCountForTest() const { return m_reg_root_computes; }
  [[nodiscard]] uint64_t NullRootComputeCountForTest() const { return m_null_root_computes; }
  [[nodiscard]] uint64_t EncodeCountForTest() const { return m_encode_calls; }
  [[nodiscard]] uint64_t DecodeCountForTest() const { return m_decode_calls; }
#endif

  // Read-only view of the registry as of the prior block during connect.
  [[nodiscard]] const specie_core::RegistryTree& Registry() const { return m_registry; }

  // Read-only view of the nullifier tree as of the prior block during connect.
  [[nodiscard]] const specie_core::NullifierTree& Nullifier() const { return m_nullifier; }

  // spec: def:execroot
  // Reasons ApplyBlock rejects a block's bridge operations.
  enum class ApplyError {
    Ok,
    EnvelopeViolation,
    Duplicate,
    FeeInsufficient,  // spec: rule:bridgeregister
    NotRegistered,
    BelowFee,
    InactivePool,
    ReserveUnderflow,
    ReplayedNullifier,
    AmountRange,
    AmountLimitExceeded,
    Internal,
    BadReleaseProof,
    VerifierUnavailable,
    LocalStateMissing,
  };

  // Callback returning the fee a transaction actually burned.
  using FeeBurnedFn = std::function<uint64_t(const specie::tx::SpecieTransaction&)>;
  // Applies a block's bridge ops in block order; optional verifier checks each batch proof.
  // Callers enforce the block-wide bridge-op ceiling K (PrescreenBody on connect, EnforceBridgeOpCeiling
  // after template projection), so a scratch projection may briefly see more than K ops.
  ApplyError ApplyBlock(const specie::tx::BlockBody& bb,
                        const FeeBurnedFn& fee_burned_for,
                        uint64_t height,
                        specie::consensus::fold::ReleaseVerifier* verifier = nullptr,
                        bool require_verify = false,
                        uint32_t network_id = 3u);

  // Builds the canonical burn: inputs minus outputs, realized fee and security fee, floored at 0.
  static FeeBurnedFn BurnedFeeAt(uint64_t base_fee, uint64_t height) {
    return [base_fee, height](const specie::tx::SpecieTransaction& t) -> uint64_t {
      uint64_t sin = 0, sout = 0;
      for (const auto& i : t.inputs)
        sin += i.amount;
      for (const auto& o : t.outputs)
        sout += o.amount;
      const uint64_t realized = specie_realized_fee(base_fee,
                                                    t.version,
                                                    static_cast<uint32_t>(t.inputs.size()),
                                                    static_cast<uint32_t>(t.outputs.size()));
      const uint64_t sec = specie_sec_fee(height, sin);
      const uint64_t spent = sout + realized + sec;
      return sin > spent ? sin - spent : 0;
    };
  }

  // Returns the bridgeRoot a block would produce, computed on a copy.
  [[nodiscard]] std::optional<Word> ProjectedRootFor(const specie::tx::BlockBody& bb,
                                                     const FeeBurnedFn& fee_burned_for,
                                                     const Word& bridge_op_digest,
                                                     uint64_t height) const;

  // Copies the state once for repeated projections.
  [[nodiscard]] BridgeState ProjectionScratch() const;
  [[nodiscard]] std::optional<Word> ProjectOnto(const specie::tx::BlockBody& bb,
                                                const FeeBurnedFn& fee_burned_for,
                                                const Word& bridge_op_digest,
                                                uint64_t height);

  // Journal positions of both trees, taken together so a block unwinds as one unit.
  struct Mark {
    size_t registry{0};
    size_t nullifier{0};
  };
  [[nodiscard]] Mark Checkpoint() const;
  void RevertTo(const Mark& m);

  // Number of per-block snapshots retained; deeper reorgs rebuild from the chain.
  static constexpr size_t kSnapshotDepth = 64;

  // Records the current state under block_hash; cap=false skips trimming during rebuilds.
  bool SnapshotFor(const specie::tx::Word& block_hash, bool cap = true);

  // Drops the snapshot for block_hash, if any.
  void RemoveSnapshot(const specie::tx::Word& block_hash);

  // Restores the state recorded for block_hash; false if none is retained.
  bool RestoreTo(const specie::tx::Word& block_hash);

  [[nodiscard]] bool HasSnapshot(const specie::tx::Word& block_hash) const;

  // Returns the encoded current state as a snapshot blob suitable for LoadSnapshotBlob.
  [[nodiscard]] std::vector<uint8_t> EncodeSnapshotBlob() const { return *EncodedCurrent(); }

  // Returns the encoded pre-block snapshot for block_hash without mutating state, or nullopt.
  [[nodiscard]] std::optional<std::vector<uint8_t>> SnapshotBlobFor(const specie::tx::Word& block_hash) const;

  // Loads a snapshot blob produced by SnapshotBlobFor or EncodeSnapshotBlob into this state.
  [[nodiscard]] bool LoadSnapshotBlob(std::span<const uint8_t> blob);

#ifdef SPECIE_TEST_SEAMS
  // Overwrites an existing retained snapshot blob for block_hash; test-only.
  bool ReplaceSnapshotForTest(const specie::tx::Word& block_hash, std::vector<uint8_t> blob);
#endif

  // Which block the persisted state describes: height, hash and bridgeRoot.
  struct Binding {
    uint64_t height{0};
    std::array<uint8_t, 32> block_hash{};
    specie::tx::Word bridge_root{};
    bool present{false};
  };

  // Atomically writes the state bound to the block just committed.
  bool Persist(uint64_t height, std::span<const uint8_t> block_hash32) const;

  // Loads state and binding, refusing the file whole if parse or root self-check fails.
  bool LoadBound(Binding& out);

  // Returns to the empty genesis state with journals and snapshots cleared.
  void Reset();

  // Returns the binding read at open; not present means rebuild from the chain.
  [[nodiscard]] const Binding& BindingOnDisk() const { return m_binding; }

  // True if this instance is backed by a file.
  [[nodiscard]] bool IsDurable() const { return m_dir.has_value(); }

private:
  struct SnapshotEntry {
    specie::tx::Word block_hash{};
    // Non-zero generation matching m_state_gen; 0 for externally replaced blobs (always decode).
    uint64_t state_gen{0};
    std::shared_ptr<const std::vector<uint8_t>> blob;
  };

  const specie_core::W12& CachedRegistryRoot() const;
  const specie_core::W12& CachedNullifierRoot() const;
  std::shared_ptr<const std::vector<uint8_t>> EncodedCurrent() const;
  void InvalidateRegistry() {
    m_reg_root_cache.reset();
    m_state_gen = ++m_gen_counter;
  }
  void InvalidateNullifier() {
    m_null_root_cache.reset();
    m_state_gen = ++m_gen_counter;
  }
  void InvalidateRegWords() { m_state_gen = ++m_gen_counter; }
  void InvalidateAll() {
    m_reg_root_cache.reset();
    m_null_root_cache.reset();
    m_state_gen = ++m_gen_counter;
  }

  std::vector<uint8_t> Encode() const;
  bool Decode(std::span<const uint8_t> blob);

  Binding m_binding{};

  std::deque<SnapshotEntry> m_snapshots;
  mutable std::optional<specie_core::W12> m_reg_root_cache;
  mutable std::optional<specie_core::W12> m_null_root_cache;
  uint64_t m_gen_counter{1};
  uint64_t m_state_gen{1};
  mutable uint64_t m_encoded_gen{0};
  mutable std::shared_ptr<const std::vector<uint8_t>> m_encoded_cache;
#ifdef SPECIE_TEST_SEAMS
  mutable uint64_t m_reg_root_computes{0};
  mutable uint64_t m_null_root_computes{0};
  mutable uint64_t m_encode_calls{0};
  mutable uint64_t m_decode_calls{0};
#endif

  struct WordHash {
    static std::pair<uint64_t, uint64_t> ProcessSalt() noexcept {
      static const std::pair<uint64_t, uint64_t> k = [] {
        std::random_device rd;
        const uint64_t k0 = (static_cast<uint64_t>(rd()) << 32) | static_cast<uint64_t>(rd());
        const uint64_t k1 = (static_cast<uint64_t>(rd()) << 32) | static_cast<uint64_t>(rd());
        return std::pair<uint64_t, uint64_t>{k0, k1};
      }();
      return k;
    }
    size_t operator()(const Word& w) const noexcept {
      const auto [k0, k1] = ProcessSalt();
      return static_cast<size_t>(
          CSipHasher(k0, k1).Write(std::span<const unsigned char>(w.data(), w.size())).Finalize());
    }
  };
  void RebuildNullifierKeyIndex();

  specie_core::RegistryTree m_registry;
  specie_core::NullifierTree m_nullifier;
  std::unordered_set<Word, WordHash> m_nullifier_keys;
  std::map<Word, RegParams> m_reg_words;
  std::optional<std::filesystem::path> m_dir;
};

}

#endif
