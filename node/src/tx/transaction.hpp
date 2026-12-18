// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// SpecieTransaction: the consensus transaction wire format, its digest and the block body codec.
// A transaction has up to 32 inputs and 32 outputs, each an opening (amount, owner, salt). Each input
// carries a one-time XMSS-root signature over dig(tx). The txid is dig(tx), a length-prefixed fold of
// canonical Words under domain "SPTX"; its length depends on the counts and version.
// The wire encoding is canonical and enforced on deserialize: limbs must be below the field modulus,
// amounts at most A_MAX, and no trailing bytes. The header also defines the coinbase helpers and the
// block body framing, including the optional bridge-in release and batch-witness sections.
// See TX-WIRE-FORMAT.md for the byte layout and a worked example, pinned by tx_kats.json.

#ifndef SPECIE_TX_TRANSACTION_HPP
#define SPECIE_TX_TRANSACTION_HPP

#include <array>
#include <cstdint>
#include <span>
#include <vector>

#include <consensus/consensus_constants.h>

namespace specie::tx {

using Word = std::array<uint8_t, 48>;

inline constexpr uint8_t TX_VERSION = 1;

inline constexpr uint8_t TX_VERSION_BRIDGE_REGISTER = 3;

// The single list of transaction versions this build parses; add new versions only here.
inline constexpr bool IsKnownTxVersion(uint8_t v) {
  return v == TX_VERSION || v == specie::consensus::TX_VERSION_BRIDGE_LOCK || v == TX_VERSION_BRIDGE_REGISTER;
}
inline constexpr int MAX_INPUTS = 32;
inline constexpr int MAX_OUTPUTS = 32;
inline constexpr uint64_t A_MAX = 4294967295;
inline constexpr uint32_t FIELD_MODULUS = 0x7f000001u;

// spec: def:placement
// A spent coin's opening plus its signature and recorded placement slot (unsigned, outside the txid).
struct TxInput {
  uint64_t amount{0};
  Word owner{};
  Word salt{};
  std::vector<uint8_t> sig;
  uint32_t index{0};
};

// A created coin's opening plus its recorded placement slot (unsigned, outside the txid).
struct TxOutput {
  uint64_t amount{0};
  Word owner{};
  Word salt{};
  uint32_t index{0};
};

struct SpecieTransaction {
  uint8_t version{TX_VERSION};
  uint64_t fee_max{0};
  uint64_t expiry_height{0};  // spec: def:txexpiry
  std::vector<TxInput> inputs;
  std::vector<TxOutput> outputs;
  Word chain_id{};
  uint64_t a_lock{0};
  uint32_t mint_selector{0};
  Word dest{};
  Word nonce{};

  // The mint commitment derived from the BRIDGE_LOCK mint opening; it is what dig(tx) folds.
  Word derived_mint_commitment() const;

  // spec: def:register
  // Fixed 200-byte parameter blob of a BRIDGE_REGISTER transaction; chain_id is derived from it.
  struct RegParams {
    Word burn_contract{};
    Word anchor_genesis{};
    Word recovery_rule{};
    Word release_vk_commit{};
    uint32_t envelope_version{0};
    uint32_t staleness_window{0};
  };
  RegParams reg_params{};
};

inline constexpr size_t REGPARAMS_WIRE_BYTES = 4 * 48 + 2 * 4;

// Derives chain_id as a fold over the five parameter Words.
Word RegParamsChainId(const SpecieTransaction::RegParams& p);

// True iff every 4-byte little-endian limb of w is below the field modulus.
bool IsCanonicalWord(const Word& w);

// Canonical wire encoding of a well-formed transaction.
std::vector<uint8_t> Serialize(const SpecieTransaction& tx);

// Strict canonical decode; false on any violation, including trailing bytes.
bool Deserialize(const std::vector<uint8_t>& bytes, SpecieTransaction& out);

// Coin commitment h2(h2(amount_word, owner), salt); false if amount exceeds A_MAX.
bool Commitment(uint64_t amount, const Word& owner, const Word& salt, Word& out);

// Builds the lock word [a_lock_lo, a_lock_hi, 0^10] shared by the digest and the op-3 leaf.
Word LockWord(uint64_t a_lock);

// spec: def:digest
// The last output is the floating change and folds as h2(owner, salt), not its full commitment;
// a signer that folds the full commitment produces signatures the network rejects.
// Computes dig(tx), bound to the network id and the fork in force at height; false on error.
bool Txid(const SpecieTransaction& tx, uint32_t network_id, uint64_t height, Word& out);

// Computes dig(tx) under explicit signing-domain limbs [N0, N1, D0, D1] (16 bits each).
bool TxidWithDomain(const SpecieTransaction& tx, const uint32_t domain[4], Word& out);

// Test-only: encodes input deletes then output inserts as a coin-state op batch.
bool DeriveEffects(const SpecieTransaction& tx, std::vector<uint8_t>& out);

// True iff every input signature verifies over dig(tx) under that input's owner.
bool VerifyTxSignatures(const SpecieTransaction& tx, uint32_t network_id, uint64_t height);

// True iff every input signature verifies over TxidWithDomain(tx, domain) under each input's owner.
bool VerifyTxSignaturesWithDomain(const SpecieTransaction& tx, const uint32_t domain[4]);

// A coinbase output; its salt is derived by consensus rather than carried on the wire.
struct CoinbaseOutput {
  uint64_t amount{0};
  Word owner{};
};

// Consensus-derived salt of coinbase output index at block height.
Word CoinbaseSalt(uint64_t height, uint32_t index);
// Commitment of a coinbase output using its derived salt.
bool CoinbaseCommitment(uint64_t height, uint32_t index, uint64_t amount, const Word& owner, Word& out);

// Block emission at height: the initial emission halved every halving interval.
uint64_t Emission(uint64_t height);

// The surplus of input amounts over output amounts; 0 on underflow.
uint64_t TxFee(const SpecieTransaction& tx);

// spec: def:release
// One inbound transfer; reserve is debited gross, coinbase takes release_fee, dest gets the rest.
struct BlockRelease {
  Word chain_id{};
  uint64_t gross{0};
  Word dest{};
  Word nf{};
  uint32_t index{0};
};

// Positions of the parameter Words in a release witness's params array.
namespace pw {
inline constexpr size_t BURN_CONTRACT = 0;
inline constexpr size_t ANCHOR_GENESIS = 1;
inline constexpr size_t RECOVERY_RULE = 2;
inline constexpr size_t RELEASE_VK_COMMIT = 3;
inline constexpr size_t CFG = 4;
inline constexpr size_t COUNT = 5;
}

// One batch proof covering b_cnt consecutive releases, with vk and params, in the block payload.
struct ReleaseWitness {
  uint32_t b_cnt{1};
  std::vector<uint8_t> proof;
  std::vector<uint8_t> vk;
  std::array<Word, pw::COUNT> params{};
};

// Matches prover/fold/specie-fold/src/vk.rs MAX_WRAP_PROOF_BYTES (512 KiB).
inline constexpr size_t MAX_RELEASE_PROOF_BYTES = 1u << 19;
inline constexpr size_t MAX_RELEASE_VK_BYTES = 1u << 18;

// Canonical transaction wire minimum (1 input with full WIRE_SIG_LEN signature + 1 output) strictly
// exceeds the 188-byte release leaf length so payloadRoot leaves are disjoint by construction.
inline constexpr size_t kMinCanonicalTxWireBytes =
    19u + (8u + 48u + 48u + 4u + 4u + 4u + static_cast<size_t>(specie::consensus::WIRE_SIG_LEN)) +
    (8u + 48u + 48u + 4u);
inline constexpr size_t kReleaseLeafBytes = 156u + 32u;
static_assert(kMinCanonicalTxWireBytes > kReleaseLeafBytes,
              "minimum canonical tx wire length must strictly exceed the 188-byte release leaf");

// A parsed block body: coinbase, matured-slot section, transactions, releases and witnesses.
struct BlockBody {
  std::vector<CoinbaseOutput> coinbase;
  std::vector<uint32_t> matured_slots;
  std::vector<SpecieTransaction> txs;
  std::vector<BlockRelease> releases;
  std::vector<ReleaseWitness> witnesses;
};

inline constexpr size_t BODY_TXCOUNT_BYTES = 4;
inline constexpr size_t BODY_MATURED_COUNT_BYTES = 4;

// Canonical block body encoding; empty bridge-in sections are omitted.
std::vector<uint8_t> SerializeBlockBody(const BlockBody& body);
// Strict block body decode; rejects explicitly empty optional sections.
bool DeserializeBlockBody(std::span<const uint8_t> body, BlockBody& out);

// spec: def:relayedextra
// Appends the release and witness sections shared by the relayed and producer bodies.
void AppendBridgeInSections(std::vector<uint8_t>& out, const BlockBody& body);

// Parses the bridge-in sections at off, advancing it; the caller checks the exact length.
bool ParseBridgeInSections(std::span<const uint8_t> body, std::size_t& off, BlockBody& out);

// Decodes one self-delimiting transaction at off and advances off past it.
bool ReadTransactionPrefix(std::span<const uint8_t> bytes, std::size_t& off, SpecieTransaction& out);

// True iff the body parses canonically and every transaction signature verifies.
bool VerifyBlockBodySignatures(std::span<const uint8_t> body, uint32_t network_id, uint64_t height);
// Same check on an already parsed body.
bool VerifyBlockBodySignatures(const BlockBody& bb, uint32_t network_id, uint64_t height);

}

#endif
