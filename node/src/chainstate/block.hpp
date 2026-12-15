// Copyright (c) 2009-2010 Satoshi Nakamoto
// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or http://www.opensource.org/licenses/mit-license.php.
// The 292-byte Specie block header (CBlockHeader) and the block locator.
// Field offsets and sizes come from the generated consensus constants, not from this file.
// The four Poseidon2-domain roots (state, ring, execution, bridge) are 48-byte words (uint384);
// the SHA-256-domain digests (previous block id, payloadRoot) are 32 bytes.
// There is no stored PoW hash: the block id is derived by running the PoW combiner over all 292
// bytes, so every field is inside the PoW preimage and none can change without changing the id.
// nBits (compact form) drives the difficulty and chain-work computations; baseFee carries the
// EIP-1559-style fee and bridgeRoot binds the bridge state.

#pragma once

#include <uint256.h>
#include <serialize.h>

#include <consensus/consensus_constants.h>

#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

using uint384 = base_blob<384>;
template <> std::string base_blob<384>::GetHex() const;
template <> std::string base_blob<384>::ToString() const;

class CBlockHeader {
public:
    int32_t nVersion{0};
    uint256 hashPrevBlock{};
    uint256 payloadRoot{};
    uint32_t nTime{0};
    uint32_t nBits{0};
    uint32_t nNonce{0};
    uint384 stateRoot{};
    uint32_t rulesVersion{0};
    uint64_t extraNonce{0};
    uint384 ringRoot{};
    uint384 executionRoot{};
    uint384 bridgeRoot{};
    uint64_t baseFee{0};

    static constexpr size_t HEADER_SIZE = specie::consensus::HEADER_BYTES;
    static constexpr size_t PREFIX_SIZE = specie::consensus::PREFIX_BYTES;
    static constexpr size_t UINT256_BYTES = 32;
    static constexpr size_t WORD48_BYTES = 48;

    static constexpr size_t OFF_VERSION  = specie::consensus::OFF_N_VERSION;
    static constexpr size_t OFF_PREV     = specie::consensus::OFF_HASH_PREV_BLOCK;
    static constexpr size_t OFF_PAYLOAD  = specie::consensus::OFF_PAYLOAD_ROOT;
    static constexpr size_t OFF_TIME     = specie::consensus::OFF_N_TIME;
    static constexpr size_t OFF_BITS     = specie::consensus::OFF_N_BITS;
    static constexpr size_t OFF_NONCE    = specie::consensus::OFF_N_NONCE;
    static constexpr size_t OFF_STATE    = specie::consensus::OFF_STATE_ROOT;
    static constexpr size_t OFF_RULES    = specie::consensus::OFF_RULES_VERSION;
    static constexpr size_t OFF_EXTRA    = specie::consensus::OFF_EXTRA_NONCE;
    static constexpr size_t OFF_RING     = specie::consensus::OFF_RING_ROOT;
    static constexpr size_t OFF_EXEC     = specie::consensus::OFF_EXECUTION_ROOT;
    static constexpr size_t OFF_BRIDGE   = specie::consensus::OFF_BRIDGE_ROOT;
    static constexpr size_t OFF_BASEFEE  = specie::consensus::OFF_BASE_FEE;

    static_assert(HEADER_SIZE == 292, "Specie header is 292 bytes (legacy 32-B mmrRoot removed)");
    static_assert(PREFIX_SIZE == HEADER_SIZE, "the header IS its PoW-committed prefix now");
    static_assert(OFF_BASEFEE + 8 == HEADER_SIZE, "baseFee (uint64) is the last field, ending at 292");
    static_assert(OFF_BASEFEE == OFF_BRIDGE + WORD48_BYTES, "baseFee follows the 48-B bridgeRoot");
    static_assert(OFF_RULES == OFF_STATE + WORD48_BYTES, "rulesVersion follows the 48-B stateRoot (mmrRoot removed)");
    static_assert(OFF_EXEC == OFF_RING + WORD48_BYTES, "executionRoot follows the 48-B ringRoot");

    using HeaderBytes = std::array<uint8_t, HEADER_SIZE>;

    void SetNull() noexcept {
        nVersion = 0; hashPrevBlock.SetNull(); payloadRoot.SetNull();
        nTime = 0; nBits = 0; nNonce = 0;
        stateRoot.SetNull(); rulesVersion = 0; extraNonce = 0;
        ringRoot.SetNull(); executionRoot.SetNull();
        bridgeRoot.SetNull(); baseFee = 0;
    }

    [[nodiscard]] bool IsNull() const noexcept {
        return nTime == 0 && nBits == 0 && nNonce == 0 && hashPrevBlock.IsNull();
    }

    // spec: def:hdrid
    [[nodiscard]] uint256 GetHash() const noexcept;

    [[nodiscard]] HeaderBytes Serialize() const noexcept;

    [[nodiscard]] std::array<uint8_t, PREFIX_SIZE> SerializePrefix() const noexcept;

    [[nodiscard]] bool Deserialize(const uint8_t* data, size_t size) noexcept;

    [[nodiscard]] int64_t GetBlockTime() const noexcept { return static_cast<int64_t>(nTime); }

    [[nodiscard]] std::string ToString() const;

    SERIALIZE_METHODS(CBlockHeader, obj) {
        READWRITE(obj.nVersion, obj.hashPrevBlock, obj.payloadRoot, obj.nTime, obj.nBits, obj.nNonce,
                  obj.stateRoot, obj.rulesVersion, obj.extraNonce,
                  obj.ringRoot, obj.executionRoot, obj.bridgeRoot, obj.baseFee);
    }
};

static_assert(sizeof(uint256) == CBlockHeader::UINT256_BYTES, "uint256 must be 32 bytes");

// Sparse list of block hashes a peer uses to describe its chain when requesting headers.
struct CBlockLocator {
    std::vector<uint256> vHave;
    CBlockLocator() = default;
    explicit CBlockLocator(std::vector<uint256>&& have) : vHave(std::move(have)) {}
    void SetNull() noexcept { vHave.clear(); }
    [[nodiscard]] bool IsNull() const noexcept { return vHave.empty(); }

    SERIALIZE_METHODS(CBlockLocator, obj) {
        int nVersion = 0;
        READWRITE(nVersion, obj.vHave);
    }
};
