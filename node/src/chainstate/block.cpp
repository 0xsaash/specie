// Copyright (c) 2009-2010 Satoshi Nakamoto
// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license, see the accompanying
// file COPYING or http://www.opensource.org/licenses/mit-license.php.
// Implements CBlockHeader: the fixed 292-byte serialization, parsing, id derivation and text form.
// The block id is not stored. It is derived from the header as the Blake3 PoW combiner hash.
// Also supplies the uint384 hex specializations (the 48-byte width-24 Word), using the same
// reverse-byte convention as the vendored 160/256-bit types.

#include "chainstate/block.hpp"

#include <chainstate/blake3_pow.hpp>
#include <crypto/common.h>
#include <crypto/sha256.h>
#include <util/strencodings.h>

#include <algorithm>
#include <iomanip>
#include <sstream>

template <>
std::string base_blob<384>::GetHex() const
{
    uint8_t m_data_rev[WIDTH];
    for (int i = 0; i < WIDTH; ++i) m_data_rev[i] = m_data[WIDTH - 1 - i];
    return HexStr(m_data_rev);
}
template <>
std::string base_blob<384>::ToString() const { return GetHex(); }

uint256 CBlockHeader::GetHash() const noexcept {
    // spec: def:hdrid
    // A non-canonical header maps to the null id, so unvalidated headers can share one id for free.
    // Use the id only to look up, never to insert, count or rate-limit, before CheckBlockHeader passes.
    return specie::crypto::PowHash(*this).value_or(uint256());
}

CBlockHeader::HeaderBytes CBlockHeader::Serialize() const noexcept {
    HeaderBytes d{};
    WriteLE32(d.data() + OFF_VERSION, static_cast<uint32_t>(nVersion));
    std::copy(hashPrevBlock.begin(), hashPrevBlock.end(), d.begin() + OFF_PREV);
    std::copy(payloadRoot.begin(),   payloadRoot.end(),   d.begin() + OFF_PAYLOAD);
    WriteLE32(d.data() + OFF_TIME, nTime);
    WriteLE32(d.data() + OFF_BITS, nBits);
    WriteLE32(d.data() + OFF_NONCE, nNonce);
    std::copy(stateRoot.begin(), stateRoot.end(), d.begin() + OFF_STATE);
    WriteLE32(d.data() + OFF_RULES, rulesVersion);
    WriteLE64(d.data() + OFF_EXTRA, extraNonce);
    std::copy(ringRoot.begin(),      ringRoot.end(),      d.begin() + OFF_RING);
    std::copy(executionRoot.begin(), executionRoot.end(), d.begin() + OFF_EXEC);
    std::copy(bridgeRoot.begin(),    bridgeRoot.end(),    d.begin() + OFF_BRIDGE);
    WriteLE64(d.data() + OFF_BASEFEE, baseFee);
    return d;
}

std::array<uint8_t, CBlockHeader::PREFIX_SIZE> CBlockHeader::SerializePrefix() const noexcept {
    const auto full = Serialize();
    std::array<uint8_t, PREFIX_SIZE> pre{};
    std::copy(full.begin(), full.begin() + PREFIX_SIZE, pre.begin());
    return pre;
}

bool CBlockHeader::Deserialize(const uint8_t* data, size_t size) noexcept {
    if (size != HEADER_SIZE) return false;
    nVersion = static_cast<int32_t>(ReadLE32(data + OFF_VERSION));
    std::copy(data + OFF_PREV,    data + OFF_PREV + UINT256_BYTES,    hashPrevBlock.begin());
    std::copy(data + OFF_PAYLOAD, data + OFF_PAYLOAD + UINT256_BYTES, payloadRoot.begin());
    nTime  = ReadLE32(data + OFF_TIME);
    nBits  = ReadLE32(data + OFF_BITS);
    nNonce = ReadLE32(data + OFF_NONCE);
    std::copy(data + OFF_STATE, data + OFF_STATE + WORD48_BYTES, stateRoot.begin());
    rulesVersion = ReadLE32(data + OFF_RULES);
    extraNonce   = ReadLE64(data + OFF_EXTRA);
    std::copy(data + OFF_RING, data + OFF_RING + WORD48_BYTES, ringRoot.begin());
    std::copy(data + OFF_EXEC, data + OFF_EXEC + WORD48_BYTES, executionRoot.begin());
    std::copy(data + OFF_BRIDGE, data + OFF_BRIDGE + WORD48_BYTES, bridgeRoot.begin());
    baseFee = ReadLE64(data + OFF_BASEFEE);
    return true;
}

std::string CBlockHeader::ToString() const {
    std::stringstream s;
    s << "CBlockHeader(\n"
      << "  version=" << nVersion << "\n"
      << "  hashPrevBlock=" << hashPrevBlock.GetHex() << "\n"
      << "  payloadRoot=" << payloadRoot.GetHex() << "\n"
      << "  nTime=" << nTime << "\n"
      << "  nBits=0x" << std::hex << nBits << std::dec << "\n"
      << "  nNonce=" << nNonce << "\n"
      << "  stateRoot=" << stateRoot.GetHex() << "\n"
      << "  rulesVersion=" << rulesVersion << "\n"
      << "  extraNonce=" << extraNonce << "\n"
      << "  ringRoot=" << ringRoot.GetHex() << "\n"
      << "  executionRoot=" << executionRoot.GetHex() << "\n"
      << "  bridgeRoot=" << bridgeRoot.GetHex() << "\n"
      << "  baseFee=" << baseFee << "\n"
      << "  hash=" << GetHash().GetHex() << "\n)\n";
    return s.str();
}
