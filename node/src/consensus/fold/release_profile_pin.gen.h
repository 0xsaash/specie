// AUTO-GENERATED from docs/spec/verifier-profile.json and docs/spec/verifier-profile/release-common.bin — DO NOT EDIT.
// Regenerate: python3 cmake/gen_release_profile_pin.py \
//   docs/spec/verifier-profile.json docs/spec/verifier-profile/release-common.bin \
//   node/src/consensus/fold/release_profile_pin.gen.h
#ifndef SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H
#define SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <string_view>

namespace specie::consensus::fold {

inline constexpr std::string_view RELEASE_COMMON_SHA256 = "d055e0dfeed413ff1a55a81d411fb23bdcba64b04582d69024f4276761d311ff";
inline constexpr std::size_t RELEASE_COMMON_BYTES = 765;
inline constexpr std::array<std::uint8_t, 32> RELEASE_COMMON_SHA256_BYTES = {
  0xd0,0x55,0xe0,0xdf,0xee,0xd4,0x13,0xff,0x1a,0x55,0xa8,0x1d,0x41,0x1f,0xb2,0x3b,
  0xdc,0xba,0x64,0xb0,0x45,0x82,0xd6,0x90,0x24,0xf4,0x27,0x67,0x61,0xd3,0x11,0xff,
};

inline constexpr std::array<std::uint32_t, 8> RELEASE_D_RELEASE = {
  815330850u, 581819694u, 1895071877u, 952957672u,
  1011016085u, 558267970u, 559611622u, 1927623686u,
};

}  // namespace specie::consensus::fold

#endif  // SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H
