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

inline constexpr std::string_view RELEASE_COMMON_SHA256 = "2606d3186af055c3fc89891adc948ec446b2d6d455bd52346c1fd36f4a57d073";
inline constexpr std::size_t RELEASE_COMMON_BYTES = 765;
inline constexpr std::array<std::uint8_t, 32> RELEASE_COMMON_SHA256_BYTES = {
  0x26,0x06,0xd3,0x18,0x6a,0xf0,0x55,0xc3,0xfc,0x89,0x89,0x1a,0xdc,0x94,0x8e,0xc4,
  0x46,0xb2,0xd6,0xd4,0x55,0xbd,0x52,0x34,0x6c,0x1f,0xd3,0x6f,0x4a,0x57,0xd0,0x73,
};

inline constexpr std::array<std::uint32_t, 8> RELEASE_D_RELEASE = {
  815330850u, 581819694u, 1895071877u, 952957672u,
  1011016085u, 558267970u, 559611622u, 1927623686u,
};

}  // namespace specie::consensus::fold

#endif  // SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H
