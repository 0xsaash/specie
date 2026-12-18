#!/usr/bin/env python3
"""Generate node/src/consensus/fold/release_profile_pin.gen.h from docs/spec/verifier-profile.json.
Verifies docs/spec/verifier-profile/release-common.bin matches the JSON byte count and SHA-256,
then emits the pinned SHA-256 digest and D_release field elements as C++ constexpr constants.

Usage: gen_release_profile_pin.py <verifier-profile.json> <release-common.bin> <out_header.h>
"""
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.

import hashlib
import json
import sys


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: gen_release_profile_pin.py <verifier-profile.json> <release-common.bin> <out_header.h>")
    profile_path, common_bin_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(profile_path, "r", encoding="utf-8") as f:
        profile = json.load(f)
    rel = profile["release"]
    common_meta = rel["common_data"]
    digest_hex = common_meta["sha256"].lower()
    expected_bytes = int(common_meta["bytes"])
    d_release = rel["d_release"]

    if len(digest_hex) != 64:
        sys.exit(f"invalid release common_data.sha256 length: {len(digest_hex)}")
    digest_bytes = bytes.fromhex(digest_hex)

    with open(common_bin_path, "rb") as f:
        common_raw = f.read()
    if len(common_raw) != expected_bytes:
        sys.exit(f"{common_bin_path} length {len(common_raw)} != verifier-profile.json bytes {expected_bytes}")
    actual_hex = hashlib.sha256(common_raw).hexdigest()
    if actual_hex != digest_hex:
        sys.exit(f"{common_bin_path} sha256 {actual_hex} != verifier-profile.json sha256 {digest_hex}")

    if not isinstance(d_release, list) or len(d_release) != 8:
        sys.exit(f"expected 8 d_release elements, got {d_release!r}")
    koala_prime = 0x7F000001
    d_vals = []
    for idx, val in enumerate(d_release):
        ival = int(val)
        if ival < 0 or ival >= koala_prime:
            sys.exit(f"d_release[{idx}] out of canonical KoalaBear range: {ival}")
        d_vals.append(ival)

    lines = []
    w = lines.append
    w("// AUTO-GENERATED from docs/spec/verifier-profile.json and docs/spec/verifier-profile/release-common.bin — DO NOT EDIT.")
    w("// Regenerate: python3 cmake/gen_release_profile_pin.py \\")
    w("//   docs/spec/verifier-profile.json docs/spec/verifier-profile/release-common.bin \\")
    w("//   node/src/consensus/fold/release_profile_pin.gen.h")
    w("#ifndef SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H")
    w("#define SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H")
    w("")
    w("#include <array>")
    w("#include <cstddef>")
    w("#include <cstdint>")
    w("#include <string_view>")
    w("")
    w("namespace specie::consensus::fold {")
    w("")
    w(f'inline constexpr std::string_view RELEASE_COMMON_SHA256 = "{digest_hex}";')
    w(f"inline constexpr std::size_t RELEASE_COMMON_BYTES = {expected_bytes};")
    w("inline constexpr std::array<std::uint8_t, 32> RELEASE_COMMON_SHA256_BYTES = {")
    for i in range(0, 32, 16):
        w("  " + "".join(f"0x{b:02x}," for b in digest_bytes[i:i + 16]))
    w("};")
    w("")
    w("inline constexpr std::array<std::uint32_t, 8> RELEASE_D_RELEASE = {")
    w("  " + ", ".join(f"{v}u" for v in d_vals[:4]) + ",")
    w("  " + ", ".join(f"{v}u" for v in d_vals[4:]) + ",")
    w("};")
    w("")
    w("}  // namespace specie::consensus::fold")
    w("")
    w("#endif  // SPECIE_CONSENSUS_FOLD_RELEASE_PROFILE_PIN_GEN_H")

    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"generated {out_path} (release-common {expected_bytes}B {digest_hex[:8]}...)")


if __name__ == "__main__":
    main()
