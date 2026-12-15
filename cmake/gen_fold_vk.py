#!/usr/bin/env python3
"""Generate node/src/consensus/fold/fold_vk.gen.h from the conformance verifier keys.
Embeds the fold verifier key (raw bytes plus its SHA-256) as C++ constants, for mainnet and,
when given, regtest. Without a regtest pair, an empty regtest stub keeps the header compiling.

Usage: gen_fold_vk.py <mainnet.bin> <mainnet.json> <out_header.h> [<regtest.bin> <regtest.json>]
"""
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Generate node/src/consensus/fold/fold_vk.gen.h from conformance/ verifier keys.
#
# Usage: gen_fold_vk.py <mainnet.bin> <mainnet.json> <out_header.h> [<regtest.bin> <regtest.json>]

import json, sys


def emit_vk(w, name, vk, digest):
    """Emit the SHA-256, length and byte array constants for one verifier key."""
    w(f'inline constexpr std::string_view {name}_SHA256 = "{digest}";')
    w(f"inline constexpr std::size_t {name}_LEN = {len(vk)};")
    w(f"inline constexpr std::uint8_t {name}[] = {{")
    for i in range(0, len(vk), 16):
        w("  " + "".join(f"0x{b:02x}," for b in vk[i:i + 16]))
    w("};")
    w("")


def main():
    binp, jsonp, out = sys.argv[1], sys.argv[2], sys.argv[3]
    vk = open(binp, "rb").read()
    digest = json.load(open(jsonp))["fold_vk_sha256"]
    rt = None
    if len(sys.argv) >= 6:
        rt_vk = open(sys.argv[4], "rb").read()
        rt_digest = json.load(open(sys.argv[5]))["fold_vk_sha256"]
        rt = (rt_vk, rt_digest)

    L = []
    w = L.append
    w("// AUTO-GENERATED from conformance/mainnet/fold_vk.{bin,json} (+ conformance/regtest/fold_vk.{bin,json}) — DO NOT EDIT.")
    w("// Regenerate: python3 cmake/gen_fold_vk.py \\")
    w("//   conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json node/src/consensus/fold/fold_vk.gen.h \\")
    w("//   conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json")
    w("#ifndef SPECIE_CONSENSUS_FOLD_VK_GEN_H")
    w("#define SPECIE_CONSENSUS_FOLD_VK_GEN_H")
    w("")
    w("#include <cstddef>")
    w("#include <cstdint>")
    w("#include <string_view>")
    w("")
    w("namespace specie::consensus::fold {")
    w("")
    emit_vk(w, "FOLD_VK", vk, digest)
    if rt:
        emit_vk(w, "FOLD_VK_REGTEST", rt[0], rt[1])
    else:
        w("inline constexpr std::string_view FOLD_VK_REGTEST_SHA256 = \"\";")
        w("inline constexpr std::size_t FOLD_VK_REGTEST_LEN = 0;")
        w("inline constexpr std::uint8_t FOLD_VK_REGTEST[] = {0};")
        w("")
    w("}  // namespace specie::consensus::fold")
    w("")
    w("#endif  // SPECIE_CONSENSUS_FOLD_VK_GEN_H")
    open(out, "w").write("\n".join(L) + "\n")
    msg = f"generated {out} (mainnet {len(vk)}B {digest[:8]}"
    msg += f" + regtest {len(rt[0])}B {rt[1][:8]})" if rt else " ; no regtest)"
    print(msg + "...")


if __name__ == "__main__":
    main()
