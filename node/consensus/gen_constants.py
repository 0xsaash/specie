#!/usr/bin/env python3
"""Generates the C++ header poseidon2_constants.hpp from the frozen Poseidon2-KoalaBear anchor
prover/validity/vendor/koalabear_poseidon2_v3_truth.json (width 16, x^3, 8 full, 20 partial rounds).
The header holds the round constants and golden vectors for the permutation, hash_two, commitments.
Usage: gen_constants.py [OUTPUT_PATH]   (default: poseidon2_constants.hpp next to this script)
The write is atomic (temp file in the same directory, then os.replace), so a parallel compile never
reads a truncated header. Passing an alternate path lets a freshness check regenerate to a temp file
without touching the live header.
"""
import json, os, sys, pathlib
root = pathlib.Path(__file__).resolve().parent.parent.parent
truth = json.load(open(root / "prover/validity/vendor/koalabear_poseidon2_v3_truth.json"))
out_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (pathlib.Path(__file__).resolve().parent / "poseidon2_constants.hpp")


def row(hexes):
    """Formats a list of hex strings as a C++ brace-initializer of 0x literals."""
    return "{" + ",".join("0x" + h for h in hexes) + "}"


out = ["// AUTO-GENERATED from prover/validity/vendor/koalabear_poseidon2_v3_truth.json — do not edit.",
       "#pragma once", "#include <cstdint>", "#include <array>", "namespace specie_core {",
       "// Poseidon2-KoalaBear width=16 x^3 RF=8 RP=20, FROZEN round constants (canonical u32)."]
beg = [truth[f"rc_beg_{k}"] for k in range(4)]
end = [truth[f"rc_end_{k}"] for k in range(4)]
part = truth["rc_part"]
out.append("static const uint32_t RC_BEG[4][16] = {" + ",".join(row(b) for b in beg) + "};")
out.append("static const uint32_t RC_END[4][16] = {" + ",".join(row(b) for b in end) + "};")
out.append("static const uint32_t RC_PART[20] = " + row(part) + ";")
vs = truth["permutation_vectors"]
out.append(f"static const int N_VEC = {len(vs)};")
out.append("[[maybe_unused]] static const char* VEC_NAME[] = {" + ",".join('"' + v['name'] + '"' for v in vs) + "};")
out.append("static const uint32_t VEC_IN[][16] = {" + ",".join(row(v['in']) for v in vs) + "};")
out.append("static const uint32_t VEC_OUT[][16] = {" + ",".join(row(v['out']) for v in vs) + "};")
out.append("} // namespace specie_core")

_ht = truth["hash_two"]
_cm = truth["commitments"]
out += ["// hash_two + commitment golden vectors", "namespace specie_core {",
        f"static const int N_HT = {len(_ht)};",
        "static const uint32_t HT_A[][8] = {" + ",".join(row(v['a']) for v in _ht) + "};",
        "static const uint32_t HT_B[][8] = {" + ",".join(row(v['b']) for v in _ht) + "};",
        "static const uint32_t HT_OUT[][8] = {" + ",".join(row(v['out']) for v in _ht) + "};",
        f"static const int N_CM = {len(_cm)};",
        "static const uint64_t CM_AMOUNT[] = {" + ",".join(str(v['amount']) for v in _cm) + "};",
        "static const uint32_t CM_OWNER[][8] = {" + ",".join(row(v['owner']) for v in _cm) + "};",
        "static const uint32_t CM_SALT[][8] = {" + ",".join(row(v['salt']) for v in _cm) + "};",
        "static const uint32_t CM_OUT[][8] = {" + ",".join(row(v['out']) for v in _cm) + "};",
        "} // namespace specie_core"]

tmp = out_path.with_name(out_path.name + f".tmp.{os.getpid()}")
tmp.write_text("\n".join(out) + "\n")
os.replace(tmp, out_path)
print(f"wrote {out_path}")
