#!/usr/bin/env python3
"""Check the normative width-24 Poseidon2 profile against its KATs and the Rust pins.

Loads docs/spec/poseidon2-w24-profile.json and verifies its field, shape, linear layers, round
constants digest and provenance, recomputes the permutation and compression known-answer tests
in pure Python, and confirms the constants and KAT in the production Rust match the profile.
Raises SystemExit with a message on any drift.
"""

import hashlib
import json
import re
import struct
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PROFILE = ROOT / "docs/spec/poseidon2-w24-profile.json"
RUST = ROOT / "prover/validity/src/poseidon2_w24.rs"
RUST_KAT = ROOT / "prover/validity/tests/pq_w24_primitives.rs"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rust_array(source, name):
    """Parse the integer list of a named Rust const array."""
    match = re.search(rf"const\s+{name}\s*:[^=]+?=\s*\[(.*?)\n\s*\];", source, re.S)
    require(match is not None, f"missing Rust array {name}")
    return [int(token, 0) for token in re.findall(r"0x[0-9A-Fa-f]+|\d+", match.group(1))]


def rust_const(source, name):
    """Parse the integer value of a named public Rust usize/u32 const."""
    match = re.search(rf"pub const\s+{name}\s*:\s*(?:usize|u32)\s*=\s*(0x[0-9A-Fa-f]+|\d+)", source)
    require(match is not None, f"missing Rust constant {name}")
    return int(match.group(1), 0)


def external_layer(values, layer, prime):
    matrix = layer["block_matrix"]
    block_size = layer["block_size"]
    block_count = layer["block_count"]
    require(len(values) == block_size * block_count, "external-layer width mismatch")
    y = []
    for block in range(block_count):
        part = values[block * block_size:(block + 1) * block_size]
        y.extend(sum(row[j] * part[j] for j in range(block_size)) % prime for row in matrix)
    sums = [sum(y[block * block_size + lane] for block in range(block_count)) % prime
            for lane in range(block_size)]
    return [(value + sums[i % block_size]) % prime for i, value in enumerate(y)]


def internal_layer(values, layer, prime):
    total = sum(values) % prime
    return [(layer["sum_coefficient"] * total + layer["diagonal"][i] * value) % prime
            for i, value in enumerate(values)]


def permute(profile, values):
    """Apply the profile's width-24 Poseidon2 permutation to a state of canonical field values."""
    field = profile["field"]
    permutation = profile["permutation"]
    prime = field["prime"]
    width = permutation["width"]
    exponent = permutation["sbox_exponent"]
    require(len(values) == width, "permutation input width mismatch")
    require(all(isinstance(value, int) and 0 <= value < prime for value in values),
            "non-canonical KAT input")
    external = permutation["external_linear_layer"]
    internal = permutation["internal_linear_layer"]
    constants = permutation["round_constants"]
    state = external_layer(values, external, prime)
    for row in constants["beginning"]:
        state = [pow((state[i] + row[i]) % prime, exponent, prime) for i in range(width)]
        state = external_layer(state, external, prime)
    for constant in constants["partial"]:
        state[0] = pow((state[0] + constant) % prime, exponent, prime)
        state = internal_layer(state, internal, prime)
    for row in constants["ending"]:
        state = [pow((state[i] + row[i]) % prime, exponent, prime) for i in range(width)]
        state = external_layer(state, external, prime)
    return state


def main():
    profile = json.loads(PROFILE.read_text())
    require(profile["profile_version"] == 2, "unsupported profile version")
    require(profile["profile_id"] == "specie-poseidon2-koalabear-w24-v2", "profile ID drift")
    require(profile["field"]["name"] == "KoalaBear", "field name drift")
    require(profile["field"]["prime"] == 2**31 - 2**24 + 1, "field prime drift")
    require(profile["provenance"] == {
        "family": "Poseidon2",
        "profile": "KoalaBear width 24, S-box degree 3",
        "upstream_repository": "telosnetwork/Plonky3",
        "upstream_revision": "cf7bd91",
        "upstream_source": "koala-bear/src/poseidon2.rs",
        "upstream_test": "test_poseidon2_width_24_random",
        "normative_note": "All field coefficients below are canonical integers. Upstream storage or Montgomery representations are not protocol data.",
    }, "profile provenance drift")

    permutation = profile["permutation"]
    rounds = permutation["rounds"]
    constants = permutation["round_constants"]
    require((permutation["width"], permutation["sbox_exponent"]) == (24, 3),
            "width or S-box drift")
    require(permutation["initial_external_linear_layer"] is True, "initial layer drift")
    require(rounds == {"beginning_full": 4, "partial": 23, "ending_full": 4},
            "round-count drift")
    require(permutation["external_linear_layer"]["block_matrix"] ==
            [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]],
            "external matrix drift")
    require((permutation["external_linear_layer"]["block_size"],
             permutation["external_linear_layer"]["block_count"]) == (4, 6),
            "external-layer shape drift")
    prime = profile["field"]["prime"]
    expected_sum_coefficient = pow(2**32 % prime, -1, prime)
    upstream_diagonal = [prime - 2] + [1 << i for i in range(22)] + [1 << 23]
    expected_diagonal = [(expected_sum_coefficient * value) % prime
                         for value in upstream_diagonal]
    require(permutation["internal_linear_layer"]["sum_coefficient"] == expected_sum_coefficient,
            "internal sum coefficient drift")
    require(permutation["internal_linear_layer"]["diagonal"] == expected_diagonal,
            "internal diagonal drift")
    require(len(constants["beginning"]) == 4 and all(len(row) == 24 for row in constants["beginning"]),
            "beginning constants shape")
    require(len(constants["partial"]) == 23, "partial constants shape")
    require(len(constants["ending"]) == 4 and all(len(row) == 24 for row in constants["ending"]),
            "ending constants shape")

    compression = profile["compression"]
    require(compression == {
        "name": "h2",
        "input_word_limbs": 12,
        "input_layout": "x[0:12] followed by y[0:12]",
        "output_lanes": {"start": 0, "length": 12},
        "feed_forward": False,
    }, "compression profile drift")

    flattened = [value for row in constants["beginning"] for value in row]
    flattened += constants["partial"]
    flattened += [value for row in constants["ending"] for value in row]
    digest = hashlib.sha256(b"".join(struct.pack("<I", value) for value in flattened)).hexdigest()
    require(digest == profile["digests"]["round_constants_sha256"], "round-constant digest mismatch")

    kats = {kat["name"]: kat for kat in profile["known_answer_tests"]}
    permutation_kat = kats["permutation_1_to_24"]
    output = permute(profile, permutation_kat["input"])
    require(output == permutation_kat["output"], "profile permutation KAT failed")
    compression_kat = kats["h2_1_to_12__13_to_24"]
    require(compression_kat["left"] + compression_kat["right"] == permutation_kat["input"],
            "compression KAT input mismatch")
    require(compression_kat["output"] == output[:12], "compression KAT failed")
    upstream_kat = kats["plonky3_width24_random"]
    require(upstream_kat["source"] ==
            "telosnetwork/Plonky3@cf7bd91 koala-bear/src/poseidon2.rs::test_poseidon2_width_24_random",
            "upstream KAT source drift")
    require(permute(profile, upstream_kat["input"]) == upstream_kat["output"],
            "upstream Plonky3 KAT failed")

    rust = RUST.read_text()
    require((rust_const(rust, "W2"), rust_const(rust, "HF2"), rust_const(rust, "PR2"),
             rust_const(rust, "N2")) == (24, 4, 23, 12), "Rust shape constants drift")
    require(rust_array(rust, "EXT24") ==
            [value for row in constants["beginning"] + constants["ending"] for value in row],
            "Rust external constants differ from profile")
    require(rust_array(rust, "INT24") == constants["partial"],
            "Rust partial constants differ from profile")
    require(rust_const(rust, "INTERNAL_SUM_COEFF24") == expected_sum_coefficient,
            "Rust internal sum coefficient differs from profile")
    require(rust_array(rust, "INTERNAL_DIAG24") == expected_diagonal,
            "Rust internal diagonal differs from profile")

    test_source = RUST_KAT.read_text()
    require(rust_array(test_source, "KAT") == permutation_kat["output"],
            "Rust permutation KAT differs from profile")
    print("Poseidon2 width-24 profile matches its KAT and production Rust pins")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError) as error:
        raise SystemExit(f"Poseidon2 width-24 profile check failed: {error}")
