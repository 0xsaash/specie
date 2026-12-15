#!/usr/bin/env python3
"""Check the spec's block and aggregate public-input (PI) tables against the source.

Parses the PI offset constants from the Rust sources and compares them with the intervals and
counts stated in the spec's block AIR and chain aggregate tables.
"""

import ast
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def value(expr, names):
    node = ast.parse(expr, mode="eval").body

    def walk(n):
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return n.value
        if isinstance(n, ast.Name):
            return names[n.id]
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Mult)):
            a, b = walk(n.left), walk(n.right)
            return a + b if isinstance(n.op, ast.Add) else a * b
        raise ValueError(f"unsupported PI offset expression: {expr}")

    return walk(node)


def constant(source, name, names):
    hits = re.findall(rf"^pub const {name}: usize = ([^;]+);", source, re.M)
    if len(hits) != 1:
        raise ValueError(f"expected exactly one {name} constant")
    return value(hits[0], names)


def block_offsets(source, n2):
    names = {"N2": n2}
    for name, expr in re.findall(r"^pub const (PI_[A-Z0-9_]+|NUM_PIS): usize = ([^;]+);", source, re.M):
        names[name] = value(expr, names)
    return names


def table(tex, start):
    body = tex.split(start, 1)[1].split(r"\end{tabular}", 1)[0]
    return body


def span(table_text, label):
    rows = [line for line in table_text.splitlines() if label in line]
    if len(rows) != 1:
        raise ValueError(f"expected one PI row for {label!r}, found {len(rows)}")
    match = re.search(r"\$\[(\d+),(\d+)\)\$", rows[0])
    if not match:
        raise ValueError(f"missing interval on PI row for {label!r}")
    return tuple(map(int, match.groups()))


def check(tex, block, fold, peaks, key_counts):
    bt = table(tex, r"\paragraph{Block AIR public inputs.}")
    at = table(tex, r"\begin{definition}[Chain aggregate]")
    block_net = block["PI_NETWORK"]
    block_total = block["NUM_PIS"]
    if block_total != block_net + 2:
        raise ValueError("block source network pair is not the PI tail")
    stated_block = re.search(r"The block AIR has.*?\$(\d+)\$.*?public inputs", bt, re.S)
    if not stated_block or int(stated_block[1]) != block_total:
        raise ValueError(f"block AIR PI count in spec differs from source count {block_total}")
    if span(bt, r"\texttt{network\_id}") != (block_net, block_total):
        raise ValueError("block AIR network row differs from source offsets")

    net = fold["NET_OFF_CLASSED"]
    hist = fold["HIST_OFF_CLASSED"]
    if hist != net + fold["NET_LIMBS"]:
        raise ValueError("aggregate source history offset does not follow the network pair")
    anchor_end = hist + 12
    peaks_end = anchor_end + 12 * peaks
    digest_end = peaks_end + 8
    total = digest_end + 16 * 8
    expected = {
        r"\texttt{network\_id}": (net, hist),
        r"\mathrm{root}(F_1)": (hist, anchor_end),
        r"\mathit{hist\_peaks}": (anchor_end, peaks_end),
        "Cyclic circuit digest": (peaks_end, digest_end),
        "Constants/sigmas Merkle cap": (digest_end, total),
    }
    for label, want in expected.items():
        if span(at, label) != want:
            raise ValueError(f"aggregate PI row {label!r} differs from source layout {want}")
    stated_aggregate = re.search(r"The pinned production key has.*?\$(\d+)\$.*?public inputs", tex, re.S)
    if not stated_aggregate or int(stated_aggregate[1]) != total:
        raise ValueError(f"aggregate PI count in spec differs from source layout {total}")
    if any(count != total for count in key_counts):
        raise ValueError(f"aggregate PI count {total} differs from pinned key metadata {key_counts}")
    return block_total, total


def main():
    tex = (ROOT / "docs/spec/specie-data-structures-spec.tex").read_text()
    src = (ROOT / "prover/validity/src/air/block_tx24.rs").read_text()
    fold_src = (ROOT / "prover/fold/specie-fold/src/canonicity.rs").read_text()
    n2 = constant((ROOT / "prover/validity/src/poseidon2_w24.rs").read_text(), "N2", {})
    peaks = constant((ROOT / "prover/validity/src/history_w24.rs").read_text(), "HIST_PEAKS", {})
    block = block_offsets(src, n2)
    fold = {}
    for name in ("NET_OFF_CLASSED", "NET_LIMBS", "HIST_OFF_CLASSED"):
        fold[name] = constant(fold_src, name, fold)
    counts = [json.loads((ROOT / f"conformance/{net}/fold_vk.json").read_text())["num_public_inputs"]
              for net in ("mainnet", "regtest")]
    result = check(tex, block, fold, peaks, counts)
    if "--selftest" in sys.argv:
        for changed in (tex.replace("$166$", "$164$", 1), tex.replace("$[149,151)$", "$[149,150)$", 1)):
            try:
                check(changed, block, fold, peaks, counts)
            except ValueError:
                pass
            else:
                raise AssertionError("a changed PI count or network offset passed the check")
        try:
            check(tex, block, fold, peaks, [counts[0] - 2, counts[1]])
        except ValueError:
            pass
        else:
            raise AssertionError("a stale fold key PI count passed the check")
        print("spec proof PI negative controls: GREEN")
    print(f"spec proof PIs: block {result[0]}, aggregate {result[1]}; both network pins agree")


if __name__ == "__main__":
    main()
