#!/usr/bin/env python3
"""Compare BlockAir equations on a Rust block trace and a partial Python reconstruction.

Usage: builder_model_diff.py FIXTURE... [--write-pins] [--trace-dir DIR]

Both evaluations use the block public inputs and the Lean preprocessed layout.
The reconstruction recomputes ColBuilder columns and the zero-test inverse, keeps
the Rust free and named witness cells, and zeros the unsupplied columns. Each
selected positional gate has a matching expression-pinned gate in its region.
Traces are read from DIR/builder_trace_FIXTURE.txt; the pin for each fixture is
ci/lean/builder_model_diff.FIXTURE.expected.
"""
import argparse
import os, re, sys
ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import builder_eval as B  # noqa: E402
import owed_classify as M  # noqa: E402
sys.setrecursionlimit(100000)
ZERO_TEST_INVERSE = 5421


def unsupplied(bodies):
    """Returns the columns a pinned gate reads that the Lean witness does not supply."""
    import gen_col_builder as G
    D = os.path.join(ROOT, "formal/Specie")
    cb = open(os.path.join(D, "Machines/ColBuilder.lean"), encoding="utf-8").read()
    built = {int(x) for x in re.findall(r"^def c(\d+) \(free pp", cb, re.M)}
    bw = open(os.path.join(D, "Machines/BitsAtWitness.lean"), encoding="utf-8").read()
    mp = {int(x) for x in re.findall(r"\d+", re.search(r"def mappedCols : List Nat :=\s*\[(.*?)\]", bw, re.S).group(1))}
    pb = sorted(set(G.perm_bases(os.path.join(ROOT, "formal/extracted/perm_block_inputs.txt")).values()))
    cols = set()
    for n, b in bodies.items():
        if re.search(r"\.ogc\d+$", n):
            cols |= {int(x) for x in re.findall(r"\((?:l|n) (\d+)\)", b)}
    return {c for c in cols if c not in built and c not in mp and not any(x <= c < x + 215 for x in pb)}


def block_gates(bodies):
    pinned = {(name.rsplit(".", 1)[0], expr) for name, expr in bodies.items() if re.search(r"\.ogc\d+$", name)}
    selected = {name: expr for name, expr in bodies.items()
                if re.fullmatch(r"Specie\.Extracted\.\w+\.gc\d+", name)
                and (name.rsplit(".", 1)[0], expr) in pinned}
    if not selected:
        raise ValueError("no expression-pinned BlockAir equations found")
    return selected


def trace_model(path, rust, zero_columns):
    """Loads the exported or partially reconstructed trace used in the comparison."""
    ls = open(path).read().split("\n")
    hdr = ls[0].split()
    T, segs, h = int(hdr[0]), int(hdr[3]), int(hdr[4])
    pis = [int(x) for x in ls[1].split()]
    tr = [[int(x) for x in l.split()] for l in ls[2:2 + T]]
    n = int(hdr[5]) if len(hdr) > 5 else 0
    if len(tr) != T or any(len(row) != int(hdr[1]) for row in tr) or len(pis) != int(hdr[2]):
        raise ValueError(f"{path}: trace dimensions differ from its header")
    mo = B.Model(11, segs=segs, h=h, n=n, T=T)
    mo.F = lambda r, c: tr[r % T][c] if c < len(tr[0]) else 0
    if rust:
        mo.M = lambda r, c: mo.F(r, c)
    else:
        base_F = mo.F

        def F(r, c):
            if c == ZERO_TEST_INVERSE:
                S = sum(mo.C(q, r) for q in range(3714, 3721))
                return 0 if S == 7 else pow(7 - S, B.P - 2, B.P)
            # Unsupplied columns read as zero, as the Lean witness does; using the Rust cells would hide gaps.
            return 0 if c in zero_columns else base_F(r, c)
        mo.F = F
    mo.PUB = lambda k: pis[k] if k < len(pis) else 0
    return mo


def violated(path, rust, gates, zero_columns):
    mo = trace_model(path, rust, zero_columns)
    out = {}
    for name, expr in gates.items():
        failures = sum(value != 0 for value in B.eval_gate(mo, expr))
        if failures:
            out[name.removeprefix("Specie.Extracted.")] = failures
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", nargs="+")
    parser.add_argument("--write-pins", action="store_true")
    parser.add_argument("--trace-dir", default="/tmp", help="directory containing builder_trace_NAME.txt")
    args = parser.parse_args()
    bodies = M.gate_bodies(air="BlockAir")
    gates = block_gates(bodies)
    zero_columns = unsupplied(bodies)
    print(f"BlockAir: {len(gates)} expression-pinned positional equations per trace")
    rc = 0
    for f in args.fixtures:
        path = os.path.join(args.trace_dir, f"builder_trace_{f}.txt")
        base = violated(path, True, gates, zero_columns)
        cons = violated(path, False, gates, zero_columns)
        if base:
            print(f"FAIL  {f}: Rust violates {len(base)} BlockAir equations: {sorted(base)}")
            rc = 1
            continue
        extra = sorted(cons)
        pin = os.path.join(ROOT, "ci/lean/builder_model_diff.%s.expected" % f)
        want = open(pin).read().split() if os.path.exists(pin) else []
        if args.write_pins:
            with open(pin, "w") as stream:
                stream.writelines(name + "\n" for name in extra)
            want = extra
        print(f"{f}: Rust violations 0, reconstruction violations {len(extra)}")
        if extra != want:
            rc = 1
            print(f"FAIL  reconstruction violations {extra}, expected {want}")
    return rc


if __name__ == "__main__":
    sys.exit(main())
