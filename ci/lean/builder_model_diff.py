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


RLHD2_LO, RLHD2_WIDTH, SRELW_COL = 5990, 29, 4375
AGG_LAG_PLUS_ONE = 7


def constructed_rlhd2_bits(height):
    """Bits ColBuilder assigns from saturating (height - 7)."""
    d = max(0, height - AGG_LAG_PLUS_ONE)
    return [(d >> i) & 1 for i in range(RLHD2_WIDTH)]


def release_height_case(height, srelw=1):
    """Evaluate constructed Ramp.gc29 on one row at a chosen public height.

    Uses ColBuilder columns for RLHD2 (derived from pub 118/119) and a free
    SRELW cell. Does not copy Rust witness cells.
    """
    mo = B.Model(11, T=1)
    mo.pub[118] = height & 0xFFFF
    mo.pub[119] = (height >> 16) & 0xFFFF
    mo.fcache[(0, SRELW_COL)] = srelw
    bits = [int(mo.C(RLHD2_LO + i, 0)) for i in range(RLHD2_WIDTH)]
    packed = sum(b * (1 << i) for i, b in enumerate(bits))
    residual = (srelw * ((height - AGG_LAG_PLUS_ONE) - packed)) % B.P
    if residual > B.P // 2:
        residual -= B.P
    want = constructed_rlhd2_bits(height)
    return {
        "height": height,
        "srelw": srelw,
        "bits": bits,
        "want_bits": want,
        "packed": packed,
        "want_packed": max(0, height - AGG_LAG_PLUS_ONE) if 0 <= height - AGG_LAG_PLUS_ONE < (1 << RLHD2_WIDTH) else None,
        "residual": residual,
        "ok": bits == want and residual == 0,
    }


def release_bit_control(path, gates, zero_columns):
    """Flip RLHD2 bit 0 on the first SRELW=1 row and report which pinned equations fire."""
    import tempfile
    ls = open(path, encoding="utf-8").read().split("\n")
    hdr = ls[0].split()
    t, w = int(hdr[0]), int(hdr[1])
    rows = [ln.split() for ln in ls[2:2 + t]]
    if len(rows) != t or any(len(r) != w for r in rows):
        raise SystemExit(f"builder_model_diff: {path} is not a well-formed dump")
    active = [i for i, r in enumerate(rows) if int(r[SRELW_COL]) == 1]
    if not active:
        return {"ok": False, "reason": f"no row has SRELW (col {SRELW_COL}) = 1"}
    row = active[0]
    orig = int(rows[row][RLHD2_LO])
    flipped = 1 - orig if orig in (0, 1) else 0
    rows[row][RLHD2_LO] = str(flipped)
    fd, tmp = tempfile.mkstemp(prefix="builder_trace_rlhd2_", suffix=".txt")
    os.close(fd)
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(ls[0] + "\n" + ls[1] + "\n")
            for r in rows:
                f.write(" ".join(r) + "\n")
        rust = violated(tmp, True, gates, zero_columns)
    finally:
        os.remove(tmp)
    expected = "Ramp.gc29"
    ok = expected in rust
    return {
        "ok": ok,
        "row": row,
        "col": RLHD2_LO,
        "col_name": "RLHD2",
        "orig": orig,
        "new": flipped,
        "srelw_rows": len(active),
        "expected": expected,
        "fired": rust,
        "reason": None if ok else f"{expected} did not fire; fired {sorted(rust)}",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", nargs="*")
    parser.add_argument("--write-pins", action="store_true")
    parser.add_argument("--trace-dir", default="/tmp", help="directory containing builder_trace_NAME.txt")
    parser.add_argument("--height-cases", action="store_true",
                        help="evaluate constructed Ramp.gc29 at height 7 (d=0) and 100 (d=93)")
    parser.add_argument("--release-bit-control", action="store_true",
                        help="flip an active RLHD2 bit on builder_trace_release.txt")
    args = parser.parse_args()
    bodies = M.gate_bodies(air="BlockAir")
    gates = block_gates(bodies)
    zero_columns = unsupplied(bodies)
    rc = 0
    if args.height_cases:
        for height in (7, 100):
            got = release_height_case(height)
            tag = "ok" if got["ok"] else "FAIL"
            print(f"height {height}: packed {got['packed']} residual {got['residual']} bits {got['bits'][:8]}... [{tag}]")
            if not got["ok"]:
                rc = 1
                print(f"  want bits {got['want_bits'][:8]}... packed {got['want_packed']}")
        inactive = release_height_case(100, srelw=0)
        print(f"inactive height 100: residual {inactive['residual']} [{('ok' if inactive['residual'] == 0 else 'FAIL')}]")
        if inactive["residual"] != 0:
            rc = 1
        return rc
    if args.release_bit_control:
        path = os.path.join(args.trace_dir, "builder_trace_release.txt")
        if not os.path.exists(path):
            raise SystemExit(f"builder_model_diff: no {path} for the release-bit control")
        ctrl = release_bit_control(path, gates, zero_columns)
        print(f"release-bit control: row {ctrl.get('row')} col {ctrl.get('col_name')} "
              f"{ctrl.get('orig')} -> {ctrl.get('new')}; fired {sorted((ctrl.get('fired') or {}))[:8]}")
        if ctrl["ok"]:
            print(f"DETECTED at {ctrl['expected']}")
        else:
            rc = 1
            print(f"FAIL  {ctrl['reason']}")
        return rc
    if not args.fixtures:
        parser.error("fixture name required (or --height-cases / --release-bit-control)")
    print(f"BlockAir: {len(gates)} expression-pinned positional equations per trace")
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
