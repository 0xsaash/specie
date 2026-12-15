#!/usr/bin/env python3
r"""Enforce the domain-tag registry's must-agree clause mechanically.

The registry table in \S domainsep is the authoritative source for every DOM_* tag value. Tags are
restated in prose and the KAT chapter (e.g. `DOM_BRIDGE_ROOT = 0x42524F54`). This lint parses the
registry and checks that every restatement in the spec agrees with it. Tags are not macros, so the
literal hexes keep the prose readable.

Second arm: the registry against production. Each row is compared to the owning `pub const` in
prover/validity/src and prover/fold/specie-fold/src; a row production does not define must say it
is withdrawn; and a consensus tag shipped in code must appear in the registry.

Run from anywhere; paths resolve relative to this file.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
SPEC = os.path.join(ROOT, "docs", "spec", "specie-data-structures-spec.tex")
RUST_DIRS = ("prover/validity/src", "prover/fold/specie-fold/src")
GENERATED_CONSTS = os.path.join(ROOT, "docs", "spec", "generated", "consts.tex")

NOT_IN_THIS_REGISTRY = {
    "DOM_WSK": "wallet KDF (companion wallet spec)",
    "DOM_WKP": "wallet KDF (companion wallet spec)",
    "DOM_DRV": "wallet KDF (companion wallet spec)",
    "DOM_SALT": "wallet KDF (companion wallet spec)",
    "DOM_BNCE": "wallet KDF (companion wallet spec)",
    "DOM_RSALT": "wallet KDF (companion wallet spec)",
    "DOM_VLT": "wallet KDF (companion wallet spec)",
    "DOM_BRIDGE_COIN": "retired from consensus; kept to build the pre-fix form in a negative test",
    "DOM_TXROOT": "dead (superseded by the SHA-256 payloadRoot)",
}


PAIR = re.compile(
    r"\\mathrm\{DOM\\_([A-Z][A-Z\\_]*?)\}\$?\s*[&=]\s*\\texttt\{0x([0-9A-Fa-f]{8})\}"
)


def norm(name):
    return name.replace("\\_", "_").replace("\\", "")


def production_tags():
    """Collect the DOM_* constants defined in the production Rust sources."""
    values, unparsed, sites = {}, {}, {}
    pat = re.compile(r"pub const (DOM_[A-Z0-9_]+)\s*:\s*u32\s*=\s*([^;]+);")
    for d in RUST_DIRS:
        for root, _, files in os.walk(os.path.join(ROOT, d)):
            for fn in sorted(files):
                if not fn.endswith(".rs"):
                    continue
                rel = os.path.join(root, fn)[len(ROOT) + 1:]
                for m in pat.finditer(open(os.path.join(root, fn)).read()):
                    name, expr = m.group(1), m.group(2).strip().replace("_", "")
                    sites.setdefault(name, []).append(f"{rel}: {m.group(2).strip()}")
                    try:
                        values[name] = int(expr, 16) if expr.lower().startswith("0x") else int(expr)
                    except ValueError:
                        unparsed[name] = f"{rel}: {m.group(2).strip()}"
    return values, unparsed, {k: v for k, v in sites.items() if len(v) > 1}


def macro_rows(table):
    out = {}
    for name, macro in re.findall(
            r"\\mathrm\{DOM\\_([A-Z][A-Z\\_]*?)\}\$?\s*&\s*\\texttt\{\\(val[A-Za-z]+)\}", table):
        out[norm(name)] = macro
    return out


def retired_rows(table):
    out = set()
    for line in table.splitlines():
        m = re.search(r"\\mathrm\{DOM\\_([A-Z][A-Z\\_]*?)\}", line)
        if m and "retired" in line.lower():
            out.add(norm(m.group(1)))
    return out


def main():
    text = open(SPEC).read()

    # spec: sec:domainsep
    m = re.search(r"\\label\{sec:domainsep\}(.*?)(?:\\section|\\chapter)", text, re.S)
    if not m:
        sys.exit("check_domain_tags: could not locate the domainsep section")
    reg = {}
    for name, hexv in PAIR.findall(m.group(1)):
        reg[norm(name)] = hexv.upper()
    if not reg:
        sys.exit("check_domain_tags: parsed an empty registry — has the table format drifted?")

    bad = []
    for name, hexv in PAIR.findall(text):
        name, hexv = norm(name), hexv.upper()
        if name not in reg:
            bad.append(f"DOM_{name} = 0x{hexv} carries a value but is not declared in the registry")
        elif reg[name] != hexv:
            bad.append(f"DOM_{name} = 0x{hexv} disagrees with the registry (0x{reg[name]})")

    table = m.group(1)
    prod, unparsed, duplicated = production_tags()
    for name, where in sorted(duplicated.items()):
        bad.append(f"{name} is defined {len(where)} times — one consensus tag, one owning definition; "
                   f"a second definition would be the one compared: " + "; ".join(where))
    for name, where in sorted(unparsed.items()):
        bad.append(f"{name}: production declares it but this cannot read its value ({where}) — "
                   f"an unreadable tag is an uncompared tag")
    macros = macro_rows(table)
    retired = retired_rows(table)
    compared = 0
    for name, hexv in sorted(reg.items()):
        key = "DOM_" + name
        if key in prod:
            compared += 1
            if int(hexv, 16) != prod[key]:
                bad.append(f"DOM_{name}: the registry says 0x{hexv}, production says "
                           f"0x{prod[key]:08X} — the registry is normative and wrong")
        elif name not in retired:
            bad.append(f"DOM_{name} = 0x{hexv}: no `pub const {key}` in "
                       f"{' or '.join(RUST_DIRS)}, and the row does not mark it retired")
    gen = open(GENERATED_CONSTS).read() if os.path.exists(GENERATED_CONSTS) else ""
    for name, macro in sorted(macros.items()):
        if f"\\newcommand{{\\{macro}}}" not in gen:
            bad.append(f"DOM_{name} is single-sourced via \\{macro}, which "
                       f"docs/spec/generated/consts.tex does not define")
    for key, value in sorted(prod.items()):
        name = key[len("DOM_"):]
        if name in reg or name in macros or key in NOT_IN_THIS_REGISTRY:
            continue
        bad.append(f"{key} = 0x{value:08X} is a production domain tag with no registry row — add it "
                   f"to the registry, or name it in NOT_IN_THIS_REGISTRY with the reason")

    if bad:
        sys.stderr.write("domain-tag drift vs the registry (\\S domainsep):\n  "
                         + "\n  ".join(sorted(set(bad))) + "\n")
        return 1
    print(f"  {len(reg)} domain tags; every restatement agrees with the registry")
    print(f"  {compared} compared against production, {len(macros)} single-sourced from the export, "
          f"{len(retired)} retired, {len(NOT_IN_THIS_REGISTRY)} production tags excluded with a reason")
    return 0


def selftest():
    import contextlib
    import io
    import unittest.mock as mock
    text = open(SPEC).read()
    m = re.search(r"\\label\{sec:domainsep\}(.*?)(?:\\section|\\chapter)", text, re.S)
    table = m.group(1)
    real = production_tags()[0]
    live = next(n for n in (norm(x) for x, _ in PAIR.findall(table)) if "DOM_" + n in real)
    cases = [
        ("production disagrees with the registry",
         lambda: mock.patch(__name__ + ".production_tags",
                            lambda: ({**real, "DOM_" + live: real["DOM_" + live] ^ 1}, {}, {}))),
        ("a registry row production does not define and does not mark retired",
         lambda: mock.patch(__name__ + ".production_tags",
                            lambda: ({k: v for k, v in real.items() if k != "DOM_" + live}, {}, {}))),
        ("a production tag with no registry row",
         lambda: mock.patch(__name__ + ".production_tags",
                            lambda: ({**real, "DOM_NEWTAG": 0x4E455754}, {}, {}))),
        ("a production tag whose value cannot be read",
         lambda: mock.patch(__name__ + ".production_tags",
                            lambda: (real, {"DOM_WEIRD": "prover/validity/src/x.rs: SOME_CONST"}, {}))),
        ("one tag with two conflicting definitions",
         lambda: mock.patch(__name__ + ".production_tags",
                            lambda: (real, {}, {"DOM_" + live: ["a/x.rs: 0x11111111", "b/y.rs: 0x22222222"]}))),
    ]
    bad = 0
    for label, patcher in cases:
        with patcher(), contextlib.redirect_stderr(io.StringIO()):
            detected = main() == 1
        print(f"  selftest: {label} -> {'detected' if detected else 'NOT DETECTED'}")
        bad += (not detected)
    if main() != 0:
        print("  selftest: the UNPERTURBED tree does not pass — the check is broken, not the tree")
        bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(selftest() if "--selftest" in sys.argv else main())
