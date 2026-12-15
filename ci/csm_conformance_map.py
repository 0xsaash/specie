#!/usr/bin/env python3
"""Enumerates every normative statement in the chainstate-manager spec, so coverage has a denominator.

node/specs/CSM-STATE-MACHINE.md marks each MUST statement OK (a pinning test exists) or WARN (no
test), and an unmarked statement means not yet classified, not OK. The unit counted is a block:
consecutive non-blank lines under one heading (a bullet, table row or paragraph), since prose
wraps and a marker may sit on a different line from its MUST. Blocks whose only MUST is a
back-reference are skipped, as is the Conformance section. Blocks and raw MUST occurrences are
both reported.

usage:
  python3 ci/csm_conformance_map.py          print the map and counts
  python3 ci/csm_conformance_map.py --check  fail if an OK marker names no test or gate script
  python3 ci/csm_conformance_map.py --tsv    print key, section, marker, text for each statement
"""
import hashlib
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
SPEC = os.path.join(ROOT, "node/specs/CSM-STATE-MACHINE.md")
TESTS = os.path.join(ROOT, "node/test/unit/chainstate")
# Several locations are admitted because some obligations cannot be pinned from chainstate/:
# crash atomicity needs a forking test, and set-level rules are enforced by CI gate scripts.
CORPORA = [os.path.join(ROOT, d) for d in ("node/test/unit/chainstate",
                                           "node/test/unit/ledger",
                                           "node/test/integration")]
GATES = os.path.join(ROOT, "ci")


def _case_bodies():
    """Maps suite::case names to their test bodies over the admitted test directories."""
    out = {}
    for d in CORPORA:
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if not f.endswith(".cpp"):
                continue
            txt = open(os.path.join(d, f), encoding="utf-8").read()
            for m in re.finditer(r"BOOST_AUTO_TEST_CASE\(([a-z_0-9]+)\)", txt):
                nxt = txt.find("BOOST_AUTO_TEST_CASE(", m.end())
                out[f"{f[:-4]}::{m.group(1)}"] = txt[m.end():nxt if nxt > 0 else len(txt)]
    return out


def _nameable():
    """Collects every name an OK marker may cite: cases, test file stems and CI gate scripts."""
    names = set()
    for d in CORPORA:
        if not os.path.isdir(d):
            continue
        for f in os.listdir(d):
            if f.endswith(".cpp"):
                names.add(f[:-4])
                names |= set(re.findall(r"BOOST_AUTO_TEST_CASE\(([a-z_0-9]+)\)",
                                        open(os.path.join(d, f), encoding="utf-8").read()))
    if os.path.isdir(GATES):
        names |= {f for f in os.listdir(GATES) if f.endswith((".sh", ".py"))}
    return names

OK, WARN = "✓", "⚠"
EXCLUDED_SECTIONS = ("Conformance", "ChainstateManager (CSM)")


def statements():
    """Parses the spec into one record per MUST, carrying its block key and OK/WARN marker."""
    REFERENCE_ONLY = re.compile(
        r"\bMUST( NOT)?\s+(above|below|in\s+(section\s+)?[0-9]|of\s+section)\b", re.I)

    raw_lines = open(SPEC, encoding="utf-8").read().split("\n")
    blocks, section, cur, start = [], "(preamble)", [], 0
    def flush():
        nonlocal cur, start
        if cur:
            blocks.append((section, start, "\n".join(cur)))
        cur, start = [], 0

    for n, raw in enumerate(open(SPEC, encoding="utf-8"), 1):
        line = raw.rstrip("\n")
        h = re.match(r"^(#{1,6})\s+(.*)$", line)
        if h:
            flush()
            section = h.group(2).strip()
            continue
        if not line.strip():
            flush()
            continue
        if re.match(r"^\s*(\d+\.|[-*])\s", line):
            flush()
            start = n
        if not cur:
            start = n
        cur.append(line)
    flush()

    out, seen = [], {}
    for section, line_no, text in blocks:
        if any(section.startswith(x) for x in EXCLUDED_SECTIONS):
            continue
        cut = min([text.find(m) for m in (OK, WARN) if text.find(m) >= 0] or [len(text)])
        normative = text[:cut]
        occ = len(re.findall(r"\bMUST\b", normative))
        if not occ:
            continue
        flat = re.sub(r"\s+", " ", normative.strip()) or re.sub(r"\s+", " ", text.strip())
        if occ == len(REFERENCE_ONLY.findall(flat)):
            continue
        sec_id = re.match(r"^([0-9]+[a-z]?)\.", section)
        sid = sec_id.group(1) if sec_id else re.sub(r"[^a-z0-9]+", "-", section.lower())[:14]
        digest = hashlib.sha256(flat.encode()).hexdigest()[:8]
        key = f"{sid}:{digest}"
        if key in seen:
            seen[key] += 1
            key = f"{key}#{seen[key]}"
        else:
            seen[key] = 1
        pos_ok, pos_warn = text.find(OK), text.find(WARN)
        if pos_ok < 0 and pos_warn < 0:
            marker = None
        elif pos_warn < 0 or (0 <= pos_ok < pos_warn):
            marker = OK
        else:
            marker = WARN
        for i, m in enumerate(re.finditer(r"\bMUST( NOT)?\b", flat), 1):
            if REFERENCE_ONLY.match(flat[m.start():m.start() + 40]):
                continue
            lo = max(0, m.start() - 90)
            out.append({"key": f"{key}.{i}", "line": line_no, "section": section, "marker": marker,
                        "block_key": key, "occurrences": 1, "block_text": flat,
                        "full_text": re.sub(r"\s+", " ", text.strip()),
                        "text": ("..." if lo else "") + flat[lo:m.start() + 110]})
    return out


def main():
    """Prints the map and counts, or the TSV; with --check, verifies OK markers name tests."""
    if not os.path.exists(SPEC):
        print(f"csm map: {SPEC} not found", file=sys.stderr)
        return 2
    st = statements()
    occ = sum(s["occurrences"] for s in st)
    ok = [s for s in st if s["marker"] == OK]
    warn = [s for s in st if s["marker"] == WARN]
    none = [s for s in st if s["marker"] is None]

    if "--tsv" in sys.argv:
        print("key\tline\tsection\tmarker\ttext")
        for s in st:
            print(f"{s['key']}\t{s['line']}\t{s['section']}\t{s['marker'] or ''}\t{s['text'][:160]}")
        return 0

    blocks = len({s["block_key"] for s in st})
    if "--suggest" not in sys.argv:
        print(f"CSM conformance map — {SPEC.split('node/')[-1]}")
        print(f"  OBLIGATIONS (every MUST / MUST NOT; back-references and the two\n                      read-the-document sections excluded)              : {len(st)}")
        print(f"  the blocks holding them (paragraphs / bullets / table rows)   : {blocks}")
        print(f"  classified OK        : {len(ok)}")
        print(f"  classified WARN      : {len(warn)}")
        print(f"  UNCLASSIFIED         : {len(none)}   <- the spec says this is NOT the same as OK")
        print(f"  by section:")
        for sec in dict.fromkeys(s["section"] for s in st):
            rows = [s for s in st if s["section"] == sec]
            done = sum(1 for s in rows if s["marker"])
            print(f"    {done:>3}/{len(rows):<3} {sec[:64]}")

    if "--suggest" in sys.argv:
        cases = _case_bodies()
        want = sys.argv[sys.argv.index("--suggest") + 1] if len(sys.argv) > sys.argv.index("--suggest") + 1 else ""
        for st_i in st:
            if want and not st_i["section"].startswith(want):
                continue
            src = st_i["block_text"]
            syms = {x for x in re.findall(r"`([A-Za-z_][A-Za-z0-9_:]{3,})`", src)}
            syms |= set(re.findall(r"\b(BLOCK_[A-Z_]+|ABORT_[A-Z_]+|[A-Z][A-Za-z]+Tip|ConnectStatus|STATE_MISMATCH)\b", src))
            if not syms:
                print(f"  {st_i['key']}  (no symbols to key on) {st_i['text'][:70]}")
                continue
            scored = []
            for name, body in cases.items():
                hit = sum(1 for sy in syms if sy in body)
                if hit:
                    scored.append((hit, name))
            scored.sort(reverse=True)
            print(f"  {st_i['key']} line {st_i['line']}  [{','.join(sorted(syms))[:58]}]")
            print(f"      {st_i['text'][:104]}")
            for h, name in scored[:3]:
                print(f"      cand {h}/{len(syms)}  {name}")
            if not scored:
                print(f"      NO CANDIDATE — read by hand")
        return 0

    rc = 0
    if "--check" in sys.argv:
        names = _nameable()
        unnamed = [s for s in ok if not any(nm in s["full_text"] for nm in names)]
        if unnamed:
            rc = 1
            print(f"\n  FAILED: {len(unnamed)} OK-marked statement(s) name nothing in the admitted corpora:")
            for s in unnamed[:10]:
                print(f"    line {s['line']}: {s['text'][:96]}")
        else:
            print(f"\n  ok: every OK-marked statement names a test ({len(names)} test names available)")
    return rc


if __name__ == "__main__":
    sys.exit(main())
