#!/usr/bin/env python3
"""AIR constraint mutation-testing instrumenter.

Wraps every `.assert_zero(...)` / `.assert_eq(...)` statement in an AIR source file with a runtime
`if !__mut_skip(K) { ... }` gate (unique K per constraint) and injects the `__mut_skip` helper.
Build the crate once with the instrumented file, then run the AIR's soundness tests with env
`MUT_SKIP=K` for each K. If a negative test flips (a bad input becomes provable) the mutant is
killed; if every test still passes it survived (a coverage gap or a redundant constraint).
No recompile per mutant: the gate reads the env at prove time.

Usage:
  mutate_air.py instrument <air_file>   # prints the constraint count; rewrites <air_file> in place
  mutate_air.py restore    <air_file>   # strips the instrumentation

The original is saved as <air_file>.mut_orig.
"""
import sys, re, os

HELPER = (
    "\n// --- mutation-testing instrumentation (mutate_air.py); no-op unless MUT_SKIP is set ---\n"
    "#[allow(dead_code)]\n"
    "fn __mut_skip(id: usize) -> bool {\n"
    "    std::env::var(\"MUT_SKIP\").ok().and_then(|s| s.parse::<usize>().ok()) == Some(id)\n"
    "}\n"
)

ASSERT_RE = re.compile(r"\.assert_(zero|eq)\s*\(")


def _mask(src):
    """Return src with comment and string/char literal interiors blanked, same length, newlines kept."""
    out = list(src)
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                out[i] = " "
                i += 1
        elif c == "/" and i + 1 < n and src[i + 1] == "*":
            out[i] = out[i + 1] = " "
            i += 2
            while i < n and not (src[i] == "*" and i + 1 < n and src[i + 1] == "/"):
                if src[i] != "\n":
                    out[i] = " "
                i += 1
            if i < n:
                out[i] = " "
                out[i + 1] = " "
                i += 2
        elif c == '"':
            out[i] = " "
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out[i] = " "
                    i += 1
                if i < n:
                    out[i] = " " if src[i] != "\n" else src[i]
                    i += 1
            if i < n:
                out[i] = " "
                i += 1
        elif c == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n)):
            j = i + 1
            while j < n and src[j] != "'":
                out[j] = " "
                j += 1
            i = j + 1 if j < n else j
        else:
            i += 1
    return "".join(out)


def find_statements(src):
    """Return (start, end) spans of each bare assert statement, in source order."""
    m_src = _mask(src)
    spans = []
    for m in ASSERT_RE.finditer(m_src):
        op = m_src.index("(", m.start())
        depth, i = 0, op
        while i < len(m_src):
            if m_src[i] == "(":
                depth += 1
            elif m_src[i] == ")":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        j = i + 1
        while j < len(m_src) and m_src[j] in " \t\r\n":
            j += 1
        if j >= len(m_src) or m_src[j] != ";":
            continue
        end = j + 1
        k = m.start()
        while k > 0 and m_src[k - 1] not in ";{}":
            k -= 1
        while k < m.start() and m_src[k] in " \t\r\n":
            k += 1
        spans.append((k, end))
    return spans


def instrument(path):
    """Gate every assert statement in the file and inject the helper; prints the count."""
    src = open(path).read()
    if "__mut_skip" in src:
        print("ERROR: %s already instrumented (contains __mut_skip); run `restore` first" % path, file=sys.stderr)
        sys.exit(3)
    orig = path + ".mut_orig"
    if not os.path.exists(orig):
        open(orig, "w").write(src)
    spans = find_statements(src)
    out = src
    for idx in range(len(spans) - 1, -1, -1):
        s, e = spans[idx]
        stmt = out[s:e]
        wrapped = "if !__mut_skip(%d) { %s }" % (idx, stmt)
        out = out[:s] + wrapped + out[e:]
    uses = list(re.finditer(r"^use [^\n]*;\n", out, re.M))
    ins = uses[-1].end() if uses else 0
    out = out[:ins] + HELPER + out[ins:]
    open(path, "w").write(out)
    print(len(spans))


def restore(path):
    """Restore the file from its .mut_orig copy."""
    orig = path + ".mut_orig"
    if os.path.exists(orig):
        open(path, "w").write(open(orig).read())
        os.remove(orig)
        print("restored")
    else:
        print("no .mut_orig to restore", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("instrument", "restore"):
        print(__doc__)
        sys.exit(2)
    (instrument if sys.argv[1] == "instrument" else restore)(sys.argv[2])
