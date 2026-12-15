#!/usr/bin/env python3
"""Comment-aware scan of Lean sources for `sorry`, custom `axiom` declarations and `native_decide`.

Usage: strip_comments_scan.py <file-or-dir>...   |   --selftest
Comments and string-like tokens are blanked before matching, so prose such as "no `sorry`" cannot
trip the gate while any such token in code does. Prints `file:line: [kind] text` per hit and
exits 1 if there is any hit.
The tokenizer handles line and nested block comments, strings, raw strings, character literals,
quoted identifiers and interpolated strings, which may nest code.
"""
import os, re, sys

_RAWSTR = re.compile(r'r(#*)"')

_MODS = r'(?:@\[[^\]]*\]\s*|private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+|scoped\s+|local\s+)*'
_AXIOM_DECL = re.compile(r'\s*' + _MODS + r'axiom\s')
_AXIOM_BARE = re.compile(r'\s*' + _MODS + r'axiom\s*$')

# Matches anywhere in a stripped line: `open Nat in axiom ...` is valid Lean, so a
# line-start anchor would miss it.
_AXIOM_ANY = re.compile(r'\baxiom\b')


def _ident_char(c: str) -> bool:
    return c.isalnum() or c in "_'!?₀₁₂₃₄₅₆₇₈₉"


def _string(src: str, i: int, n: int, out: list) -> int:
    interp = i > 0 and src[i - 1] == '!'
    out.append(' ')
    i += 1
    while i < n:
        d = src[i]
        if d == '\\' and i + 1 < n:
            out.append('  '); i += 2; continue
        if d == '"':
            out.append(' '); i += 1; return i
        if interp and d == '{':
            out.append('{'); i += 1
            i = _code(src, i, n, out, True)
            continue
        out.append('\n' if d == '\n' else ' '); i += 1
    return i


def _code(src: str, i: int, n: int, out: list, in_interp: bool) -> int:
    depth = 0
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith('/-', i):
                depth += 1; out.append('  '); i += 2; continue
            if src.startswith('-/', i):
                depth -= 1; out.append('  '); i += 2; continue
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if in_interp and c == '}':
            out.append('}'); return i + 1
        if in_interp and c == '{':
            out.append('{'); i += 1
            i = _code(src, i, n, out, True)
            continue
        if src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2; continue
        if src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        m = _RAWSTR.match(src, i) if (c == 'r' and (i == 0 or not _ident_char(src[i - 1]))) else None
        if m:
            close = '"' + m.group(1)
            out.append(' ' * (m.end() - i)); i = m.end()
            j = src.find(close, i)
            j = n if j < 0 else j
            for k in range(i, min(j, n)):
                out.append('\n' if src[k] == '\n' else ' ')
            i = min(j, n)
            if i < n:
                out.append(' ' * len(close)); i += len(close)
            continue
        if c == '"':
            i = _string(src, i, n, out); continue
        if c == '«':
            j = src.find('»', i)
            j = n if j < 0 else j + 1
            for k in range(i, j):
                out.append('\n' if src[k] == '\n' else ' ')
            i = j; continue
        if c == "'" and (i == 0 or not _ident_char(src[i - 1])):
            j = i + 1
            if j < n and src[j] == '\\':
                j += 2
            elif j < n:
                j += 1
            if j < n and src[j] == "'":
                out.append(' ' * (j + 1 - i)); i = j + 1; continue
        out.append(c); i += 1
    return i


def strip(src: str) -> str:
    """Blanks every comment and string-like token, preserving offsets and line breaks."""
    out: list = []
    _code(src, 0, len(src), out, False)
    return ''.join(out)


def selftest() -> int:
    """Fuzzes strip() to check top-level axioms are always found and contained ones never are."""
    import itertools
    WRAPPERS = [
        'def a{i} : String := "/-"',
        'def i{i} : String := s!"{{"}}"}}"',
        'def j{i} : String := s!"{{(1 : Nat)}} -/ /- "',
        'def b{i} : String := "-/"',
        'def c{i} : String := r#"\\"#',
        'def d{i} : String := r"--"',
        'def e{i} : String := "no sorry here"',
        'def \u00ab/-{i}\u00bb : Nat := 1',
        '-- a comment with /- and -/ and sorry',
        '/- a block comment with sorry -/',
        '/-- a docstring with sorry -/',
    ]
    bad = 0
    for n, (x, y) in enumerate(itertools.permutations(range(len(WRAPPERS)), 2)):
        pre = WRAPPERS[x].format(i=n)
        post = WRAPPERS[y].format(i=n + 1000)
        decl = ["axiom fuzz_probe : False",
                "private axiom fuzz_probe : False",
                "@[simp] axiom fuzz_probe : False",
                "noncomputable axiom fuzz_probe : False",
                "open Nat in axiom fuzz_probe : False",
                "set_option maxHeartbeats 1 in axiom fuzz_probe : False",
                "protected axiom fuzz_probe : False"][n % 7]
        src = pre + "\n" + decl + "\n" + post + "\n"
        code = strip(src)
        if not re.search(r"\baxiom\s", code):
            bad += 1
            print("  FUZZ  a top-level axiom was HIDDEN by:\n        %s\n        %s" % (pre, post))
        if len(code) != len(src):
            bad += 1
            print("  FUZZ  offsets not preserved for: %s" % pre)
        if code.count("\n") != src.count("\n"):
            bad += 1
            print("  FUZZ  line count not preserved for: %s" % pre)
    for n, w in enumerate(("/- axiom inside : False -/", "/-- axiom inside : False -/",
                           "-- axiom inside : False", 'def z{i} : String := "axiom inside : False"')):
        src = w.format(i=n) + "\n"
        if re.search(r"\baxiom\s", strip(src)):
            bad += 1
            print("  FUZZ  a contained axiom LEAKED from: %s" % w)
    if bad:
        print("  FUZZ  %d property violation(s)" % bad)
        return 1
    print("  ok    strip(): %d wrapper orderings and 4 containment cases hold the invariant"
          % len(list(itertools.permutations(range(len(WRAPPERS)), 2))))
    return 0


def scan_file(path: str):
    """Returns (path, line, kind, text) hits for sorry, axiom and native_decide in one file."""
    hits = []
    code = strip(open(path, encoding='utf-8').read())
    for ln, line in enumerate(code.splitlines(), 1):
        if re.search(r'\bsorry\b', line): hits.append((path, ln, 'sorry', line.strip()))
        if _AXIOM_ANY.search(line):
            hits.append((path, ln, 'axiom', line.strip()))
        if re.search(r'\bnative_decide\b', line): hits.append((path, ln, 'native_decide', line.strip()))
    return hits

def main(argv):
    hits = []
    for a in argv:
        if os.path.isdir(a):
            for root, _, files in os.walk(a):
                for f in sorted(files):
                    if f.endswith('.lean'): hits += scan_file(os.path.join(root, f))
        elif a.endswith('.lean'):
            hits += scan_file(a)
    for p, ln, kind, txt in hits: print(f"{p}:{ln}: [{kind}] {txt}")
    return 1 if hits else 0

if __name__ == '__main__':
    if '--selftest' in sys.argv[1:]: sys.exit(selftest())
    sys.exit(main(sys.argv[1:]))
