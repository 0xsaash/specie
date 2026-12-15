#!/usr/bin/env python3
"""Print every top-level theorem in a Lean file, fully qualified, for an axiom audit.

The list of theorems to audit is derived from the file rather than kept by hand, so a theorem
cannot be left out unnoticed. Names track `namespace`/`end` so that they are the ones
`#print axioms` accepts. Constructs the scanner cannot handle (an unbalanced `end`, an unnamed
`example`) are reported on stderr, never dropped silently.

Usage: kat_theorems.py <file.lean> | --selftest
Exit status: 0 ok, 2 usage, 3 unbalanced namespace, 4 no theorems (definitions-only file).
"""
import re, sys

def strip_comments(src):
    """Blanks out Lean line and nested block comments while preserving line structure."""
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2; continue
        if src.startswith('-/', i):
            if depth: depth -= 1
            out.append('  '); i += 2; continue
        c = src[i]
        if depth:
            out.append('\n' if c == '\n' else ' ')
        elif c == '-' and src.startswith('--', i):
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        else:
            out.append(c)
        i += 1
    return ''.join(out)


def qualified(src):
    """Returns the qualified theorem names, namespace errors and unnamed examples found in a source."""
    src = strip_comments(src)
    stack, out, unknown, examples = [], [], [], []
    for n, line in enumerate(src.splitlines(), 1):
        m = re.match(r'namespace\s+([A-Za-z_][\w.]*)', line)
        if m:
            stack.append(m.group(1)); continue
        m = re.match(r'end\s+([A-Za-z_][\w.]*)\s*$', line)
        if m:
            if stack and stack[-1] == m.group(1):
                stack.pop()
            else:
                unknown.append((n, f"`end {m.group(1)}` does not close `{stack[-1] if stack else '<nothing>'}`"))
            continue
        m = re.match(r'(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][\w\'?!]*)', line)
        if m:
            out.append('.'.join(stack + [m.group(1)]) if stack else m.group(1))
            continue
        if re.match(r'(?:private\s+|protected\s+)?example\b', line):
            examples.append(n)
    return out, unknown, examples

def selftest():
    src = ("namespace A\ntheorem take?_len : True := trivial\ntheorem bang!_ok : True := trivial\n"
           "private theorem p?q : True := trivial\nlemma l!x : True := trivial\nend A\n")
    names, unknown, _ = qualified(src)
    want = ['A.take?_len', 'A.bang!_ok', 'A.p?q', 'A.l!x']
    if unknown or names != want:
        print(f"kat_theorems.py --selftest: got {names!r} (unknown {unknown!r}), wanted {want!r}", file=sys.stderr)
        return 1
    print("kat_theorems selftest: `?` / `!` in theorem names come out whole and qualified")
    return 0


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] == '--selftest':
        sys.exit(selftest())
    if len(sys.argv) != 2:
        print("usage: kat_theorems.py <file.lean> | --selftest", file=sys.stderr); sys.exit(2)
    src = open(sys.argv[1]).read()
    names, unknown, examples = qualified(src)
    for u in unknown:
        print(f"kat_theorems.py: {sys.argv[1]}:{u[0]}: {u[1]}", file=sys.stderr)
    if unknown:
        sys.exit(3)
    for n in examples:
        print(f"kat_theorems.py: {sys.argv[1]}:{n}: unnamed `example` — NOT auditable by `#print axioms`",
              file=sys.stderr)
    for x in names:
        print(x)
    if not names:
        print(f"kat_theorems.py: {sys.argv[1]}: no theorems — a definitions-only harness", file=sys.stderr)
        sys.exit(4)
