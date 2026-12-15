#!/usr/bin/env bash
# Lint: every crash-injection label used in node/src is referenced by a test.
#
# Collects each string-literal label passed to MaybeKill or CrashArmedFor under node/src and
# requires it to appear as a string in node/test code (comments do not count). Calls with a
# non-literal label or that the lint cannot parse fail, and so does finding fewer than 10 labels,
# so the lint cannot pass vacuously.
#
# Siblings: ci/switch_tripwire.sh, ci/durable_write_ordering.sh.
# Runs standalone or via ci/node-gate.sh.
set -uo pipefail
export SEAM_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

python3 - <<'PY'
import os, re, sys
root = os.environ["SEAM_ROOT"]

def strip_comments(txt):
    txt = re.sub(r'/\*.*?\*/', ' ', txt, flags=re.S)   # block comments
    txt = re.sub(r'//[^\n]*', ' ', txt)                # line comments
    return txt

# The primitive is DECLARED/DEFINED here (the signatures MaybeKill(const char*) / CrashArmedFor(const char*), and
# MaybeKill's body calling CrashArmedFor(point)); those are plumbing, not seam call sites, so skip this one file.
DEFINING = ('storage/crash_inject.hpp', 'storage/crash_inject.cpp')

def walk(subdir, exts, skip=()):
    for dp, _, fs in os.walk(os.path.join(root, subdir)):
        for f in fs:
            if f.endswith(exts):
                p = os.path.join(dp, f)
                if any(os.path.relpath(p, root).endswith(s) for s in skip):
                    continue
                yield p

CALL  = re.compile(r'\b(MaybeKill|CrashArmedFor)\s*\(\s*([^;]*?)\s*\)')  # a single (…) call
TOKEN = re.compile(r'\b(MaybeKill|CrashArmedFor)\s*\(')                  # every call-shaped occurrence
LIT   = re.compile(r'^"([a-z0-9_]+)"$')

defined, nonliteral, unparsed = set(), [], []
for path in walk('node/src', ('.cpp', '.cc', '.h', '.hpp'), skip=DEFINING):
    code = strip_comments(open(path, encoding='utf-8', errors='replace').read())
    rel = os.path.relpath(path, root)
    n_tok = len(TOKEN.findall(code))
    n_match = 0
    for m in CALL.finditer(code):
        n_match += 1
        arg = m.group(2).strip()
        lm = LIT.match(arg)
        if lm:
            defined.add(lm.group(1))
        else:
            nonliteral.append((rel, m.group(1), arg[:48]))
    if n_match < n_tok:  # a call-shaped occurrence the single-call regex could not fully parse
        unparsed.append((rel, n_tok - n_match))

fail = 0
for rel, fn, arg in nonliteral:
    print(f'FAIL: {rel}: {fn}({arg}) uses a NON-LITERAL label — this lint cannot extract it, so the seam would be '
          f'silently uncovered. Use a string-literal label, or exempt it here deliberately.')
    fail = 1
for rel, n in unparsed:
    print(f'FAIL: {rel}: {n} MaybeKill/CrashArmedFor call(s) the lint could not parse (line-split / unusual '
          f'formatting). Put the call on one line so its label is visible, or exempt it here deliberately.')
    fail = 1

if len(defined) < 10:
    print(f'FAIL: only {len(defined)} literal crash-injection labels found (expected >=10) — the MaybeKill/'
          f'CrashArmedFor enumeration is not working; refusing to pass vacuously.')
    sys.exit(1)

referenced = set()
for path in walk('node/test', ('.cpp', '.cc', '.h', '.hpp')):
    code = strip_comments(open(path, encoding='utf-8', errors='replace').read())
    for m in re.finditer(r'"([a-z0-9_]+)"', code):
        referenced.add(m.group(1))

for lbl in sorted(defined):
    if lbl not in referenced:
        print(f'FAIL: crash-injection label "{lbl}" is defined in node/src/ but REFERENCED by no (non-comment) test '
              f'code — a dead injection point. Add a scenario that arms SPECIE_KILL_AT={lbl} and asserts recovery.')
        fail = 1

if fail:
    sys.exit(1)
print(f'crash_seam_lint: OK ({len(defined)} literal injection labels, all referenced by test code)')
PY
