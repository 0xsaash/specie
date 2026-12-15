#!/usr/bin/env python3
"""Classify whether a mutation control refuted its expected theorem.

A detection requires a proof diagnostic at a source location inside the named theorem.
Timeouts, resource failures, unrelated errors, and missing declarations do not count
as detections. Attribution fails closed: ambiguous names, unresolved paths and
cross-namespace look-alikes are never credited.

Usage: judge_control.py <mutant.lean> <log> <expected-fqn> <exit-status>
       [--cwd <dir>] [--map <from>=<to>]
       judge_control.py --selftest
"""

import os
import re
import sys

CRASH = re.compile(
    r'stack overflow|timeout at|maximum number of heartbeats|maximum recursion depth'
    r'|out of memory|deep recursion|Aborting', re.I)
UNRELATED = re.compile(
    r"unknown identifier|invalid 'import'|failed to synthesize|unexpected token"
    r"|invalid field|ambiguous, possible interpretations", re.I)
PROOF = re.compile(
    r"tactic ['`][^'`]*['`] failed|['`][a-z_]+['`] tactic failed|unsolved goals|type mismatch"
    r"|application type mismatch|['`]decide['`] failed|['`]decide['`] proved|The rfl tactic"
    r"|rfl['`] failed|failed to prove"
    r"|no goals to be solved|linarith failed|omega could not", re.I)
ERRLINE = re.compile(r'^(?P<file>.*?):(?P<line>\d+):(?P<col>\d+):\s*error:\s*(?P<text>.*)$')
BOUNDARY = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure|noncomputable def|private theorem'
                      r'|/-!|/--|end |namespace |section|@\[)')


DECL = re.compile(r'^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev)\s+'
                  r'(?P<name>[A-Za-z_][A-Za-z0-9_.\x27!?]*)')
NS_OPEN = re.compile(r'^namespace\s+(?P<name>[A-Za-z_][A-Za-z0-9_.]*)')
NS_CLOSE = re.compile(r'^end\s+(?P<name>[A-Za-z_][A-Za-z0-9_.]*)')


def declarations(src_lines):
    """Lists every declaration as (fully qualified name, 1-based start line), tracking namespaces."""
    stack, out = [], []
    for i, l in enumerate(src_lines):
        mo = NS_OPEN.match(l)
        if mo:
            stack.append(mo.group('name'))
            continue
        mc = NS_CLOSE.match(l)
        if mc:
            if stack and stack[-1] == mc.group('name'):
                stack.pop()
            continue
        md = DECL.match(l)
        if md:
            short = md.group('name')
            out.append(('.'.join(stack + [short]) if stack else short, i + 1))
    return out


def span_of(src_lines, want_fqn):
    """Returns the line span of the uniquely named declaration, or a reason when none is found."""
    decls = declarations(src_lines)
    hits = [(fqn, ln) for (fqn, ln) in decls if fqn == want_fqn]
    if len(hits) > 1:
        return None, f'{want_fqn} is declared {len(hits)} times in the mutant; attribution is ambiguous'
    if not hits:
        short = want_fqn.rsplit('.', 1)[-1]
        others = sorted({fqn for (fqn, _) in decls if fqn.rsplit('.', 1)[-1] == short})
        if others:
            return None, (f'{want_fqn} has no declaration; the short name {short!r} appears as '
                          f'{", ".join(others[:3])} — refusing to credit a different namespace')
        return None, f'{want_fqn} has no declaration in the mutant, so nothing can be attributed'
    start = hits[0][1]
    lines_after = range(start, len(src_lines))
    for j in lines_after:
        if BOUNDARY.match(src_lines[j]):
            return (start, j), None
    return (start, len(src_lines)), None


def errors_of(log_text):
    """Extracts (file, line, text, raw) for every Lean error line in a log."""
    out = []
    for l in log_text.splitlines():
        m = ERRLINE.match(l.strip())
        if m:
            out.append((m.group('file'), int(m.group('line')), m.group('text'), l.strip()))
    return out


def resolve(path, cwd, mapping):
    """Resolves a diagnostic path to an absolute path, or None when it cannot be resolved."""
    if not path:
        return None
    if mapping:
        src, dst = mapping
        if path.startswith(src):
            path = dst + path[len(src):]
    if not os.path.isabs(path):
        if not cwd:
            return None
        path = os.path.join(cwd, path)
    return os.path.realpath(os.path.normpath(path))


def same_file(a, b, cwd='', mapping=None):
    """Tells whether two diagnostic paths denote the same file, by resolution and never by basename."""
    ra, rb = resolve(a, cwd, mapping), resolve(b, cwd, mapping)
    return ra is not None and rb is not None and ra == rb


def judge(mutant_src, log_text, want_fqn, status, mutant_path='', cwd='', mapping=None):
    """Returns a (verdict, reason) pair saying whether the log shows the named theorem refuted."""
    try:
        st = int(status)
    except (TypeError, ValueError):
        return ('CRASH', f'exit status {status!r} is not a number - the caller did not pass one')
    if st == 124:
        return ('CRASH', 'killed by the control timeout (124) - a mutation that diverges tests nothing')
    if st >= 128:
        return ('CRASH', f'killed by signal {st - 128} (exit {st})')
    if st == 0:
        return ('INCONCLUSIVE', 'the run SUCCEEDED, so nothing was refuted')
    m = CRASH.search(log_text)
    if m:
        return ('CRASH', f'resource failure in the log ({m.group(0)!r}) - it tests nothing in this state')
    errs = errors_of(log_text)
    for _f, _ln, text, raw in errs:
        if UNRELATED.search(text):
            return ('UNRELATED', f'the mutant file is broken, not refuted: {raw[:150]}')
    for _f, _ln, text, raw in errs:
        m2 = re.search(r"unknown constant '([^']+)'", text)
        if m2 and m2.group(1) != want_fqn:
            return ('UNRELATED', f'an unrelated declaration went missing: {raw[:150]}')
    span, why = span_of(mutant_src.splitlines(), want_fqn)
    if span is None:
        return ('INCONCLUSIVE', why)
    lo, hi = span
    if not mutant_path:
        return ('INCONCLUSIVE', 'no mutant path was supplied, so no diagnostic can be attributed')
    in_mutant = [e for e in errs if same_file(e[0], mutant_path, cwd, mapping)]
    elsewhere = [e for e in errs if not same_file(e[0], mutant_path, cwd, mapping)]
    unresolved = [e for e in errs if resolve(e[0], cwd, mapping) is None]
    inside = [(ln, t, raw) for (_f, ln, t, raw) in in_mutant if lo <= ln <= hi and PROOF.search(t)]
    if inside:
        ln, t, _ = inside[0]
        return ('DETECTED', f'{want_fqn} no longer proves (line {ln}, within [{lo},{hi}]): {t[:90]}')
    if unresolved and not in_mutant:
        return ('INCONCLUSIVE',
                f'a diagnostic path could not be resolved (relative, with no --cwd recorded): '
                f'{unresolved[0][3][:120]}')
    if elsewhere and not in_mutant:
        return ('INCONCLUSIVE',
                f'every diagnostic is in ANOTHER file, not {mutant_path}: {elsewhere[0][3][:120]}')
    anyproof = [raw for (_f, _ln, t, raw) in in_mutant if PROOF.search(t)]
    if anyproof:
        return ('INCONCLUSIVE',
                f'proof errors exist but NONE inside {want_fqn} [{lo},{hi}] - the break is elsewhere: '
                f'{anyproof[0][:120]}')
    if not errs:
        return ('INCONCLUSIVE', f'exit {st} with no Lean error lines at all')
    return ('INCONCLUSIVE', f'no proof diagnostic anywhere; first error: {errs[0][3][:120]}')


MUT = '/tmp/m.lean'
SRC = """namespace X

theorem alpha : True := by
  trivial

theorem beta : 1 = 1 := by
  decide

theorem gamma : 2 = 2 := rfl

end X

namespace A

theorem target : 3 = 3 := by
  decide

end A

namespace B

theorem target : 4 = 4 := by
  decide

end B
"""


def selftest():
    f = MUT
    o = '/tmp/other.lean'
    cases = [
        ('timeout status', f'{f}:7:2: error: unsolved goals', 'X.beta', 124, 'CRASH'),
        ('signal', '', 'X.beta', 137, 'CRASH'),
        ('resource text', f'{f}:7:2: error: (deterministic) timeout at `whnf`', 'X.beta', 1, 'CRASH'),
        ('success', '', 'X.beta', 0, 'INCONCLUSIVE'),
        ('unknown dependency THEN missing expected',
         f"{f}:7:2: error: unknown identifier 'Specie.Missing'\n"
         f"{f}:30:14: error: unknown constant 'X.beta'", 'X.beta', 1, 'UNRELATED'),
        ('only the expected declaration missing',
         f"{f}:30:14: error: unknown constant 'X.beta'", 'X.beta', 1, 'INCONCLUSIVE'),
        ('proof error in the WRONG theorem',
         f"{f}:4:2: error: tactic 'trivial' failed", 'X.beta', 1, 'INCONCLUSIVE'),
        ('proof error INSIDE the expected theorem',
         f"{f}:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1, 'DETECTED'),
        ('term-mode proof error inside the expected theorem',
         f"{f}:10:25: error: type mismatch", 'X.gamma', 1, 'DETECTED'),
        ('nonzero with no errors', 'some noise', 'X.beta', 1, 'INCONCLUSIVE'),
        ('bad status', '', 'X.beta', 'oops', 'CRASH'),
        ('WRONG FILE at a matching line',
         f"{o}:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1, 'INCONCLUSIVE'),
        ('WRONG NAMESPACE, same short name',
         f"{f}:16:2: error: tactic 'decide' failed for proposition", 'B.target', 1, 'INCONCLUSIVE'),
        ('right namespace, same short name',
         f"{f}:23:2: error: tactic 'decide' failed for proposition", 'B.target', 1, 'DETECTED'),
        ('unqualified request when the name is namespaced',
         f"{f}:7:2: error: tactic 'decide' failed for proposition", 'beta', 1, 'INCONCLUSIVE'),
        ('SAME BASENAME in another directory',
         "/tmp/other-run/m.lean:7:2: error: tactic 'decide' failed for proposition",
         'X.beta', 1, 'INCONCLUSIVE'),
        ('RELATIVE path with no recorded cwd',
         "m.lean:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1, 'INCONCLUSIVE'),
    ]
    extra = [
        ('RELATIVE path resolved against the recorded cwd',
         "m.lean:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1, 'DETECTED',
         '/tmp', None),
        ('relative path resolved against the WRONG cwd',
         "m.lean:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1, 'INCONCLUSIVE',
         '/tmp/elsewhere', None),
        ('explicit cross-machine MAPPING',
         "/remote/box/m.lean:7:2: error: tactic 'decide' failed for proposition", 'X.beta', 1,
         'DETECTED', '', ('/remote/box', '/tmp')),
    ]
    bad = 0
    for name, log, want, st, expect in cases:
        got, why = judge(SRC, log, want, st, MUT)
        ok = got == expect
        bad += 0 if ok else 1
        print(f"  {'ok  ' if ok else 'FAIL'} {name}: {got} (want {expect})"
              f"{'' if ok else ' - ' + why}")
    for name, log, want, st, expect, cwd, mapping in extra:
        got, why = judge(SRC, log, want, st, MUT, cwd, mapping)
        ok = got == expect
        bad += 0 if ok else 1
        print(f"  {'ok  ' if ok else 'FAIL'} {name}: {got} (want {expect})"
              f"{'' if ok else ' - ' + why}")
    total = len(cases) + len(extra)
    print(f"selftest: {total - bad}/{total} cases as expected")
    return 1 if bad else 0


def main():
    if len(sys.argv) == 2 and sys.argv[1] == '--selftest':
        return selftest()
    args = sys.argv[1:]
    cwd, mapping = '', None
    out = []
    i = 0
    while i < len(args):
        if args[i] == '--cwd' and i + 1 < len(args):
            cwd = args[i + 1]; i += 2
        elif args[i] == '--map' and i + 1 < len(args):
            if '=' not in args[i + 1]:
                print('--map takes FROM=TO')
                return 2
            src, dst = args[i + 1].split('=', 1)
            mapping = (src, dst); i += 2
        else:
            out.append(args[i]); i += 1
    if len(out) != 4:
        print(__doc__)
        return 2
    mutant, log, want, status = out
    try:
        src = open(mutant).read()
    except OSError:
        src = ''
    try:
        txt = open(log).read()
    except OSError:
        txt = ''
    verdict, why = judge(src, txt, want, status, mutant, cwd, mapping)
    print(f'{verdict}: {why}')
    return 0 if verdict == 'DETECTED' else 1


if __name__ == '__main__':
    sys.exit(main())
