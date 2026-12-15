#!/usr/bin/env python3
"""Rewrite positional gate names to identity aliases in the formal sources.

Covers every region that has a golden, in all three spellings a gate can be named by: qualified
with `Extracted.`, qualified by region only, and a bare `gcN`. A bare `gcN` is rewritten only when
the file opens or is in exactly one Extracted namespace and the alias exists in that region's
golden.
Anything else is reported and left alone, never guessed. Generated modules are skipped.
Usage: rename_to_identities.py (no arguments; rewrites files under formal/Specie in place)
"""
import json, os, re, sys
ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
FORMAL = os.path.join(ROOT, 'formal')
MAP = json.load(open(os.path.join(os.path.dirname(__file__), 'gate_identity_regions.json')))

def aliases(golden, lean_path=None):
    """Maps each `gcN` to its alias, from the module's `_at` theorems or the golden."""
    out = {}
    if lean_path:
        src = open(os.path.join(ROOT, lean_path), encoding='utf-8').read()
        for m in re.finditer(r'^theorem (\w+)_at : \w+ = (gc\d+) := rfl$', src, re.M):
            out[m.group(2)] = m.group(1)
        if out:
            return out
    for line in open(os.path.join(FORMAL, 'extracted', golden)):
        if line.startswith('ogc'):
            name = line.split('\t')[0]
            out[name[1:]] = name
    print(f'  {golden}: no `_at` theorems found; mapped by alias spelling, which assumes every alias '
          f'sits at the position it is named for')
    return out


def mask(txt):
    """Returns the text with comments blanked, preserving length so offsets still match."""
    out, i, depth = list(txt), 0, 0
    n = len(txt)
    while i < n:
        if txt.startswith('/-', i):
            depth += 1; out[i] = out[i + 1] = ' '; i += 2; continue
        if txt.startswith('-/', i) and depth:
            depth -= 1; out[i] = out[i + 1] = ' '; i += 2; continue
        if depth:
            if txt[i] != '\n':
                out[i] = ' '
            i += 1; continue
        if txt.startswith('--', i):
            while i < n and txt[i] != '\n':
                out[i] = ' '; i += 1
            continue
        i += 1
    return ''.join(out)


def sub_outside_comments(text, pattern, repl):
    """Applies `repl` to matches outside comments; returns the new text and the count."""
    probe = mask(text)
    out, last, k = [], 0, 0
    for m in re.finditer(pattern, probe):
        out.append(text[last:m.start()])
        out.append(repl(m))
        last = m.end(); k += 1
    out.append(text[last:])
    return ''.join(out), k


def main():
    by_ns = {}
    skip = set()
    for r, spec in MAP.items():
        by_ns[spec['ns'].split('.')[-1]] = aliases(spec['golden'], spec.get('lean'))
        skip.add(os.path.basename(spec['lean']))
        if spec['lift']: skip.add(os.path.basename(spec['lift']))
    total, touched, notes, generated = 0, {}, [], []
    for dp, _, fns in os.walk(os.path.join(FORMAL, 'Specie')):
        for fn in sorted(fns):
            if not fn.endswith('.lean') or fn in skip: continue
            path = os.path.join(dp, fn)
            t = orig = open(path).read()
            if 'AUTO-GENERATED' in t.split('\n', 1)[0]:
                generated.append(fn)
                continue
            n = 0
            def _q(m):
                ns, g = m.group(2), m.group(3)
                return m.group(1) + ns + '.' + by_ns.get(ns, {}).get(g, g)
            t, n = sub_outside_comments(
                t, r'(?<![\w.])((?:Specie\.)?(?:Extracted\.)?)(' + '|'.join(map(re.escape, by_ns)) + r')\.(gc\d+)\b', _q)
            ext = set(re.findall(r'^\s*open\s+[^\n]*?Specie\.Extracted\.(\w+)', t, re.M))
            ext |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', t, re.M))
            mine = ext & set(by_ns)
            if mine:
                if len(ext) > 1:
                    notes.append(f'{fn}: opens {sorted(ext)} — bare `gcN` AMBIGUOUS, left alone')
                else:
                    al = by_ns[next(iter(mine))]
                    def sub(m):
                        return al.get(m.group(1), m.group(1))
                    t, _ = sub_outside_comments(t, r'(?<![\w.])(gc\d+)\b', sub)
                    n += sum(1 for g in re.findall(r'(?<![\w.])(gc\d+)\b', mask(orig)) if g in al)
            if t != orig:
                open(path, 'w').write(t); touched[fn] = n; total += n
    for f, c in sorted(touched.items()): print(f'  {f}: {c} refs')
    for s in notes: print(f'  !! {s}')
    if generated:
        print(f'  .. {len(generated)} AUTO-GENERATED module(s) left alone (regenerated, not migrated): '
              f'{", ".join(generated)}')
    print(f'{len(touched)} file(s), {total} references renamed')
    return 0

if __name__ == '__main__':
    sys.exit(main())
