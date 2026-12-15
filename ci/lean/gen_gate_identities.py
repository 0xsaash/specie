#!/usr/bin/env python3
"""Generate stable gate identity goldens from extracted regions.

A golden gives each gate that consumers reference a stable alias, so renumbering a region's
positional gate names (gcN) does not break the Lean files that cite them. The generator finds
qualified, in-namespace and opened gate references. Role `lift` marks a gate used by a generated
field lift; `direct` marks handwritten consumers that need an identity without a lift premise.
A golden is not written if an alias still in use cannot be carried forward unambiguously.

Usage: gen_gate_identities.py <region> [<region> ...]   (or --selftest)
"""

import glob, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import colsym

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
FORMAL = os.path.join(ROOT, 'formal')
MAP = json.load(open(os.path.join(os.path.dirname(__file__), 'gate_identity_regions.json')))

DEFRE = r'^def (gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$'

def defs(text):
    return {m.group(1): m.group(2).strip() for m in re.finditer(DEFRE, text, re.M)}

def consumer_files():
    """Every Lean file a gate consumer can live in: formal/ plus the probes under ci/lean."""
    out = sorted(glob.glob(os.path.join(FORMAL, '**', '*.lean'), recursive=True))
    out += sorted(glob.glob(os.path.join(ROOT, 'ci', 'lean', '*.lean')))
    return out


def is_generated(text):
    """True for auto-generated Lean, whose gate names move with a renumber and need no alias."""
    return text.lstrip().startswith('-- AUTO-GENERATED')


def consumed(ns_short, ns_full, skip):
    """Gate names referenced by consumers in any of the three spellings."""
    names = set()
    for path in consumer_files():
        if os.path.basename(path) in skip:
            continue
        t = open(path).read()
        if is_generated(t):
            continue
        fn = os.path.relpath(path, ROOT)
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', t))
        names |= set(re.findall(re.escape(ns_full) + r'\.(gc\d+)\b', code))
        names |= set(re.findall(r'(?<![\w.])' + ns_short + r'\.(gc\d+)\b', code))
        opened = {m for o in re.findall(r'\bopen\s+([\w.\s]+)', t)
                    for m in re.findall(r'Specie\.Extracted\.(\w+)', o)}
        opened |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', t, re.M))
        if ns_short in opened:
            if len(opened) > 1:
                print(f'  !! {fn} opens {sorted(opened)} — bare `gcN` there is AMBIGUOUS; resolve by hand')
            names |= set(re.findall(r'(?<![\w.])(gc\d+)\b', code))
    return names

def existing_identities(path):
    """Reads {alias: (expression, role)} from the committed golden, expression numbered."""
    out = {}
    if not os.path.exists(path):
        return out
    space = colsym.golden_spaces()[os.path.basename(path)]
    for line in open(path, encoding='utf-8'):
        t = line.rstrip('\n')
        if t and not t.startswith('#'):
            f = t.split('\t')
            if len(f) >= 3:
                out[f[0]] = (colsym.desym(f[2], space), f[1])
    return out


def aliases_still_named(prev, ns_short, ns_full, skip, lift_text):
    """Which committed alias names a consumer still references."""
    if not prev:
        return set()
    names = set(prev)
    found = set()
    cand = [(c, ns_short in o) for c, o in _consumer_texts(skip)]
    if lift_text is not None:
        cand.append((_strip(lift_text), True))
    for code, is_open in cand:
        found |= names & set(QUAL_RE_CACHE.setdefault(
            (ns_full, ns_short), re.compile(
                r'(?:' + re.escape(ns_full) + r'|(?<![\w.])' + re.escape(ns_short) + r')\.([A-Za-z_][A-Za-z0-9_]*)'
            )).findall(code))
        if is_open:
            found |= names & set(IDENT_RE.findall(code))
        if found == names:
            break
    return found


IDENT_RE = re.compile(r'(?<![\w.])([A-Za-z_][A-Za-z0-9_]*)')
QUAL_RE_CACHE = {}
_TEXTS = {}


def _strip(t):
    return re.sub(r'--[^\n]*', '', re.sub(r'/-[\s\S]*?-/', '', t))


def _consumer_texts(skip):
    """Comment-stripped consumer texts with their opened Extracted namespaces, cached."""
    key = tuple(sorted(skip))
    if key in _TEXTS:
        return _TEXTS[key]
    out = []
    for path in consumer_files():
        if os.path.basename(path) in skip:
            continue
        t = open(path, encoding='utf-8', errors='replace').read()
        if is_generated(t):
            continue
        opened = {m for o in re.findall(r'\bopen\s+([\w.\s]+)', t)
                    for m in re.findall(r'Specie\.Extracted\.(\w+)', o)}
        opened |= set(re.findall(r'^namespace Specie\.Extracted\.(\w+)', t, re.M))
        out.append((_strip(t), opened))
    _TEXTS[key] = out
    return out


def mint_name(n, keep_name, used):
    """Alias for gate `n`: its carried-forward name, else a positional one that avoids collisions."""
    a = keep_name.get(n)
    if a is not None:
        return a
    a = f'o{n}'
    if a not in used:
        return a
    k = 0
    while f'ogc{k}' in used:
        k += 1
    return f'ogc{k}'


def selftest():
    """Checks the alias carry-forward logic without writing any golden."""
    import collections
    bad = 0

    def ck(name, got, want):
        nonlocal bad
        if got == want:
            print(f'  ok   {name}')
        else:
            print(f'  FAIL {name}: got {got!r}, want {want!r}')
            bad += 1

    shapes = collections.Counter()
    for region, spec in MAP.items():
        for a in existing_identities(os.path.join(FORMAL, 'extracted', spec['golden'])):
            shapes[re.sub(r'\d+$', '', a)] += 1
    ck('all four alias conventions are present in the goldens',
       sorted(shapes), sorted(['ogc', 'pin_gc', 'oid_fsum_lo', 'oid_fsum_hi']))

    for region in ('slo_seg_pin', 'anydel', 'op_selectors'):
        spec = MAP[region]
        ns_full, ns_short = spec['ns'], spec['ns'].split('.')[-1]
        ext = os.path.join(ROOT, spec['lean'])
        lift_path = os.path.join(FORMAL, spec['lift']) if spec['lift'] else None
        skip = {os.path.basename(ext)} | ({os.path.basename(lift_path)} if lift_path else set())
        prev = existing_identities(os.path.join(FORMAL, 'extracted', spec['golden']))
        lift_text = open(lift_path).read() if lift_path else None
        named = aliases_still_named(prev, ns_short, ns_full, skip, lift_text)
        ck(f'{region}: every committed alias is still named ({len(prev)})', sorted(named), sorted(prev))

    fake = {'ogc999999': ('(l 0)', 'direct')}
    ck('an unreferenced alias is not carried',
       aliases_still_named(fake, 'SloSeg', 'Specie.Extracted.SloSeg', set(), None), set())

    ck('a fresh mint does not reuse a carried-forward name',
       mint_name('gc104', {'gc9': 'ogc104'}, {'ogc104'}) != 'ogc104', True)
    ck('a fresh mint at a free position keeps its positional name',
       mint_name('gc104', {}, set()), 'ogc104')
    ck('a carried-forward name wins over the positional one',
       mint_name('gc7', {'gc7': 'ogc13'}, {'ogc13'}), 'ogc13')
    ck('a colliding mint takes the lowest name no alias holds',
       mint_name('gc104', {'gc9': 'ogc104'}, {'ogc104', 'ogc0', 'ogc1'}), 'ogc2')

    spec = MAP['op_structure']
    prev494 = {'ogc494': ('x', 'direct')}
    lift_p = os.path.join(FORMAL, spec['lift']) if spec['lift'] else None
    ck('a comment-only reference is not carried',
       aliases_still_named(prev494, 'OpStructure', spec['ns'],
                           {os.path.basename(os.path.join(ROOT, spec['lean']))},
                           open(lift_p).read() if lift_p else None), set())
    print(f'selftest: {bad} failure(s)')
    return 1 if bad else 0


def main():
    if '--selftest' in sys.argv:
        return selftest()
    bad = 0
    for region in sys.argv[1:]:
        if region not in MAP:
            print(f'{region}: not in gate_identity_regions.json'); bad += 1; continue
        spec = MAP[region]
        ns_full, ns_short = spec['ns'], spec['ns'].split('.')[-1]
        ext = os.path.join(ROOT, spec['lean'])
        cur = defs(open(ext).read())
        if 'lift' not in spec:
            print(f'{region}: the region table must state `lift` (a path) or `lift: null` with `no_lift_why`')
            bad += 1; continue
        lift_path = os.path.join(FORMAL, spec['lift']) if spec['lift'] else None
        if lift_path is None:
            why = spec.get('no_lift_why')
            if not why:
                print(f'{region}: `lift: null` requires `no_lift_why` — say why there is no lift'); bad += 1; continue
            print(f'  {region}: no field lift ({why}) — every identity is `direct` BY DECLARATION')
            lift_refs = set()
            _lift_text = None
        elif not os.path.exists(lift_path):
            print(f'{region}: declared lift {spec["lift"]} DOES NOT EXIST — refusing to treat that as '
                  f'"no lift", which would mark every gate `direct` and drop the lift\'s subjects')
            bad += 1; continue
        else:
            _lift_text = open(lift_path).read()
            lift_refs = set(re.findall(r'\b(gc\d+)\b', _lift_text))
        skip = {os.path.basename(ext)} | ({os.path.basename(lift_path)} if lift_path else set())
        names = consumed(ns_short, ns_full, skip) | lift_refs

        prev = existing_identities(os.path.join(FORMAL, 'extracted', spec['golden']))
        prev_expr = {a: v[0] for a, v in prev.items()}
        prev_role_of = {a: v[1] for a, v in prev.items()}
        alias_names = aliases_still_named(prev, ns_short, ns_full, skip,
                                          _lift_text if lift_path else None)
        by_expr = {}
        for _g, _e in cur.items():
            by_expr.setdefault(_e, []).append(_g)
        alias_lift = set()
        keep_name = {}
        lost = []
        for a in sorted(alias_names):
            e = prev_expr.get(a)
            if e is None:
                lost.append((a, 'not in the committed golden'))
                continue
            hit = by_expr.get(e, [])
            if len(hit) != 1:
                lost.append((a, f'its expression matches {len(hit)} gate(s) of this region now'))
                continue
            names.add(hit[0])
            keep_name[hit[0]] = a
            if prev_role_of.get(a) == 'lift' or hit[0] in lift_refs:
                alias_lift.add(hit[0])
        if lost:
            for a, why in lost[:8]:
                print(f'{region}: consumed alias `{a}` cannot be carried forward — {why}')
            print(f'{region}: {len(lost)} alias(es) in use cannot be resolved; golden NOT written '
                  f'(dropping them would be a silent narrowing)')
            bad += 1
            continue
        rows, miss = [], []
        used = set(keep_name.values())
        for n in sorted(names, key=lambda s: int(s[2:])):
            if n not in cur:
                miss.append(n); continue
            alias = mint_name(n, keep_name, used)
            used.add(alias)
            rows.append((alias, 'lift' if (n in lift_refs or n in alias_lift) else 'direct', cur[n], n))
        if miss:
            print(f'{region}: {len(miss)} consumed name(s) are not defs of this region: {miss[:6]} — wrong namespace attribution?')
            bad += 1
        rows.sort(key=lambda r: (re.sub(r'\d+$', '', r[0]),
                                 int(m.group(0)) if (m := re.search(r'\d+$', r[0])) else -1))
        if not rows:
            print(f'{region}: no consumers reference it — no golden written'); continue
        import collections as _c
        _cnt = _c.Counter(cur.values())
        _bad = [(a, _cnt[e]) for a, _r, e, _o in rows if _cnt[e] != 1]
        if _bad:
            for alias, n in _bad[:8]:
                print(f'{region}: `{alias}` expression matches {n} gate(s) of this region — '
                      f'{"AMBIGUOUS, an identity cannot be built from it" if n > 1 else "NO MATCH"}')
            print(f'{region}: {len(_bad)} unresolvable row(s); golden NOT written')
            bad += 1
            continue

        out = os.path.join(FORMAL, 'extracted', spec['golden'])
        space = colsym.golden_spaces()[spec['golden']]
        with open(out, 'w') as f:
            f.write(open(os.path.join(os.path.dirname(__file__), 'gate_identity_header.txt')).read().replace('{NS}', ns_short))
            for alias, role, expr, old in rows:
                f.write(f'# was {old}\n{alias}\t{role}\t{colsym.symize(expr, space)}\n')
        n_lift = sum(1 for r in rows if r[1] == 'lift')
        print(f'{region}: {len(rows)} identities ({n_lift} lift, {len(rows)-n_lift} direct) -> {spec["golden"]}')
    return bad

if __name__ == '__main__':
    sys.exit(1 if main() else 0)
