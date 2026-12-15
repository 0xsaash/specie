#!/usr/bin/env python3
"""Keeps the assumption interface of ModPremises explicit: nothing may join it unnoticed.

ModPremises has no in-corpus constructor, so every field is something the proof system must supply,
and a green build proves only a conditional result. Adding a field would weaken the theorems
silently, so the field count is pinned, as are the sibling assumption bundles, and every declared
obligation must still exist. It also checks the air surface and operation-selector accounting.

Exit 3 means the declared threaded obligations remain and all ledger checks passed;
exit 1 means the ledger or its pinned counts drifted.
"""
import ast
import collections
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
SRC = os.path.join(ROOT, 'formal', 'Specie', 'Machines/AuthorizationModP.lean')

EXPECTED_FIELDS = 72

SIBLING_BUNDLES = {
    'ComponentProofs':   ('formal/Specie/Block/BlockComposition.lean',      6),
    'NativeChecks':      ('formal/Specie/Block/BlockComposition.lean',     21),
    'ProtocolFormulas':  ('formal/Specie/Block/BlockComposition.lean',     10),
    'ValidParent':       ('formal/Specie/Block/BlockComposition.lean',      8),
    'RingInv':           ('formal/Specie/Block/BlockComposition.lean',      1),
    'RunAssumptions':    ('formal/Specie/Block/BlockComposition.lean',      2),
    'CryptoAssumptions': ('formal/Specie/Block/BlockComposition.lean',      3),
    'MatAssumptions':    ('formal/Specie/Block/BlockComposition.lean',      1),
    'RingWelds':         ('formal/Specie/Block/BlockComposition.lean',      1),
    'NativeBridge':      ('formal/Specie/Block/BlockComposition.lean',      3),
    'BridgeInv':         ('formal/Specie/Block/BridgeInv.lean',             9),
    'NoCbFieldEvents':   ('formal/Specie/Block/CollisionIntegration.lean',  5),
    'NoCollisionEvents': ('formal/Specie/Block/CollisionIntegration.lean', 11),
}
SIBLING_INDUCTIVES = {
    'BridgeEvidence': ('formal/Specie/Block/BridgeDispatch.lean', 4),
}

BUNDLE_OBLIGATION = (
    'modpremises_supplied_by_production',
    'Every `SatAllModP` field of `ModPremises` is required on the verifier-supplied trace. An honest-witness '
    'construction does not imply these equations for an arbitrary accepted proof. '
    'WHAT IS OWED: a written, checked argument that production\'s verified block proofs supply the bundle '
    '— i.e. that a verified block proof entails the deployed AIR is satisfied on that trace, hence every '
    'gate of it vanishes mod p, hence each field holds. '
    'WHAT IS ALREADY MECHANICAL, and is the half this gate can carry: every gate any field assumes is '
    'traceable to the deployed AIR. `air_surface()` resolves all 52 fields to their gate constants and '
    'requires each to be either identity-pinned (`Specie.Extracted.…`, which the goldens resolve by exact '
    'expression against the extracted region, failing generation on no-match or ambiguity) or a '
    'hand-written gate whose `-- GOLDEN:` line `ci/lean/check_derived_gates.py` verifies against '
    '`formal/extracted/block_tx24_all_small_gates.txt`. So no field assumes a fact outside the AIR, which '
    'is the one failure the external argument could not absorb. '
    'WHAT IS NOT MECHANICAL is the entailment itself: that a verified proof of the recursive/FRI layer '
    'means the AIR holds. That is the proof system, externally owed and circular to establish from inside '
    'this corpus. Until it is written down and checked, the audit returns CONDITIONAL and GREEN here means '
    '"all lanes pass, conditional on ModPremises". '
    'WHERE IT IS WRITTEN DOWN SO FAR: formal/docs/modpremises.md states the claim, the '
    'four steps 1-4and which of them is mechanical, and `bundle_argument()` below holds its stated '
    'figures against the surface measured here. That document is NOT a discharge: the verifying-proof step (a verifying proof '
    'entails the AIR holds) is still owed externally, and the deployed-key step (the deployed key commits to the extracted '
    'AIR) is tied by provenance rather than by a checked statement.',
)

EXTERNAL_OBLIGATIONS = {}


THREADED_OBLIGATIONS = {}


def threaded():
    found = {k: [] for k in THREADED_OBLIGATIONS}
    for d in LEAN_DIRS:
        base = os.path.join(ROOT, d)
        if not os.path.isdir(base):
            continue
        for dp, _, fns in os.walk(base):
            for f in sorted(fns):
                if not f.endswith('.lean'):
                    continue
                L = open(os.path.join(dp, f)).read().split('\n')
                thms = [(i, m.group(1)) for i, l in enumerate(L) if (m := re.match(r'theorem (\w+)', l))]
                for idx, (s, n) in enumerate(thms):
                    e = thms[idx + 1][0] if idx + 1 < len(thms) else len(L)
                    span = '\n'.join(L[s:e])
                    for name in THREADED_OBLIGATIONS:
                        if f'({name} :' in span:
                            found[name].append((os.path.join(dp, f), n, _is_conditional(name, span)))
    return found


def _is_conditional(name, span):
    return bool(re.search(r'\(' + re.escape(name) + r' : \(', span))


EXPECTED_CONDITIONAL = {}


BUNDLE = 'ModPremises t segs h E P'
PRIME_NS = 'Specie.Machines.LiftCore'
LEAN_DIRS = ('formal/Specie', 'formal/instances')


def _bundle_files():
    out = []
    for d in LEAN_DIRS:
        base = os.path.join(ROOT, d)
        if not os.path.isdir(base):
            continue
        for dp, _, fns in os.walk(base):
            for f in sorted(fns):
                if f.endswith('.lean'):
                    src = open(os.path.join(dp, f)).read()
                    if BUNDLE in src:
                        out.append((os.path.join(dp, f), src))
    return out


def binder_problems():
    bad = []
    for path, src in _bundle_files():
        opens_prime = any(PRIME_NS in m.group(0) for m in re.finditer(r'^open [^\n]*$', src, re.M))
        if not opens_prime:
            continue
        if re.search(r'^variable[^\n]*\{[^}\n]*\bP\b[^}\n]*:', src, re.M):
            continue
        parts = re.split(r'^(?=(?:theorem|lemma|def|structure|abbrev|instance)\s)', src, flags=re.M)
        for part in parts:
            if not re.search(r'\b(?:ModPremises|Owed)\b[^\n]*\bP\b', part):
                continue
            if re.search(r'[({]\s*P\s*:', part):
                continue
            m = re.match(r'^(?:theorem|lemma|def|structure|abbrev|instance)\s+(\S+)', part)
            bad.append('%s:%s' % (path, m.group(1) if m else '<prelude>'))
    return bad


def fields():
    t = open(SRC).read()
    m = re.search(r'structure ModPremises\b[^\n]*\n(.*?)\n(?=\S)', t, re.S)
    if not m:
        raise SystemExit('check_premise_obligations: could not locate `structure ModPremises` — if it was '
                         'renamed, re-point this gate rather than deleting it.')
    return re.findall(r'^\s{2}(\w+)\s*:', m.group(1), re.M)


def _decl_members(path, kind, name, member_re):
    full = os.path.join(ROOT, path)
    if not os.path.exists(full):
        raise SystemExit(f'check_premise_obligations: {path} does not exist, so `{name}` cannot be '
                         f'counted. Re-point this gate rather than deleting the entry.')
    t = open(full).read()
    m = re.search(kind + r' ' + name + r'\b[^\n]*\n(.*?)\n(?=\S)', t, re.S)
    if not m:
        raise SystemExit(f'check_premise_obligations: could not locate `{kind} {name}` in {path} — if it '
                         f'was renamed or moved, re-point this gate rather than deleting the entry. A '
                         f'silent zero here would read as "nothing to check".')
    return re.findall(member_re, m.group(1), re.M)


def sibling_bundle_fields():
    return {n: _decl_members(f, 'structure', n, r'^\s{2}(\w+)\s*:')
            for n, (f, _) in sorted(SIBLING_BUNDLES.items())}


def sibling_inductive_ctors():
    return {n: _decl_members(f, 'inductive', n, r'^\s*\|\s*(\w+)')
            for n, (f, _) in sorted(SIBLING_INDUCTIVES.items())}


def _dup_keys_in(src):
    out = {}
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict):
            name = node.targets[0].id if isinstance(node.targets[0], ast.Name) else '<anonymous>'
            keys = [k.value for k in node.value.keys if isinstance(k, ast.Constant)]
            dups = sorted({k for k, c in collections.Counter(keys).items() if c > 1})
            if dups:
                out[name] = dups
    return out


def duplicate_keys():
    return _dup_keys_in(open(os.path.abspath(__file__)).read())


OPSEL_GOLDEN = 'formal/extracted/block_tx24_op_selectors_gate_identities.tsv'
OPSEL_LIFT = 'formal/Specie/Gen/LiftOpSelectors.lean'

OPSEL_DERIVED = {
    'ogc14': 'Specie.Machines.AuthorizationModP.sat_op_bools derives it from `bools`: it is `l 4376 · (l 4376 − 1)`, pure '
             'booleanity, so assuming it would duplicate an obligation rather than add one.',
}


def _opsel_golden_roles():
    out = {}
    for line in open(os.path.join(ROOT, OPSEL_GOLDEN)).read().splitlines():
        if line.startswith('#') or not line.strip():
            continue
        parts = line.split('\t')
        if len(parts) >= 2:
            out[parts[0].strip()] = parts[1].strip()
    return out


def _opsel_lifted():
    txt = open(os.path.join(ROOT, OPSEL_LIFT)).read()
    for line in txt.splitlines():
        if line.startswith('def gates0'):
            return {a.split('.')[-1].strip(' []') for a in line.split(':=', 1)[1].split(',')}
    return set()


def _opsel_assumed():
    txt = open(SRC).read()
    i = txt.find('op_selectors_direct : SatAllModP t [')
    if i < 0:
        return None
    inner = txt[txt.index('[', i) + 1:txt.index(']', i)]
    return {a.split('.')[-1].strip() for a in inner.split(',') if a.strip()}


def _opsel_handgate():
    out = set()
    for rel in _golden_linted():
        fp = os.path.join(ROOT, 'formal', rel)
        if not os.path.exists(fp):
            continue
        src = open(fp).read()
        for m in re.finditer(r'^-- IDENTITY: \S+ (\S+)\n(?:--.*\n)*def \w+ : Gate := '
                             r'Specie\.Extracted\.OpSelectors\.(\w+)$', src, re.M):
            out.add(m.group(2))
    return out


def opsel_accounting():
    probs = []
    roles = _opsel_golden_roles()
    lifted, raw_assumed = _opsel_lifted(), _opsel_assumed()
    assumed = raw_assumed or set()
    derived = set(OPSEL_DERIVED)
    handgate = _opsel_handgate()
    for what, got in (('the identity golden', roles), ('the lift\'s gates0', lifted),
                      ('the premise\'s gate list', raw_assumed)):
        if got is None:
            continue
        if not got:
            probs.append(f'  OPSEL  parsed NOTHING from {what} — the accounting below would balance three '
                         f'empty sets. Its shape changed; re-point the parse.')
    if probs:
        return probs
    want_lift = {a for a, r in roles.items() if r == 'lift'}
    want_direct = {a for a, r in roles.items() if r == 'direct'}
    handgate &= want_direct
    if lifted != want_lift:
        probs.append(f'  OPSEL  the generated lift\'s subjects are not the golden\'s `lift` role: '
                     f'lift-only {sorted(lifted - want_lift)}, golden-only {sorted(want_lift - lifted)}. '
                     f'A subject the golden does not pin is an obligation nothing identifies; a pinned '
                     f'`lift` gate the lift omits is one a consumer cannot reach.')
    if assumed | derived | handgate != want_direct:
        probs.append(f'  OPSEL  the `direct` role does not partition into assumed + derived + hand-gate: '
                     f'unaccounted {sorted(want_direct - (assumed | derived | handgate))}, '
                     f'claimed-but-not-pinned {sorted((assumed | derived | handgate) - want_direct)}. '
                     f'An unaccounted `direct` gate is consumed by a handwritten proof with no premise '
                     f'carrying it, which is exactly how `op_selectors_direct` came to exist.')
    for overlap, why in ((lifted & assumed, 'lifted AND assumed — the same fact assumed twice'),
                         (assumed & derived, 'assumed AND derived — a derived gate re-assumed'),
                         (lifted & derived, 'lifted AND derived'),
                         (derived & handgate, 'derived AND defined as a hand gate')):
        if overlap:
            probs.append(f'  OPSEL  {sorted(overlap)} is {why}.')
    _both = sorted(assumed & handgate)
    if _both and not probs:
        print(f'  note      op_selectors: {_both} are carried BOTH by `op_selectors_direct` and by a '
              f'hand gate defined as the alias. Redundant, not unsound; retiring the field is the '
              f'route that removes it.')
    if not probs:
        print(f'  ok        op_selectors accounting: {len(lifted)} lifted, and {len(want_direct)} '
              f'direct covered by {len(assumed)} assumed / {len(derived)} derived / {len(handgate)} '
              f'hand-gate ({len(assumed & handgate)} by two routes) = {len(roles)} pinned, partitioned '
              f'(checked against the golden, the generated lift, the premise field and the '
              f'`-- IDENTITY:` lines, not against a docstring)')
    return probs


#   * a hand-written `g_<name>` carrying `-- GOLDEN: <gate>` — `ci/lean/check_derived_gates.py` requires
AIR_DUMP = 'formal/extracted/block_tx24_all_small_gates.txt'
GOLDEN_LINTER = 'ci/lean/check_derived_gates.py'


def _golden_linted():
    src = open(os.path.join(ROOT, GOLDEN_LINTER)).read()
    m = re.search(r'^FILES = \[(.*?)\]', src, re.M | re.S)
    if not m:
        return []
    return [x.strip().strip("'\"") for x in m.group(1).split(',') if x.strip()]
EXPECTED_MODP_ASSUMPTIONS = 52


def _lean_sources():
    d = os.path.join(ROOT, 'formal', 'Specie')
    return [os.path.join(dp, f) for dp, _, fns in os.walk(d) for f in sorted(fns) if f.endswith('.lean')]


def _list_defs():
    qual, short_owners = {}, {}
    for f in _lean_sources():
        ns = None
        for line in open(f).read().splitlines():
            if line.startswith('namespace '):
                ns = line.split()[1]
            m = re.match(r'^def (\w+) : List Gate :=(.*)$', line)
            if m:
                name, rhs = m.group(1), m.group(2).strip()
                if ns:
                    qual['%s.%s' % (ns, name)] = rhs
                short_owners.setdefault(name, []).append(rhs)
    out = dict(qual)
    for name, rhss in short_owners.items():
        if len(rhss) == 1:
            out[name] = rhss[0]
    return out


def _resolve_gates(expr, defs, seen=None, _ns=None):
    seen = seen or set()
    names, unresolved = set(), set()
    expr = expr.strip()
    if expr.startswith('['):
        for tok in expr.strip('[]').split(','):
            tok = tok.strip()
            if tok:
                names.add(tok)
        return names, unresolved
    for part in expr.split('++'):
        part = part.strip()
        if not part:
            continue
        cand = [part]
        if _ns and '.' not in part:
            cand.append('%s.%s' % (_ns, part))
        cand.append(part.split('.')[-1])
        key = next((c for c in cand if c in defs), cand[0])
        if key in seen:
            continue
        seen.add(key)
        if key in defs:
            n, u = _resolve_gates(defs[key], defs, seen, _ns=part.rsplit('.', 1)[0] if '.' in part else _ns)
            names |= n
            unresolved |= u
        else:
            unresolved.add(part)
    return names, unresolved


def _gate_aliases():
    qual, short_owners = {}, {}
    for f in _lean_sources():
        ns = None
        for line in open(f).read().splitlines():
            if line.startswith('namespace '):
                ns = line.split()[1]
            m = re.match(r"^def (\w+) : Gate := ([A-Za-z_][A-Za-z_0-9'.]*)\s*$", line)
            if m:
                if ns:
                    qual['%s.%s' % (ns, m.group(1))] = m.group(2)
                short_owners.setdefault(m.group(1), []).append(m.group(2))
    out = dict(qual)
    for n, v in short_owners.items():
        if len(v) == 1:
            out[n] = v[0]
    return out


def _alias_target(name, aliases, depth=0):
    seen = set()
    while depth < 8 and name not in seen:
        seen.add(name)
        nxt = aliases.get(name) or aliases.get(name.split('.')[-1])
        if nxt is None or nxt == name:
            return name
        name, depth = nxt, depth + 1
    return name


def bundle_assumptions():
    t = open(SRC).read()
    m = re.search(r'structure ModPremises\b[^\n]*\n(.*?)\n(?=\S)', t, re.S)
    if not m:
        return []
    out = []
    for chunk in re.split(r'\n(?=  \w+\s*:)', m.group(1)):
        head = (chunk.splitlines()[0] if chunk.splitlines() else '').rstrip()
        sm1 = re.match(r"  (\w+)\s*:\s*SatModP t \(?([A-Za-z0-9_.']+)", head)
        if sm1:
            out.append((sm1.group(1), [sm1.group(2)]))
            continue
        fm = re.match(r"  (\w+)\s*:\s*([A-Za-z0-9_.]+)\.(\w+) t\s*$", head)
        if not fm:
            continue
        field, struct = fm.group(1), fm.group(3)
        for f in _lean_sources():
            src = open(f).read()
            sm = re.search(r"^structure %s \(t : Trace\).*?where\n(.*?)(?=^\S)" % re.escape(struct),
                           src, re.M | re.S)
            if sm:
                gates = re.findall(r"SatModP t \(?([A-Za-z0-9_.']+)", sm.group(1))
                if gates:
                    out.append((field, gates))
                break
    return out


def modp_assumptions():
    t = open(SRC).read()
    m = re.search(r'structure ModPremises\b[^\n]*\n(.*?)\n(?=\S)', t, re.S)
    if not m:
        return []
    body = m.group(1)
    out = []
    parts = re.split(r'\n(?=  \w+\s*:)', body)
    for chunk in parts:
        fm = re.match(r'  (\w+)\s*:\s*SatAllModP t (.*)', chunk, re.S)
        if fm:
            expr = ' '.join(fm.group(2).split())
            if expr.startswith('['):
                expr = expr[:expr.index(']') + 1]
            else:
                expr = expr.split()[0]
            out.append((fm.group(1), expr))
    return out


SATMODP_NAMES = ('SatModP', 'SatAllModP')


def one_satmodp():
    probs = []
    for name in SATMODP_NAMES:
        pat = re.compile(r'^\s*(?:private\s+)?(?:def|abbrev)\s+' + name + r'\b', re.M)
        where = []
        for path in _lean_sources():
            hits = len(pat.findall(open(path, encoding='utf-8').read()))
            if hits:
                where.append((os.path.relpath(path, ROOT), hits))
        total = sum(h for _p, h in where)
        if total == 0:
            probs.append(f'`{name}` has NO definition in the corpus — it is the form every ModPremises '
                         f'field is stated in, so this check has lost its subject rather than passed')
        elif total > 1:
            probs.append(f'`{name}` is defined {total} time(s), in {[p for p, _h in where]}. It is '
                         f'AIR-independent, so a second definition is a duplicate: two distinct constants '
                         f'that are definitionally equal, which no lemma about one will satisfy for the '
                         f'other and which blinds any detector keyed on the name. Import and `export` the '
                         f'one in Specie.Lift instead')
    return probs


def air_surface():
    probs = []
    assumptions = modp_assumptions()
    if not assumptions:
        return ['  SURFACE  parsed NO SatAllModP fields out of ModPremises — the surface check would pass '
                'over an empty set. Its shape changed; re-point the parse.']
    if len(assumptions) != EXPECTED_MODP_ASSUMPTIONS:
        d = len(assumptions) - EXPECTED_MODP_ASSUMPTIONS
        probs.append(f'  SURFACE  ModPremises has {len(assumptions)} AIR-satisfaction assumption field(s), '
                     f'expected {EXPECTED_MODP_ASSUMPTIONS} ({d:+d}). Each one is a set of AIR gates taken '
                     f'on trust from production\'s verified proofs. Declare it: bump '
                     f'EXPECTED_MODP_ASSUMPTIONS and say in the ledger what the new field assumes.')
    defs = _list_defs()
    golden_ok = set()
    linted = _golden_linted()
    if not linted:
        return [f'  SURFACE  could not read the golden-linted file list out of {GOLDEN_LINTER} — its '
                f'`FILES = [...]` shape changed. Every hand-written gate would read as UNCOVERED or, worse, '
                f'the reach would be guessed. Re-point this parse.']
    for rel in linted:
        fp = os.path.join(ROOT, 'formal', rel)
        if not os.path.exists(fp):
            probs.append(f'  SURFACE  {rel} is in GOLDEN_LINTED but does not exist — check_derived_gates.py\'s '
                         f'file list and this one have diverged, so some hand-written gate may be unlinted.')
            continue
        src = open(fp).read()
        for gm in re.finditer(r'^-- GOLDEN(?:-FAMILY)?: .*\n(?:--.*\n)*def (\w+)', src, re.M):
            golden_ok.add(gm.group(1))
        # alias carries `-- IDENTITY: <region> <alias>` in place of its `-- GOLDEN:` line: the gate is
        for gm in re.finditer(r'^-- IDENTITY: \S+ \S+\n(?:--.*\n)*def (\w+)', src, re.M):
            golden_ok.add(gm.group(1))
    uncovered, unresolved_all, n_gates = {}, {}, 0
    for field, expr in assumptions:
        names, unresolved = _resolve_gates(expr, defs)
        n_gates += len(names)
        if unresolved:
            unresolved_all[field] = sorted(unresolved)
        bad_names = sorted(g for g in names
                           if not g.startswith('Specie.Extracted.') and g.split('.')[-1] not in golden_ok)
        if bad_names:
            uncovered[field] = bad_names
    for field, frags in sorted(unresolved_all.items()):
        probs.append(f'  SURFACE  `{field}` names {frags}, which resolves to no `def … : List Gate` — this '
                     f'gate cannot tell what that field assumes, so it cannot tell whether production\'s '
                     f'proofs cover it.')
    for field, names in sorted(uncovered.items()):
        probs.append(f'  SURFACE  `{field}` assumes {names}, which are neither identity-pinned — '
                     f'either named `Specie.Extracted.…` directly or defined as an alias under an '
                     f'`-- IDENTITY:` line — nor hand-written gates golden-linted against the deployed '
                     f'AIR dump ({AIR_DUMP}). The external argument — "production\'s verified proofs '
                     f'attest the AIR" — does NOT reach them.')
    if not probs:
        print(f'  ok        AIR assumption surface: {len(assumptions)} field(s) assuming {n_gates} gate(s), '
              f'every one identity-pinned or golden-linted against the deployed AIR, so the external '
              f'argument reaches all of them (what the argument itself rests on is the standing obligation)')
    aliases = _gate_aliases()
    b_uncovered, b_fields, b_gates = {}, 0, 0
    for field, gates in bundle_assumptions():
        b_fields += 1
        resolved = {_alias_target(g, aliases) for g in gates}
        b_gates += len(resolved)
        bad = sorted(g for g in resolved
                     if not g.startswith('Specie.Extracted.') and g.split('.')[-1] not in golden_ok)
        if bad:
            b_uncovered[field] = bad
    for field, names in sorted(b_uncovered.items()):
        probs.append(f'  SURFACE  bundle `{field}` assumes {names}, which are neither identity-pinned nor '
                     f'golden-linted against the deployed AIR dump ({AIR_DUMP}). The external argument '
                     f'does NOT reach them.')
    if b_fields == 0:
        probs.append('  SURFACE  parsed NO bundle or single-gate fields out of ModPremises — it has `deriv`, `mat_gates` '
                     'and their siblings, so this measured an EMPTY surface and the coverage report below '
                     'would pass over nothing. Re-point the parse.')
    if not b_uncovered and b_fields:
        print(f'  ok        bundle assumption surface: {b_fields} bundle field(s) assuming {b_gates} '
              f'gate(s) (bundles plus single-`SatModP` fields), every one identity-pinned or '
              f'golden-linted — these are assumed OUTSIDE the '
              f'`SatAllModP` surface above and were unchecked until this ran')
    probs.extend(bundle_argument(len(assumptions), n_gates))
    return probs


ARGUMENT_DOC = os.path.join(ROOT, 'formal', 'docs', 'modpremises.md')


def bundle_argument(n_fields, n_gates):
    probs = []
    if not os.path.isfile(ARGUMENT_DOC):
        return ['  ARGUMENT  formal/docs/modpremises.md is absent. BUNDLE_OBLIGATION names '
                'it as where the external argument is written down; without it the obligation has no '
                'statement at all.']
    text = open(ARGUMENT_DOC, encoding='utf-8').read()
    m = re.search(r'<!--\s*PINNED:\s*fields=(\d+)\s+gates=(\d+)\s*-->', text)
    if not m:
        return ['  ARGUMENT  the bundle-argument doc carries no `<!-- PINNED: fields=N gates=M -->` line, so '
                'nothing holds its figures to the measured surface.']
    d_fields, d_gates = int(m.group(1)), int(m.group(2))
    if (d_fields, d_gates) != (n_fields, n_gates):
        probs.append(f'  ARGUMENT  the bundle-argument doc states {d_fields} field(s) / {d_gates} gate(s); '
                     f'this run measured {n_fields} / {n_gates}. Either the surface moved and the argument '
                     f'now describes a structure that is gone, or the doc was edited away from it. Fix the '
                     f'doc and its PINNED line together.')
    if not probs:
        print(f'  ok        bundle argument: formal/docs/modpremises.md states the measured '
              f'surface ({d_fields} field(s) / {d_gates} gate(s)) and names the verifying-proof and deployed-key steps as what remains owed')
    return probs


def main():
    have = fields()
    bad = 0
    owed = 0

    pos = _is_conditional('h', 'theorem f (h : (¬ Q) → a = b) : True := trivial')
    neg = _is_conditional('h', 'theorem f (h : a = b) : True := trivial')
    if not pos or neg:
        print('  SELFCHK  the weakened-binder detector did not separate a conditional binder from an '
              'unconditional one — the WEAKENED AT counts below are not evidence')
        bad += 1
    for p in one_satmodp():
        print(f'  ONEDEF   {p}')
        bad += 1
    ctl = _dup_keys_in("A = {'x': 1, 'y': 2, 'x': 3}\n")
    if ctl.get('A') != ['x']:
        print('  SELFCHK  the duplicate-key detector did not flag a planted duplicate — it is NOT live, '
              'so the clean result below is not evidence')
        bad += 1
    for dname, dkeys in sorted(duplicate_keys().items()):
        print(f'  DUPKEY   `{dname}` defines {dkeys} more than once. Python keeps the LAST and discards the '
              f'earlier text silently, so one of those descriptions is dead. Deduplicate.')
        bad += 1


    if len(have) != EXPECTED_FIELDS:
        d = len(have) - EXPECTED_FIELDS
        print(f'  ModPremises has {len(have)} fields, expected {EXPECTED_FIELDS} ({d:+d}).')
        print(f'    {"A PREMISE WAS ADDED" if d > 0 else "A premise was removed"}. Every field is an '
              f'assumption the proof system must establish, so this changes what the block-level theorems '
              f'claim while the build stays green.')
        print(f'    Declare it: bump EXPECTED_FIELDS and, if the corpus does not discharge it, add it to '
              f'EXTERNAL_OBLIGATIONS with what would.')
        new = [f for f in have if f not in EXTERNAL_OBLIGATIONS]
        print(f'    fields now: {len(new)} undeclared + {len(have) - len(new)} declared-external')
        bad += 1

    sib_bad = 0
    for name, got in sibling_bundle_fields().items():
        want = SIBLING_BUNDLES[name][1]
        if len(got) != want:
            d = len(got) - want
            print(f'  BUNDLE    `{name}` has {len(got)} fields, expected {want} ({d:+d}). '
                  f'{"A PREMISE WAS ADDED" if d > 0 else "A premise was removed"}.')
            print(f'            It is a hypothesis of the production-facing `validBlock_*` endpoints, so '
                  f'this changes what they claim while the build stays green. Bump its entry in '
                  f'SIBLING_BUNDLES deliberately and say in the ledger what the field assumes.')
            sib_bad += 1
    for name, got in sibling_inductive_ctors().items():
        want = SIBLING_INDUCTIVES[name][1]
        if len(got) != want:
            d = len(got) - want
            print(f'  BUNDLE    `{name}` has {len(got)} constructors, expected {want} ({d:+d}). '
                  f'A new case is a new way to satisfy a hypothesis of the production endpoints.')
            sib_bad += 1
    bad += sib_bad
    if not sib_bad:
        tot = sum(len(v) for v in sibling_bundle_fields().values())
        ctors = sum(len(v) for v in sibling_inductive_ctors().values())
        print(f'  ok        sibling assumption bundles: {len(SIBLING_BUNDLES)} structure(s) holding {tot} '
              f'field(s) and {len(SIBLING_INDUCTIVES)} inductive(s) holding {ctors} constructor(s), all '
              f'at their pinned counts')

    print(f'  OWED      `{BUNDLE_OBLIGATION[0]}` — the BUNDLE, which is the standing obligation the '
          f'field-level entries below are members of, not alternatives to.')
    print(f'              {BUNDLE_OBLIGATION[1]}')
    owed += 1

    for alias in sorted(EXTERNAL_OBLIGATIONS):
        if alias not in have:
            print(f'  `{alias}` is declared an EXTERNAL OBLIGATION but is not a field of ModPremises any '
                  f'more — it was renamed or removed. Re-point or retire the declaration; leaving it makes '
                  f'this list a record of a structure that has moved on.')
            bad += 1
        else:
            print(f'  OWED      `{alias}` is a DECLARED EXTERNAL OBLIGATION — a field of ModPremises that '
                  f'the corpus does not discharge, so every block-level result over this bundle is '
                  f'CONDITIONAL on it.')
            print(f'              {EXTERNAL_OBLIGATIONS[alias]}')
            owed += 1

    th = threaded()
    for name, (want, says, where, clears) in sorted(THREADED_OBLIGATIONS.items()):
        got = th[name]
        print(f'  BLOCKING  `{name}` is an UNDISCHARGED obligation carried as a theorem argument through '
              f'{len(got)} theorem(s) — not a `ModPremises` field, so the count above does not see it.')
        print(f'              {says}')
        print(f'              DISCHARGE AT: {where}')
        print(f'              WHAT CLEARS IT: {clears}')
        if len(got) != want:
            print(f'              COUNT CHANGED: declared {want}, found {len(got)} — either a new forwarder '
                  f'joined (declare it) or one was discharged (update the count, and remove this entry when '
                  f'the last one goes).')
            bad += 1
        wantc = EXPECTED_CONDITIONAL.get(name)
        if wantc is not None:
            ncond = sum(1 for row in got if row[2])
            print(f'              WEAKENED AT: {ncond} of {len(got)} forwarder(s) take it only under a side '
                  f'condition and PROVE the complementary case (declared {wantc})')
            if ncond != wantc:
                print(f'              SHAPE CHANGED: declared {wantc} weakened forwarder(s), found {ncond} — '
                      f'a binder reverting to the unconditional statement re-ASSUMES what was proved, and '
                      f'the count above cannot see it. If the change was intended, update the declaration.')
                bad += 1
        owed += 1

    for prob in air_surface():
        print(prob)
        bad += 1

    for prob in opsel_accounting():
        print(prob)
        bad += 1

    binders = binder_problems()
    for path in binders:
        print(f'  {path} opens `{PRIME_NS}` and writes `{BUNDLE}` with a bare `P`, but neither that '
              f'declaration nor a file-level `variable` binds `P` — it resolves to `Specie.Machines.LiftCore.P`, the '
              f'FIELD PRIME, so the theorem is about a degenerate instantiation of the premise bundle '
              f'and still compiles. Bind `P` in the declaration, or add '
              f'`variable {{P : Word → Word → Word}}`.')
    bad += len(binders)

    print(f'premise obligations: {len(have)} assumption field(s), '
          f'{len(EXTERNAL_OBLIGATIONS) + 1} declared externally owed (incl. the bundle), '
          f'{len(_bundle_files())} file(s) binder-checked, {bad + owed} problem(s) '
          f'({bad} drift, {owed} declared standing)')
    rc = 1 if bad else 3 if owed else 0
    if (EXTERNAL_OBLIGATIONS or BUNDLE_OBLIGATION) and rc == 0:
        print(f'  CONTRACT  {len(EXTERNAL_OBLIGATIONS)} obligation(s) are declared and this gate was about '
              f'to return 0. ci/check_lean_proofs.sh states it blocks by design while one stands, so a '
              f'GREEN audit would be presenting an UNCONDITIONAL verdict over a standing assumption. '
              f'Either the counting above has stopped seeing the ledger, or the ledger is empty and this '
              f'check should go with it.')
        return 1
    return rc


if __name__ == '__main__':
    sys.exit(main())
