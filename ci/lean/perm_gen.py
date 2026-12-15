#!/usr/bin/env python3
"""Generate the Lean permutation-block equations from the production export.

Input:  formal/extracted/poseidon2_perm_equations.txt, one Poseidon2 compression block exported from
        block_tx24's real symbolic constraints.
Output: formal/Specie/Gen/GenPerm*.lean, the equations as a Lean premise structure GenPermBlock,
        with the linear layers, round constants and round schedule all read off the export.

Generation aborts unless: every non-linear node is a cube of a linear form; each equation is
a linear combination of cube atoms with no leftover linear term; every cell 0..214 is asserted once;
and the equations group into 4 full, 23 partial, 4 full rounds. Everything else is transcribed from
the export rather than interpreted. Correspondence to the hand-written spec is not asserted here: it
is proved in Lean (GenPermConnect.lean), which fails if the export differs from the spec.

Usage: perm_gen.py [--verify | --out-probe | --selftest]
"""
import os, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
EXPORT = 'formal/extracted/poseidon2_perm_equations.txt'
OUT = 'formal/Specie/Gen/GenPerm.lean'
OUT_PART = 'formal/Specie/Gen/GenPermPart.lean'
OUT_CONN = 'formal/Specie/Gen/GenPermConnect.lean'
OUT_CONN_BASE = 'formal/Specie/Gen/GenPermConnectBase.lean'
OUT_CONN_SHARDS = (['formal/Specie/Gen/GenPermConnectBeg%d.lean' % k for k in range(4)]
                   + ['formal/Specie/Gen/GenPermConnectEnd%d.lean' % k for k in range(4)]
                   + ['formal/Specie/Gen/GenPermConnectPart.lean'])
OUT_RAW = 'formal/Specie/Gen/GenPermRaw.lean'
P = 2130706433
W = 24
CONST = ('#',)

def key(at): return (0, '') if at == CONST else (1, str(at))
def frz(d): return tuple(sorted(d.items(), key=lambda kv: key(kv[0])))
def add(a, b, s=1):
    o = dict(a)
    for v, k in b.items(): o[v] = (o.get(v, 0) + s * k) % P
    return {v: k for v, k in o.items() if k}
def scale(c, o): return {v: (c * k) % P for v, k in o.items() if (c * k) % P}

class GenError(Exception): pass

def parse(path):
    nodes, eqs, outs = {}, [], []
    for line in open(path):
        if line.startswith('#') or not line.strip(): continue
        t = line.split()
        if t[0] == 'eq': eqs.append((int(t[1]), int(t[2][1:])))
        elif t[0] == 'out': outs.append((int(t[1]), int(t[2])))
        else: nodes[int(t[0][1:])] = t[2:]
    return nodes, eqs, outs

def canonicalise(nodes):
    memo, squares = {}, {}
    order = sorted(nodes)
    for nid in order:
        t = nodes[nid]; k = t[0]
        if k == 'in': v = {('in', int(t[1])): 1}
        elif k == 'cell': v = {('cell', int(t[1])): 1}
        elif k == 'const': v = {CONST: int(t[1]) % P}
        elif k == 'add': v = add(memo[int(t[1])], memo[int(t[2])])
        elif k == 'sub': v = add(memo[int(t[1])], memo[int(t[2])], -1)
        elif k == 'neg': v = scale(P - 1, memo[int(t[1])])
        elif k == 'mul':
            a, b = memo[int(t[1])], memo[int(t[2])]
            if set(a) <= {CONST}: v = scale(a.get(CONST, 0), b)
            elif set(b) <= {CONST}: v = scale(b.get(CONST, 0), a)
            elif frz(a) == frz(b): v = {('sq', frz(a)): 1}; squares[frz(a)] = True
            else:
                sq = None
                if len(b) == 1 and list(b.values()) == [1]:
                    at = next(iter(b))
                    if isinstance(at, tuple) and at[0] == 'sq' and at[1] == frz(a): sq = frz(a)
                if len(a) == 1 and list(a.values()) == [1]:
                    at = next(iter(a))
                    if isinstance(at, tuple) and at[0] == 'sq' and at[1] == frz(b): sq = frz(b)
                if sq is None: raise GenError(f'node n{nid} is a product that is not a cube of a linear form')
                v = {('cube', sq): 1}
        else: raise GenError(f'unknown node kind {k}')
        memo[nid] = v
    return memo

def lin_of(form):
    lin, cubes = {}, {}
    for at, k in form.items():
        if isinstance(at, tuple) and at[0] == 'cube': cubes[at[1]] = k
        elif isinstance(at, tuple) and at[0] == 'sq': raise GenError('a bare square outside a cube')
        else: lin[at] = k
    return lin, cubes

def stages_of(nodes, eqs):
    memo = canonicalise(nodes)
    eqs = sorted(eqs)
    if [c for c, _ in eqs] != list(range(len(eqs))):
        raise GenError('the asserted cells are not 0..n-1')
    rows = [(c, lin_of(memo[n])) for c, n in eqs]
    stages, cur, curset = [], [], None
    for c, (lin, cubes) in rows:
        s = frozenset(cubes)
        if curset is not None and s != curset:
            stages.append(cur); cur = []
        curset = s; cur.append((c, lin, cubes))
    stages.append(cur)
    shape = [len(s) for s in stages]
    if shape != [W] * 4 + [1] * 23 + [W] * 4:
        raise GenError(f'unexpected round shape {shape} (expected 4 full, 23 partial, 4 full)')
    for st in stages:
        for c, lin, cubes in st:
            if lin: raise GenError(f'equation {c} has a linear remainder outside the cubes: {lin}')
    return stages

def load_consts():
    src = open(os.path.join(ROOT, 'formal/Specie/Gen/Poseidon2Consts.lean')).read()
    import re as _re
    def rows(name):
        i = src.index(f'def {name} : List (List Nat) :=')
        body = src[i:src.index('\n\n', i)]
        return [[int(x) for x in m.split(',')] for m in _re.findall(r'\[([\d, ]+)\]', body)]
    def flat(name):
        i = src.index(f'def {name} : List Nat := [')
        return [int(x) for x in _re.search(r'\[([\d, ]+)\]', src[i:]).group(1).split(',')]
    beg, end, part = rows('beg'), rows('«end»'), flat('part')
    where = {}
    for k, r in enumerate(beg):
        for l, v in enumerate(r): where.setdefault(v % P, []).append(('begC', k, l))
    for k, v in enumerate(part): where.setdefault(v % P, []).append(('partC', k, None))
    for k, r in enumerate(end):
        for l, v in enumerate(r): where.setdefault(v % P, []).append(('endC', k, l))
    return where

def const_name(v, where):
    if v == 0: return None, None
    hits = where.get(v)
    if not hits: raise GenError(f'the export carries a constant {v} that is not a round constant of the spec tables')
    if len(hits) > 1: raise GenError(f'the constant {v} appears at several table positions {hits} — ambiguous')
    kind, k, l = hits[0]
    return (f'{kind} {k} {l}' if l is not None else f'{kind} {k}'), hits[0]

def lean_lin(form, name_of_cell, where):
    parts = []
    for at, k in sorted(form.items(), key=lambda kv: key(kv[0])):
        if at == CONST:
            nm, _ = const_name(k, where)
            parts.append(nm if nm else '(0 : K)')
        elif at[0] == 'in': parts.append(f'({k} : K) * x {at[1]}')
        else: parts.append(f'({k} : K) * {name_of_cell(at[1])}')
    return ' + '.join(parts) if parts else '0'

def emit_lean(stages, where):
    cell = lambda k: f'c (off + {k})'
    base_id, base_def = {}, []
    for st in stages:
        for b in sorted({b for _, _, cs in st for b in cs}, key=str):
            if b not in base_id:
                base_id[b] = len(base_id)
                base_def.append((base_id[b], dict(b)))
    L = []
    L.append('-- AUTO-GENERATED by ci/lean/perm_gen.py from formal/extracted/poseidon2_perm_equations.txt — DO NOT EDIT.')
    L.append('-- ONE Poseidon2 compression block as the PRODUCTION AIR states it: `q<n>` is the value a round cubes (the')
    L.append('-- round\'s input lane plus its constant, read off the export) and `GenPermBlock` is the block\'s equation set,')
    L.append('-- one field per asserted cell, in the export\'s order. Round counts, round order, constant selection, the')
    L.append('-- substitution of each asserted cell into the next round, the partial rounds\' carried state and the output')
    L.append('-- columns are all from the export. The connection to `Specie.Machines.PermFaithful.PermBlock` is proved in')
    L.append('-- `Specie/Gen/GenPermConnect.lean`; a drift in either direction fails that proof.')
    L.append('import Specie.Machines.Poseidon2Spec')
    L.append('import Mathlib.Tactic')
    L.append('set_option linter.unusedVariables false')
    L.append('set_option linter.unusedTactic false')
    L.append('set_option linter.unreachableTactic false')
    L.append('set_option linter.unnecessarySeqFocus false')
    L.append('set_option maxHeartbeats 4000000')
    L.append('-- the `q` values are opaque to the connection proof except where it unfolds them deliberately; keeping')
    L.append('-- them from being unfolded during elaboration is what keeps this file cheap to check')
    L.append('set_option maxRecDepth 4000')
    L.append('')
    L.append('namespace Specie.Gen.GenPerm')
    L.append('open Specie.Poseidon2')
    L.append('')
    L.append('-- every `q` takes the same three arguments whether or not its body reads them, so the structure below can')
    L.append('-- name them uniformly')
    L.append('')
    for n, form in base_def:
        L.append(f'def q{n} (c : Nat → K) (off : Nat) (x : St) : K := ' + lean_lin(form, cell, where))
    L.append('')
    L.append('/-- **the block\'s equations, as exported from the production AIR** -/')
    L.append('structure GenPermBlock (c : Nat → K) (off : Nat) (x : St) : Prop where')
    for st in stages:
        for cidx, lin, cubes in st:
            terms = ' + '.join(f'({k} : K) * q{base_id[b]} c off x ^ 3'
                               for b, k in sorted(cubes.items(), key=lambda kv: base_id[kv[0]]))
            L.append(f'  e{cidx} : {terms} = c (off + {cidx})')
    L.append('')
    L.append('end Specie.Gen.GenPerm')
    return '\n'.join(L) + '\n', base_id


def load_diag():
    import re as _re
    src = open(os.path.join(ROOT, 'formal/Specie/Gen/Poseidon2Consts.lean')).read()
    return [int(x) for x in _re.search(r'def diag : List Nat := \[([\d, ]+)\]', src).group(1).split(',')]

def load_sum_coeff():
    import re as _re
    src = open(os.path.join(ROOT, 'formal/Specie/Gen/Poseidon2Consts.lean')).read()
    m = _re.search(r'def sumCoeff : Nat := (\d+)', src)
    if m is None:
        raise GenError('Gen/Poseidon2Consts.lean carries no sumCoeff — regenerate it with EXTRACT_WRITE=1')
    return int(m.group(1))

def _lane(b, where, kind, k):
    nm, hit = const_name(dict(b).get(CONST, 0), where)
    if hit is None or hit[0] != kind or hit[1] != k:
        raise GenError(f'a round-{k} {kind} value adds {nm}, not a constant of that round')
    return hit[2]

def _cells(b):
    return {a[1]: v for a, v in dict(b).items() if a != CONST and a[0] == 'cell'}

def _ins(b):
    return {a[1]: v for a, v in dict(b).items() if a != CONST and a[0] == 'in'}

def decode(stages, where):
    ext = {}
    for c, lin, cubes in stages[1]:
        i = c - W
        row = {}
        for b, v in cubes.items():
            l = _lane(b, where, 'begC', 1)
            if _cells(b) != {l: 1}:
                raise GenError(f'BEG round 1 lane {i} does not cube round 0\'s cells')
            if l in row: raise GenError(f'BEG round 1 output {i} cubes lane {l} twice')
            row[l] = v
        if len(row) != W: raise GenError(f'BEG round 1 output {i} does not read all 24 lanes')
        ext[i] = [row[j] for j in range(W)]
    for i in range(W):
        if i not in ext: raise GenError('the external layer is not fully determined by BEG round 1')
    def check_full(st, kind, k, out_base, prev_base):
        for c, lin, cubes in st:
            i = c - out_base
            row = {}
            for b, v in cubes.items():
                l = _lane(b, where, kind, k)
                if prev_base is None:
                    if _ins(b) != {m: ext[l][m] for m in range(W) if ext[l][m]} or _cells(b):
                        raise GenError(f'round 0 lane {l} does not apply the external layer to the input lanes')
                elif _cells(b) != {prev_base + l: 1} or _ins(b):
                    raise GenError(f'{kind} round {k} lane {l} does not cube the previous round\'s cell')
                if l in row: raise GenError(f'{kind} round {k} output {i} cubes lane {l} twice')
                row[l] = v
            if len(row) != W: raise GenError(f'{kind} round {k} output {i} does not read all 24 lanes')
            if [row[j] for j in range(W)] != ext[i]:
                raise GenError(f'{kind} round {k} output lane {i} uses a different external-layer row')
    check_full(stages[0], 'begC', 0, 0, None)
    for k in (2, 3): check_full(stages[k], 'begC', k, k * W, (k - 1) * W)
    for k in (1, 2, 3): check_full(stages[27 + k], 'endC', k, 119 + k * W, 119 + (k - 1) * W)
    diag = load_diag()
    sum_coeff = load_sum_coeff()
    ps = {0: {i: {('cell', 3 * W + i): 1} for i in range(W)}}
    for k in range(23):
        u = {i: ({('cell', 96 + k): 1} if i == 0 else ps[k][i]) for i in range(W)}
        S = {}
        for i in range(W): S = add(S, u[i])
        SC = scale(sum_coeff, S)
        ps[k + 1] = {i: add(SC, scale(diag[i], u[i])) for i in range(W)}
    for j in range(23):
        c, lin, cubes = stages[4 + j][0]
        if c != 96 + j or len(cubes) != 1 or list(cubes.values()) != [1]:
            raise GenError(f'partial round {j} is not a single cube asserted at column 96+{j}')
        b = next(iter(cubes))
        nm, hit = const_name(dict(b).get(CONST, 0), where)
        if hit != ('partC', j, None):
            raise GenError(f'partial round {j} adds {nm}, not partC {j}')
        if {('cell', a): v for a, v in _cells(b).items()} != ps[j][0]:
            raise GenError(f'partial round {j} cubes a carried state that is not the internal-layer recursion')
    for c, lin, cubes in stages[27]:
        i = c - 119
        row = {}
        for b, v in cubes.items():
            l = _lane(b, where, 'endC', 0)
            if {('cell', a): x for a, x in _cells(b).items()} != ps[23][l]:
                raise GenError(f'END round 0 lane {l} does not read the 23rd partial state')
            if l in row: raise GenError(f'END round 0 output {i} cubes lane {l} twice')
            row[l] = v
        if len(row) != W: raise GenError(f'END round 0 output {i} does not read all 24 lanes')
        if [row[j] for j in range(W)] != ext[i]:
            raise GenError(f'END round 0 output lane {i} uses a different external-layer row')
    return ext, ps

HDR = ('-- AUTO-GENERATED by ci/lean/perm_gen.py from formal/extracted/poseidon2_perm_equations.txt — DO NOT EDIT.')

def _plform(d):
    return ' + '.join(f'({v} : K) * c (off + {a[1]})' for a, v in sorted(d.items(), key=lambda kv: kv[0][1]))

def _mform(zc, red):
    m = {}
    for a in set(zc) | set(red):
        d = zc.get(a, 0) - red.get(a, 0)
        if d % P: raise GenError('a partial-round step differs from its reduced form by a non-multiple of p')
        if d: m[a] = d // P
    return ' + '.join(f'({v} : K) * c (off + {a[1]})' for a, v in sorted(m.items(), key=lambda kv: kv[0][1]))

def emit_part(ps, diag, sum_coeff):
    L = [HDR,
         "-- The 23 partial rounds carry their state implicitly: the AIR cubes a LINEAR FORM over the block's cells,",
         "-- never a named intermediate. `pl k i` is that form for lane `i` after `k` partial rounds, and `ps_k_i`",
         "-- proves it equals the spec's `psCells` — i.e. that the AIR's carried state is the internal linear layer",
         "-- applied to the previous state with lane 0 replaced by the asserted cell.",
         'import Specie.Machines.PermFaithful', 'import Mathlib.Tactic',
         'set_option linter.unusedVariables false', 'set_option linter.unusedTactic false',
         'set_option linter.unreachableTactic false', 'set_option linter.unnecessarySeqFocus false', 'set_option maxHeartbeats 4000000', '',
         'namespace Specie.Gen.GenPermPart', 'open Specie.Poseidon2 Specie.Machines.PermFaithful',
         'variable {c : Nat → K} {off : Nat}', '',
         '/-- the modulus vanishes in `K` — the one fact the steps need beyond ring arithmetic -/',
         'theorem p_zero : (2130706433 : K) = 0 := by',
         '  have h : ((2130706433 : ℕ) : K) = ((0 : ℕ) : K) := by',
         "    rw [ZMod.natCast_eq_natCast_iff']; norm_num [Specie.Poseidon2.p]",
         '  simpa using h', '',
         '/-- one partial round, as the spec defines it: the internal layer on the previous state with lane 0',
         '    replaced by the cell the round asserts -/',
         'theorem ps_succ (k i : Nat) :', '    psCells c off (k + 1) i =',
         '      sumCoeff * fullSum (fun j => if j = 0 then c (off + 96 + k) else psCells c off k j)',
         '        + (if i = 0 then c (off + 96 + k) else psCells c off k i) * diag i := by',
         '  simp [psCells, intLin]', '',
         '/-- the asserted partial-round cells at the columns `ppart` gives -/']
    for k in range(23):
        L += [f'theorem qcell_{k} : c (off + 96 + {k}) = c (off + {96 + k}) := by congr 1 <;> omega']
    L.append('')
    for k in sorted(ps):
        for i in range(W):
            L.append(f'def pl_{k}_{i} (c : Nat → K) (off : Nat) : K := ' + _plform(ps[k][i]))
    L += ['', "/-- the internal layer's diagonal as numerals — `simp only` unfolds `diag` to a `List.getD` on the",
          '    literal table but does not evaluate it, and an unevaluated entry blocks every step below -/']
    for i in range(W):
        L += [f'theorem dg_{i} : diag {i} = ({diag[i]} : K) := by',
              '  first | rfl | norm_num [diag, cst, Specie.Gen.Poseidon2Consts.diag] | simp [diag, cst, Specie.Gen.Poseidon2Consts.diag]']
    L += ['', "/-- the internal layer's coefficient on the full state sum, as a numeral — same reason as `dg_i`:",
          '    `sumCoeff` is a cast of the extracted table entry and an unevaluated cast blocks every step -/',
          f'theorem sc : sumCoeff = ({sum_coeff} : K) := by',
          '  first | rfl | norm_num [sumCoeff, Specie.Gen.Poseidon2Consts.sumCoeff] | simp [sumCoeff, Specie.Gen.Poseidon2Consts.sumCoeff]']
    L.append('')
    for i in range(W):
        L += [f'theorem ps_0_{i} : psCells c off 0 {i} = pl_0_{i} c off := by',
              f'  simp [psCells, begCells, pl_0_{i}]']
    for k in range(23):
        PS = ', '.join(f'ps_{k}_{j}' for j in range(W))
        PL = ', '.join(f'pl_{k}_{j}' for j in range(W))
        u = {j: ({('cell', 96 + k): 1} if j == 0 else ps[k][j]) for j in range(W)}
        tz = {}
        for j in range(W):
            for a, v in u[j].items(): tz[a] = tz.get(a, 0) + v
        tl = {a: v % P for a, v in tz.items() if v % P}
        L.append(f'def tl_{k} (c : Nat → K) (off : Nat) : K := ' + (_plform(tl) if tl else '0'))
        L += [f'theorem tsum_{k} :',
              f'    fullSum (fun j => if j = 0 then c (off + 96 + {k}) else psCells c off {k} j) = tl_{k} c off := by',
              '  simp only [fullSum]', '  norm_num', f'  simp only [{PS}]',
              f'  simp only [{PL}, tl_{k}, qcell_{k}]',
              '  linear_combination (' + (_mform(tz, tl) or '0') + ') * p_zero']
        for i in range(W):
            zc = {a: sum_coeff * v for a, v in tl.items()}
            for a, v in u[i].items(): zc[a] = zc.get(a, 0) + diag[i] * v
            rw = f'  simp only [ps_{k}_{i}]' if i else None
            L += [f'theorem ps_{k+1}_{i} : psCells c off {k+1} {i} = pl_{k+1}_{i} c off := by',
                  f'  show psCells c off ({k} + 1) _ = _', '  rw [ps_succ]', f'  rw [tsum_{k}]',
                  '  norm_num'] + ([rw] if rw else []) + [
                  f'  simp only [tl_{k}, pl_{k}_{i}, pl_{k+1}_{i}, qcell_{k}, dg_{i}, sc]',
                  '  linear_combination (' + (_mform(zc, ps[k + 1][i]) or '0') + ') * p_zero']
    L += ['', 'end Specie.Gen.GenPermPart']
    return '\n'.join(L) + '\n'

G = '(config := { ground := false })'

def emit_connect(stages, ext, base_id, where, outs):
    files = {}
    CONN_IMPORTS = ['import Specie.Gen.GenPerm', 'import Specie.Gen.GenPermPart', 'import Specie.Gen.GenPermRaw',
                    'import Specie.Machines.PermFaithful', 'import Mathlib.Tactic']

    def pre(title, extra=()):
        return [HDR, title] + CONN_IMPORTS + list(extra) + [
            'set_option linter.unusedVariables false', 'set_option linter.unusedTactic false',
            'set_option linter.unreachableTactic false', 'set_option linter.unnecessarySeqFocus false', 'set_option maxHeartbeats 16000000',
            'set_option maxRecDepth 8000', '',
            'namespace Specie.Gen.GenPermConnect',
            'open Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm', '',
            'variable {c : Nat → K} {off : Nat} {x : St}', '']

    def close(L):
        return L + ['', 'end Specie.Gen.GenPermConnect']

    B = pre('-- the shared row and cell lemmas the stage shards rewrite with')
    B.append('/-- the external layer\'s rows, as the AIR carries them — each CHECKED against the spec\'s `extLin` -/')
    for i in range(W):
        rhs = ' + '.join(f'({ext[i][j]} : K) * v {j}' for j in range(W) if ext[i][j])
        B += [f'theorem extLin_row{i} (v : St) : extLin v {i} = {rhs} := by',
              '  simp only [extLin, mds4, colSum]; norm_num; ring']
    B.append('')
    B.append('/-- the round cells at the columns `pbeg` / `pend` give -/')
    for k in range(4):
        for l in range(W):
            B += [f'theorem bcell_{k}_{l} : begCells c off {k} {l} = c (off + {k * W + l}) := by',
                  '  simp only [begCells]; all_goals (congr 1 <;> omega)']
    for k in range(4):
        for l in range(W):
            B += [f'theorem ecell_{k}_{l} : endCells c off {k} {l} = c (off + {119 + k * W + l}) := by',
                  '  simp only [endCells]; all_goals (congr 1 <;> omega)']
    for j in range(23):
        B += [f'theorem pcell_{j} : c (off + 96 + {j}) = c (off + {96 + j}) := by congr 1 <;> omega']
    files[OUT_CONN_BASE] = '\n'.join(close(B)) + '\n'

    qs = lambda cubes: ', '.join(f'qsh_{base_id[b]}' for b in sorted(cubes, key=lambda b: base_id[b]))
    def lane(b, kind, k): return _lane(b, where, kind, k)
    seen_qsh = set()

    def qsh_of(b, spec, extra):
        n = base_id[b]
        if n in seen_qsh:
            raise GenError(f'q{n} appears in two stages — the shards would define qsh_{n} twice')
        seen_qsh.add(n)
        return [f'theorem qsh_{n} : q{n} c off x = {spec} := by',
                f'  simp {G} only [q{n}{extra}]; ring']

    def full_lines(name, st, goal, cellname, inner_ext=False, fr=False):
        L = []
        base = st[0][0]
        for c, lin, cubes in st:
            i = c - base
            goal_list = f'fr_row{i}, {cellname(i)}' if fr else f'fullRound, extLin_row{i}, {cellname(i)}'
            L += [f'theorem {name}_{i} (h : GenPermBlock c off x) :', '    ' + goal(i) + ' := by',
                  f'  have e := h.e{c}', f'  simp {G} only [{qs(cubes)}] at e'] + (
                  [] if (fr or not inner_ext) else [f'  simp {G} only [extLin_row{i}] at e']) + [
                  f'  simp {G} only [{goal_list}]', '  linear_combination -e']
        return L

    def stage_shard(path, title, st, qspec, fname, fgoal, fcell, inner_ext=False, fr=False):
        L = pre(title, ('import Specie.Gen.GenPermConnectBase',))
        if fr:
            L.append('/-- the full round\'s outer layer, composed: opens the row without touching the cube atoms -/')
            for i in range(W):
                rhs = ' + '.join(f'({ext[i][j]} : K) * (s {j} + rc {j}) ^ 3' for j in range(W) if ext[i][j])
                L += [f'theorem fr_row{i} (rc : Nat → K) (s : St) :',
                      f'    fullRound rc s {i} = {rhs} := by',
                      f'  simp only [fullRound, extLin_row{i}]']
            L.append('')
        L.append('/-- each cubed value of the stage, in the spec\'s shape for its round -/')
        for b in sorted({b for _, _, cs in st for b in cs}, key=lambda b: base_id[b]):
            spec, extra = qspec(b)
            L += qsh_of(b, spec, extra)
        L.append('')
        L += full_lines(fname, st, fgoal, fcell, inner_ext, fr)
        files[path] = '\n'.join(close(L)) + '\n'

    stage_shard(OUT_CONN_SHARDS[0], '-- BEG round 0: the external layer on the block\'s input lanes', stages[0],
                lambda b: (lambda l: (f'extLin x {l} + begC 0 {l}', f', extLin_row{l}'))(lane(b, 'begC', 0)),
                'beg0', lambda i: f'begCells c off 0 {i} = fullRound (begC 0) (extLin x) {i}',
                lambda i: f'bcell_0_{i}', fr=True)
    for k in (1, 2, 3):
        stage_shard(OUT_CONN_SHARDS[k], f'-- BEG round {k}', stages[k],
                    lambda b, k=k: (lambda l: (f'begCells c off {k-1} {l} + begC {k} {l}',
                                               f', bcell_{k-1}_{l}'))(lane(b, 'begC', k)),
                    f'begS{k}',
                    lambda i, k=k: f'begCells c off {k} {i} = fullRound (begC {k}) (begCells c off {k-1}) {i}',
                    lambda i, k=k: f'bcell_{k}_{i}')
    stage_shard(OUT_CONN_SHARDS[4], '-- END round 0: on the final partial-round state', stages[27],
                lambda b: (lambda l: (f'psCells c off 23 {l} + endC 0 {l}',
                                      f', Specie.Gen.GenPermPart.ps_23_{l}, Specie.Gen.GenPermPart.pl_23_{l}'))(lane(b, 'endC', 0)),
                'end0', lambda i: f'endCells c off 0 {i} = fullRound (endC 0) (psCells c off 23) {i}',
                lambda i: f'ecell_0_{i}')
    for k in (1, 2, 3):
        stage_shard(OUT_CONN_SHARDS[4 + k], f'-- END round {k}', stages[27 + k],
                    lambda b, k=k: (lambda l: (f'endCells c off {k-1} {l} + endC {k} {l}',
                                               f', ecell_{k-1}_{l}'))(lane(b, 'endC', k)),
                    f'endS{k}',
                    lambda i, k=k: f'endCells c off {k} {i} = fullRound (endC {k}) (endCells c off {k-1}) {i}',
                    lambda i, k=k: f'ecell_{k}_{i}')
    P = pre('-- the 23 partial rounds', ('import Specie.Gen.GenPermConnectBase',))
    P.append('/-- each cubed value of the export, in the spec\'s shape for its round -/')
    for j in range(23):
        b = next(iter(stages[4 + j][0][2]))
        P += qsh_of(b, f'psCells c off {j} 0 + partC {j}',
                    f', Specie.Gen.GenPermPart.ps_{j}_0, Specie.Gen.GenPermPart.pl_{j}_0')
    P.append('')
    for j in range(23):
        c, lin, cubes = stages[4 + j][0]
        P += [f'theorem part_{j} (h : GenPermBlock c off x) :',
              f'    c (off + 96 + {j}) = (psCells c off {j} 0 + partC {j}) ^ 3 := by',
              f'  have e := h.e{c}', f'  simp {G} only [{qs(cubes)}] at e',
              f'  simp {G} only [pcell_{j}]', '  linear_combination -e']
    files[OUT_CONN_SHARDS[8]] = '\n'.join(close(P)) + '\n'

    U = pre('-- The CONNECTION: every field of `Specie.Machines.PermFaithful.PermBlock` — the statement the faithfulness theorem and the\n'
            '-- whole composition are built on — proved from `Specie.Gen.GenPerm.GenPermBlock`, which is the production AIR\'s own\n'
            '-- exported equations. A drift in either direction (a layer coefficient, a round constant, the round order,\n'
            '-- which cell a round reads, the output columns) fails HERE, at build time. The per-stage bridging lemmas\n'
            '-- live in `GenPermConnectBase` / `GenPermConnect{Beg,End}0..3` / `GenPermConnectPart` (same namespace);\n'
            '-- this module assembles them.',
            ['import Specie.' + p[len('formal/Specie/'):-5].replace('/', '.')
             for p in [OUT_CONN_BASE] + list(OUT_CONN_SHARDS)])
    if sorted(i for i, _ in outs) != list(range(12)):
        raise GenError('the export does not carry all 12 returned output lanes exactly once')
    U += ['/-- the columns `emit_perm` RETURNS, as the export gives them -/',
          'def outCol : Nat → Nat']
    for i, cell in sorted(outs):
        U.append(f'  | {i} => {cell}')
    U += ['  | _ => 0', '',
          '/-- **the returned lanes ARE the twelve consecutive cells `block_word` reads at `base + 191`** — so the',
          '    output projection the faithfulness conclusion is stated over comes from the production return value,',
          '    not from a constant repeated in the Lean spec -/',
          'theorem out_cols : ∀ i, i < 12 → outCol i = 191 + i := by decide', '']
    U += ['/-- **the production AIR\'s exported equations imply the spec-shaped perm block** -/',
          'theorem gen_to_perm (h : GenPermBlock c off x) : PermBlock c off x where',
          '  beg0 := by', '    intro i hi; interval_cases i',
          '    exacts [' + ', '.join(f'beg0_{i} h' for i in range(W)) + ']',
          '  begS := by', '    intro k i hk hi; interval_cases k <;> interval_cases i',
          '    exacts [' + ', '.join(f'begS{k+1}_{i} h' for k in range(3) for i in range(W)) + ']',
          '  part := by', '    intro k hk; interval_cases k',
          '    exacts [' + ', '.join(f'part_{j} h' for j in range(23)) + ']',
          '  end0 := by', '    intro i hi; interval_cases i',
          '    exacts [' + ', '.join(f'end0_{i} h' for i in range(W)) + ']',
          '  endS := by', '    intro k i hk hi; interval_cases k <;> interval_cases i',
          '    exacts [' + ', '.join(f'endS{k+1}_{i} h' for k in range(3) for i in range(W)) + ']',
          '',
          "/-- **the export's own equations imply the spec-shaped perm block** — the composition's permutation",
          '    premise, with nothing between it and `formal/extracted/poseidon2_perm_equations.txt` but generated,',
          '    machine-checked steps -/',
          'theorem raw_to_perm (h : Specie.Gen.GenPermRaw.RawPermBlock c off x) : PermBlock c off x :=',
          '  gen_to_perm (Specie.Gen.GenPermRaw.raw_to_gen h)']
    files[OUT_CONN] = '\n'.join(close(U)) + '\n'
    return files


def _kids(t):
    k = t[0]
    if k in ('add', 'sub', 'mul'): return [int(t[1]), int(t[2])]
    if k == 'neg': return [int(t[1])]
    return []

def _cone(nodes, n, stop=()):
    seen, order, stack = set(), [], [n]
    while stack:
        m = stack.pop()
        if m in seen: continue
        seen.add(m); order.append(m)
        if m in stop: continue
        stack.extend(_kids(nodes[m]))
    return order

def canonicalise_z(nodes):
    memo = {}
    def addz(a, b, s=1):
        o = dict(a)
        for v, k in b.items(): o[v] = o.get(v, 0) + s * k
        return {v: k for v, k in o.items() if k}
    def scalez(c, o): return {v: c * k for v, k in o.items() if c * k}
    for nid in sorted(nodes):
        t = nodes[nid]; k = t[0]
        if k == 'in': v = {('in', int(t[1])): 1}
        elif k == 'cell': v = {('cell', int(t[1])): 1}
        elif k == 'const': v = {CONST: int(t[1])}
        elif k == 'add': v = addz(memo[int(t[1])], memo[int(t[2])])
        elif k == 'sub': v = addz(memo[int(t[1])], memo[int(t[2])], -1)
        elif k == 'neg': v = scalez(-1, memo[int(t[1])])
        elif k == 'mul':
            a, b = memo[int(t[1])], memo[int(t[2])]
            if set(a) <= {CONST}: v = scalez(a.get(CONST, 0), b)
            elif set(b) <= {CONST}: v = scalez(b.get(CONST, 0), a)
            else: v = {('nonlinear', nid): 1}
        else: raise GenError(f'unknown node kind {k}')
        memo[nid] = v
    return memo

def emit_raw(nodes, eqs, memo, base_id, where, ps, diag):
    def is_shaped(f):
        return any(isinstance(a, tuple) and a[0] in ('sq', 'cube') for a in f)
    tlred = {}
    for k in range(23):
        u = {j: ({('cell', 96 + k): 1} if j == 0 else ps[k][j]) for j in range(W)}
        tz = {}
        for j in range(W):
            for a, v in u[j].items(): tz[a] = tz.get(a, 0) + v
        tlred[k] = {a: v % P for a, v in tz.items() if v % P}

    ck, ct = {}, {}
    for k in range(1, 24):
        for i in range(W):
            f = frz(ps[k][i])
            for n, g in memo.items():
                if frz(g) == f: ck[n] = (k, i)
    for k in range(23):
        u = {j: ({('cell', 96 + k): 1} if j == 0 else ps[k][j]) for j in range(W)}
        tz = {}
        for j in range(W):
            for a, v in u[j].items(): tz[a] = tz.get(a, 0) + v
        f = frz({a: v % P for a, v in tz.items() if v % P})
        for n, g in memo.items():
            if frz(g) == f and n not in ck: ct[n] = k
    ckset = set(ck) | set(ct)
    red_of = lambda n: ps[ck[n][0]][ck[n][1]] if n in ck else tlred[ct[n]]
    lean_of = lambda n: (f'Specie.Gen.GenPermPart.pl_{ck[n][0]}_{ck[n][1]}' if n in ck
                         else f'Specie.Gen.GenPermPart.tl_{ct[n]}')

    def zform(n, root, memoz={}):
        key = (n, root)
        if key in memoz: return memoz[key]
        if n in ckset and n != root:
            v = dict(red_of(n))
        else:
            t = nodes[n]; kind = t[0]
            if kind == 'in': v = {('in', int(t[1])): 1}
            elif kind == 'cell': v = {('cell', int(t[1])): 1}
            elif kind == 'const': v = {CONST: int(t[1])}
            elif kind in ('add', 'sub'):
                a, b = zform(int(t[1]), root), zform(int(t[2]), root)
                sgn = 1 if kind == 'add' else -1
                v = dict(a)
                for x, c in b.items(): v[x] = v.get(x, 0) + sgn * c
                v = {x: c for x, c in v.items() if c}
            elif kind == 'neg':
                v = {x: -c for x, c in zform(int(t[1]), root).items()}
            elif kind == 'mul':
                a, b = zform(int(t[1]), root), zform(int(t[2]), root)
                if set(a) <= {CONST}: v = {x: a.get(CONST, 0) * c for x, c in b.items()}
                elif set(b) <= {CONST}: v = {x: b.get(CONST, 0) * c for x, c in a.items()}
                else: v = {('nonlinear', n): 1}
                v = {x: c for x, c in v.items() if c}
            else: raise GenError(f'unknown node kind {kind}')
        memoz[key] = v
        return v

    def mult_of(n, red):
        z = zform(n, n)
        m = {}
        for a in set(z) | set(red):
            d = z.get(a, 0) - red.get(a, 0)
            if d % P: raise GenError(f'node n{n} differs from its normalised form by a non-multiple of p')
            if d: m[a] = d // P
        return ' + '.join(
            (f'({v} : K)' if a == CONST else
             f'({v} : K) * x {a[1]}' if a[0] == 'in' else f'({v} : K) * c (off + {a[1]})')
            for a, v in sorted(m.items(), key=key)) or '0'
    L = [HDR,
         '-- The export\'s DAG, node for node: `r<n>` is the expression the production AIR built for node `n`, with',
         '-- its cells block-relative and its input lanes abstracted, exactly as the export file spells it. The',
         '-- generator does no algebra here — `raw_to_gen` proves the normalised equations of `GenPerm` from these,',
         '-- so the linear-combination-of-cubes form is CHECKED rather than trusted.',
         'import Specie.Gen.GenPerm', 'import Specie.Gen.GenPermPart', 'import Mathlib.Tactic',
         'set_option linter.unusedVariables false', 'set_option linter.unusedTactic false',
         'set_option linter.unreachableTactic false', 'set_option linter.unnecessarySeqFocus false', 'set_option maxHeartbeats 16000000',
         'set_option maxRecDepth 8000', '',
         'namespace Specie.Gen.GenPermRaw', 'open Specie.Poseidon2 Specie.Gen.GenPerm', '',
         'variable {c : Nat → K} {off : Nat} {x : St}', '',
         "/-- the asserted partial-round cells at the columns `ppart` gives -/"]
    for k in range(23):
        L.append(f'theorem qcell_{k} : c (off + 96 + {k}) = c (off + {96 + k}) := by congr 1 <;> omega')
    L.append('')
    for n in sorted(nodes):
        t = nodes[n]; k = t[0]
        if k == 'in': body = f'x {t[1]}'
        elif k == 'cell': body = f'c (off + {t[1]})'
        elif k == 'const': body = f'({t[1]} : K)'
        elif k == 'add': body = f'r{t[1]} c off x + r{t[2]} c off x'
        elif k == 'sub': body = f'r{t[1]} c off x - r{t[2]} c off x'
        elif k == 'mul': body = f'r{t[1]} c off x * r{t[2]} c off x'
        elif k == 'neg': body = f'-r{t[1]} c off x'
        else: raise GenError(f'unknown node kind {k}')
        L.append(f'def r{n} (c : Nat → K) (off : Nat) (x : St) : K := {body}')
    L += ['', '/-- **the export, verbatim**: each asserted cell equals the expression the production AIR built -/',
          'structure RawPermBlock (c : Nat → K) (off : Nat) (x : St) : Prop where']
    for cell, n in sorted(eqs):
        L.append(f'  e{cell} : r{n} c off x = c (off + {cell})')
    L += ['', "/-- the round constants as numerals: the raw DAG carries literals, the `q` definitions carry names -/"]
    kq = {}
    for f, m in sorted(base_id.items(), key=lambda kv: kv[1]):
        v = dict(f).get(CONST, 0)
        nm, _ = const_name(v, where)
        if nm is None: continue
        kq[m] = f'kq_{m}'
        L.append(f'theorem kq_{m} : {nm} = ({v} : K) := by rfl')
    L += ['', "/-- the partial rounds' carried lanes: each DAG node that IS one, tied to the flat form",
          '    `GenPermPart` proves equal to `psCells` -/']
    order = sorted(ckset, key=lambda n: (ct[n] if n in ct else ck[n][0],
                                         1 if n in ct else 0, 0 if n in ct else ck[n][1], n))
    rank = {n: i for i, n in enumerate(order)}
    for n in order:
        k = ct[n] if n in ct else ck[n][0]
        inner = [m for m in _cone(nodes, n, stop=ckset - {n}) if m == n or m not in ckset]
        deps = sorted({m for m in _cone(nodes, n, stop=ckset - {n}) if m != n and m in ckset},
                      key=lambda m: rank[m])
        names = ([f'r{m}' for m in inner] + [f'rp_{m}' for m in deps]
                 + sorted({lean_of(m) for m in deps}) + [lean_of(n)]
                 + ([f'Specie.Gen.GenPermPart.dg_{ck[n][1]}'] if n in ck else [])
                 + [f'qcell_{k - 1}' if n in ck else f'qcell_{k}'])
        L += [f'theorem rp_{n} : r{n} c off x = {lean_of(n)} c off := by',
              f'  simp only [{", ".join(names)}]',
              f'  linear_combination ({mult_of(n, red_of(n))}) * Specie.Gen.GenPermPart.p_zero']
    L += ['', '/-- each cubed value of the DAG, identified with the `q` the normalised equations name -/']
    spines, allbases, done = {}, {}, set()
    for cell, n in sorted(eqs):
        spine, bases = set(), set()
        stack = [n]
        while stack:
            m = stack.pop()
            if m in spine or m in bases: continue
            spine.add(m)
            for ch in _kids(nodes[m]):
                if nodes[m][0] == 'mul' and not is_shaped(memo[ch]): bases.add(ch)
                else: stack.append(ch)
        if spine & bases:
            raise GenError(f'equation {cell}: a cubed value is also reached outside a product')
        spines[cell] = (spine, bases)
        for b in bases: allbases[b] = frz(memo[b])
    for b in sorted(allbases):
        f = allbases[b]
        if f not in base_id:
            raise GenError(f'node n{b} is cubed but its linear form is not one the normaliser named')
        m = base_id[f]
        inner = [n for n in _cone(nodes, b, stop=ckset) if n not in ckset]
        deps = sorted({n for n in _cone(nodes, b, stop=ckset) if n in ckset})
        cone = ', '.join([f'r{n}' for n in inner] + [f'rp_{n}' for n in deps]
                         + sorted({lean_of(n) for n in deps})
                         + [f'q{m}'] + ([kq[m]] if m in kq else []))
        L += [f'theorem rb_{b} : r{b} c off x = q{m} c off x := by', f'  simp only [{cone}]',
              f'  linear_combination ({mult_of(b, dict(f))}) * Specie.Gen.GenPermPart.p_zero']
    L += ['', "/-- **the export's own equations imply the normalised ones** -/",
          'theorem raw_to_gen (h : RawPermBlock c off x) : GenPermBlock c off x where']
    for cell, n in sorted(eqs):
        spine, bases = spines[cell]
        names = ', '.join([f'r{m}' for m in _cone(nodes, n, stop=bases) if m in spine]
                          + [f'rb_{b}' for b in sorted(bases)])
        L += [f'  e{cell} := by', f'    have e := h.e{cell}', f'    simp only [{names}] at e',
              '    linear_combination e']
    L += ['', 'end Specie.Gen.GenPermRaw']
    return '\n'.join(L) + '\n'

def generate():
    nodes, eqs, outs = parse(os.path.join(ROOT, EXPORT))
    stages = stages_of(nodes, eqs)
    where = load_consts()
    text, base_id = emit_lean(stages, where)
    ext, ps = decode(stages, where)
    memo = canonicalise(nodes)
    return stages, base_id, {OUT: text, OUT_PART: emit_part(ps, load_diag(), load_sum_coeff()),
                             **emit_connect(stages, ext, base_id, where, outs),
                             OUT_RAW: emit_raw(nodes, eqs, memo, base_id, where, ps, load_diag())}

def main():
    stages, base_id, files = generate()
    if '--verify' in sys.argv:
        stale = [f for f, t in files.items()
                 if (open(os.path.join(ROOT, f)).read() if os.path.exists(os.path.join(ROOT, f)) else None) != t]
        if stale:
            print('STALE, regenerate with ci/lean/perm_gen.py: ' + ', '.join(stale)); sys.exit(1)
        print(f'generated perm equations are current: {len(stages)} stages, {len(base_id)} cubed values, '
              f'{sum(len(s) for s in stages)} equations, {len(files)} files')
        sys.exit(0)
    if '--out-probe' in sys.argv:
        import re as _re
        src = files[OUT_CONN]
        blk = _re.search(r'(def outCol : Nat → Nat\n(?:  \|.*\n)+)', src).group(1)
        thm = 'theorem out_cols : ∀ i, i < 12 → outCol i = 191 + i := by decide\n'
        hdr = 'import Mathlib.Tactic\nnamespace Specie.GenPermOutProbe\n'
        tail = 'end Specie.GenPermOutProbe\n'
        bad = blk.replace('| 5 => 196', '| 5 => 197')
        if bad == blk:
            print('the out-probe mutation did not apply — the generated projection changed shape'); sys.exit(1)
        for name, body in (('GenPermOutProbePos', blk), ('GenPermOutProbeNeg', bad)):
            open(os.path.join(ROOT, 'formal/Specie', name + '.lean'), 'w').write(hdr + body + thm + tail)
        print('wrote formal/Specie/GenPermOutProbe{Pos,Neg}.lean')
        sys.exit(0)
    if '--selftest' in sys.argv:
        import copy, re as _re
        src = open(os.path.join(ROOT, EXPORT)).read()
        def regen(mut, sc=None, dg=None):
            import tempfile
            t = tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False); t.write(mut(src)); t.close()
            global load_sum_coeff, load_diag
            keep_sc, keep_dg = load_sum_coeff, load_diag
            if sc is not None: load_sum_coeff = lambda: sc
            if dg is not None: load_diag = lambda: dg
            try:
                n, e, ou = parse(t.name)
                st = stages_of(n, e); w = load_consts()
                txt, bid = emit_lean(st, w)
                ex_, ps_ = decode(st, w)
                return (txt + emit_part(ps_, load_diag(), load_sum_coeff()) + ''.join(emit_connect(st, ex_, bid, w, ou).values())
                        + emit_raw(n, e, canonicalise(n), bid, w, ps_, load_diag()))
            except GenError as ex:
                return f'ABORT: {ex}'
            except Exception as ex:
                return f'ABORT: {type(ex).__name__}: {ex}'
            finally:
                load_sum_coeff, load_diag = keep_sc, keep_dg
        base = regen(lambda s: s)
        checks = [
            ('a round CONSTANT changed',
             lambda s: s.replace('n75 = const 149982203', 'n75 = const 149982204', 1)),
            ('a cell SUBSTITUTION changed (a round reads a different cell)',
             lambda s: s.replace('= cell 11\n', '= cell 12\n', 1)),
            ('an equation asserts a different OUTPUT cell',
             lambda s: s.replace('eq 214 ', 'eq 215 ', 1)),
            ('a linear-layer COEFFICIENT changed',
             lambda s: _re.sub(r'^n(\d+) = add (\d+) (\d+)$', lambda m: f'n{m.group(1)} = sub {m.group(2)} {m.group(3)}',
                               s, count=1, flags=_re.M)),
            ('the PARTIAL rounds\' carried state is perturbed (a round reads a different asserted cell)',
             lambda s: s.replace('= cell 96\n', '= cell 97\n', 1)),
            ('two OUTPUT lanes are swapped (the output projection)',
             lambda s: s.replace('eq 213 ', 'eqTMP ', 1).replace('eq 214 ', 'eq 213 ', 1)
                        .replace('eqTMP ', 'eq 214 ', 1)),
            ('the OUTPUT PROJECTION changes (a returned lane, with every round equation untouched)',
             lambda s: s.replace('out 5 196\n', 'out 5 197\n', 1)),
            ('a ROUND is dropped (order / count)',
             lambda s: '\n'.join(l for l in s.split('\n') if l != 'eq 100 n' + next(
                 (ln.split()[2][1:] for ln in s.split('\n') if ln.startswith('eq 100 ')), 'X'))),
        ]
        live_sc, live_dg = load_sum_coeff(), load_diag()
        table_checks = [
            ("the internal layer's SUM COEFFICIENT is dropped (sumCoeff = 1, the retired profile)",
             {'sc': 1}),
            ("the internal layer's SUM COEFFICIENT is omitted (sumCoeff = 0)", {'sc': 0}),
            ("the internal layer's SUM COEFFICIENT is perturbed by one", {'sc': live_sc + 1}),
            ("one internal DIAGONAL entry is perturbed", {'dg': [live_dg[0] + 1] + live_dg[1:]}),
        ]
        bad = 0
        for name, mut in checks:
            got = regen(mut)
            detected = got != base
            print(f'selftest: {name} → {"detected" if detected else "NOT DETECTED"}'
                  + (f' ({got.splitlines()[0][:60]})' if got.startswith('ABORT') else ''))
            bad += (not detected)
        for name, kw in table_checks:
            got = regen(lambda s: s, **kw)
            detected = got != base
            print(f'selftest: {name} → {"detected" if detected else "NOT DETECTED"}'
                  + (f' ({got.splitlines()[0][:60]})' if got.startswith('ABORT') else ''))
            bad += (not detected)
        print(f'selftest: unmutated → {"stable" if regen(lambda s: s) == base else "UNSTABLE"}')
        bad += (regen(lambda s: s) != base)
        sys.exit(1 if bad else 0)
    for f, t in files.items(): open(os.path.join(ROOT, f), 'w').write(t)
    print(f'wrote {", ".join(files)}: {len(stages)} stages, {len(base_id)} cubed values, '
          f'{sum(len(s) for s in stages)} equations')

if __name__ == '__main__':
    main()
