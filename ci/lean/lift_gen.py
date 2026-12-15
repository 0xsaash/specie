#!/usr/bin/env python3
"""Generate Lean lifts from modular gate equations to integer equalities.

Each gate is factored and its terms are bounded using canonical cells, boolean facts,
and selector facts. A term without a proven bound is reported as an explicit range
obligation. The generator reads extracted Lean gates and checks its translation
against the extraction goldens.

The module provides the expression parser, interval analysis (`Facts`), and the Lean
emission routines; lift_regions.py drives it over the concrete regions.
"""

import re, sys, json, os
import colsym

P = 2130706433
ROOT = os.path.join(os.path.dirname(__file__), '..', '..', 'formal')

class Tok:
    """Character-level tokenizer over a gate expression string."""
    def __init__(self, s): self.s = s; self.i = 0
    def peek(self):
        while self.i < len(self.s) and self.s[self.i] == ' ': self.i += 1
        return self.s[self.i] if self.i < len(self.s) else None
    def take(self, n=1):
        self.peek(); r = self.s[self.i:self.i+n]; self.i += n; return r
    def ident(self):
        self.peek(); m = re.match(r'[A-Za-z_]+', self.s[self.i:]); self.i += len(m.group(0)); return m.group(0)
    def number(self):
        self.peek(); m = re.match(r'\d+', self.s[self.i:]); self.i += len(m.group(0)); return int(m.group(0))

def parse_expr(t):
    a = parse_term(t)
    while t.peek() in ('+', '-'):
        op = t.take(); b = parse_term(t)
        a = ('add' if op == '+' else 'sub', a, b)
    return a
def parse_term(t):
    a = parse_atom(t)
    while t.peek() == '*':
        t.take(); b = parse_atom(t); a = ('mul', a, b)
    return a
def parse_atom(t):
    c = t.peek()
    if c == '(':
        t.take(); e = parse_expr(t); assert t.take() == ')'; return e
    if c.isdigit(): return ('const', t.number())
    name = t.ident()
    if name in ('TRANS', 'FIRST', 'LAST'): return ('sel', name)
    assert t.take() == '['; col = t.number(); assert t.take() == ']'
    return ('cell', name, col)
def parse(s): return parse_expr(Tok(s))

def lean(e):
    """Renders an AST in the extractor's Lean form."""
    k = e[0]
    if k == 'cell': return f'({"pub_" if e[1] == "pub" else e[1]} {e[2]})'
    if k == 'const': return f'({e[1]})'
    if k == 'sel': return e[1]
    op = {'add': '+', 'sub': '-', 'mul': '*'}[k]
    return f'({lean(e[1])} {op} {lean(e[2])})'

class Facts:
    """Known facts about cells on a row: canonical bounds, boolean columns, and column ranges."""
    def __init__(self, bool_cols, pp_bool_cols, pp_small, pub_ranges, dranges=None):
        self.bool_cols = set(bool_cols); self.pp_bool = set(pp_bool_cols); self.pp_small = dict(pp_small); self.pub = dict(pub_ranges)
        self.dranges = dict(dranges or {})
        self.excl = [(4378, 4380)]
        self.atmost1 = [(2954, 2955, 2969, 4374, 4376)]
        self.gated = {514: [2, 39, 3]}
        for c in list(range(4958, 5000)) + list(range(533, 538)): self.gated[c] = [8]
        self.active_gate = None
        self.gprange = {(5391, 39): (0, 65535), (5392, 39): (0, 16383), (5391, 3): (0, 65535), (5392, 3): (0, 16383),
                        (0, 7): (0, 65535), (1, 7): (0, 65535)}
        self.grange = {(3960, 2963): (0, 65535), (3961, 2963): (0, 65535), (2658, 2963): (0, 65535), (2659, 2963): (0, 65535),
                       (2975, 3444): (0, 65535), (2976, 3444): (0, 65535), (2966, 2959): (0, 1),
                       (4827, 2963): (0, 32), (4828, 2963): (0, 32),
                       (1759, 4377): (0, 65535), (1760, 4377): (0, 65535),
                       (5864, 2963): (0, 65535), (5865, 2963): (0, 65535)}
        for c in range(551, 560): self.grange[(c, 2963)] = (0, 0)
        self.gpub = {(118, 3444): (0, 65535), (119, 3444): (0, 65535)}
        self.active_msel = None
        self.active_msels = set()
        self.sig = False
        self.sig_pp01 = {53, 54, 55, 56, 58, 59, 61, 62}
        _blk = colsym.vocab('block')[0]
        self.sig_bools = {_blk['c_MB_IS_REAL']}
        self.sig_gated = {_blk['c_XM_BIT']: [56]}
    def interval(self, e):
        k = e[0]
        if k == 'const': return (e[1], e[1])
        if k == 'sel': return (0, 1)
        if k == 'cell':
            kind, col = e[1], e[2]
            if kind in ('l', 'n'):
                cands = [(0, P - 1)]
                if col in self.bool_cols: cands.append((0, 1))
                if self.sig and col in self.sig_bools: cands.append((0, 1))
                if self.sig and kind == 'l' and col in self.sig_gated and self.active_gate in self.sig_gated[col]: cands.append((0, 1))
                if col in self.dranges: cands.append(self.dranges[col])
                if kind == 'l' and col in self.gated and self.active_gate in self.gated[col]: cands.append((0, 1))
                if kind == 'l' and (col, self.active_gate) in self.gprange: cands.append(self.gprange[(col, self.active_gate)])
                if kind == 'l' and (col, self.active_msel) in self.grange: cands.append(self.grange[(col, self.active_msel)])
                for sel in self.active_msels:
                    if kind == 'l' and (col, sel) in self.grange: cands.append(self.grange[(col, sel)])
                return (max(c[0] for c in cands), min(c[1] for c in cands))
            if kind in ('lp', 'np'):
                if col in self.pp_bool or (self.sig and col in self.sig_pp01): return (0, 1)
                if col in self.pp_small: return self.pp_small[col]
                return (0, P - 1)
            if kind in ('pub', 'pub_'):
                if col in self.pub: return self.pub[col]
                if (col, self.active_msel) in self.gpub: return self.gpub[(col, self.active_msel)]
                for sel in self.active_msels:
                    if (col, sel) in self.gpub: return self.gpub[(col, sel)]
                return (0, P - 1)
        lo = hi = 0
        for mono, coeff in expand(e).items():
            mlo, mhi = 1, 1
            for atom in mono:
                alo, ahi = self.interval(atom)
                c = [mlo*alo, mlo*ahi, mhi*alo, mhi*ahi]; mlo, mhi = min(c), max(c)
            c = [coeff*mlo, coeff*mhi]; lo += min(c); hi += max(c)
        return (lo, hi)
    def bounded(self, e):
        lo, hi = self.interval(e)
        if -P < lo and hi < P: return True
        keys = sorted(split_keys(e, self))
        if not keys or len(keys) > 8: return False
        import itertools
        rng = [(k, c) for (k, c) in keys if k in ('l', 'n') and c in self.dranges and self.dranges[c] != (0, 1) and small_range(self.dranges[c])]
        bools = [k for k in keys if k not in rng]
        domains = [(0, 1)] * len(bools) + [tuple(range(self.dranges[c][0], self.dranges[c][1] + 1)) for (_, c) in rng]
        allkeys = bools + rng
        for vals in itertools.product(*domains):
            sub = dict(zip(allkeys, vals))
            dead = any(sub.get((k, a)) == 1 and sub.get((k, b)) == 1 for (a, b) in self.excl for k in ('l', 'n'))
            dead = dead or any(sum(1 for c in grp if sub.get((k, c)) == 1) > 1 for grp in self.atmost1 for k in ('l', 'n'))
            if dead: continue
            self.active_msels = {c for (k, c), v in sub.items() if k == 'l' and v == 1 and any(s == c for (_, s) in self.grange)}
            lo, hi = self.interval(substitute(e, sub))
            self.active_msels = set()
            if not (-P < lo and hi < P): return False
        return True

def expand(e):
    k = e[0]
    if k == 'const': return {(): e[1]} if e[1] != 0 else {}
    if k in ('cell', 'sel'): return {(e,): 1}
    a = expand(e[1]); b = expand(e[2])
    out = {}
    if k in ('add', 'sub'):
        for m, c in a.items(): out[m] = out.get(m, 0) + c
        for m, c in b.items(): out[m] = out.get(m, 0) + (c if k == 'add' else -c)
    else:
        for m1, c1 in a.items():
            for m2, c2 in b.items():
                m = tuple(sorted(m1 + m2)); out[m] = out.get(m, 0) + c1 * c2
    return {m: c for m, c in out.items() if c != 0}

def split_keys(e, facts):
    keys = set()
    for kind, col in nonlinear_cells(e):
        if kind in ('l', 'n') and (col in facts.bool_cols or (col in facts.dranges and (facts.dranges[col] == (0, 1) or small_range(facts.dranges[col])))): keys.add((kind, col))
        if kind == 'l' and col in facts.gated and facts.active_gate in facts.gated[col]: keys.add((kind, col))
        if kind in ('lp', 'np') and (col in facts.pp_bool or (facts.sig and col in facts.sig_pp01)): keys.add((kind, col))
        if facts.sig and kind in ('l', 'n') and col in facts.sig_bools: keys.add((kind, col))
        if facts.sig and kind == 'l' and col in facts.sig_gated and facts.active_gate in facts.sig_gated[col]: keys.add((kind, col))
    def walk(x, inprod):
        if x[0] == 'sel' and inprod: keys.add(('sel', x[1]))
        elif x[0] == 'mul': walk(x[1], True); walk(x[2], True)
        elif x[0] in ('add', 'sub'): walk(x[1], inprod); walk(x[2], inprod)
    walk(e, False)
    return keys

def small_range(r):
    return r[1] - r[0] <= 3

def substitute(e, sub):
    k = e[0]
    if k == 'cell':
        return ('const', sub[(e[1], e[2])]) if (e[1], e[2]) in sub else e
    if k == 'sel':
        return ('const', sub[('sel', e[1])]) if ('sel', e[1]) in sub else e
    if k == 'const': return e
    return (k, substitute(e[1], sub), substitute(e[2], sub))

def factors(e):
    if e[0] == 'mul': return factors(e[1]) + factors(e[2])
    return [e]

def cells_in(e, acc=None):
    acc = set() if acc is None else acc
    if e[0] == 'cell': acc.add((e[1], e[2]))
    elif e[0] in ('add', 'sub', 'mul'): cells_in(e[1], acc); cells_in(e[2], acc)
    return acc

def nonlinear_cells(e, acc=None, inprod=False):
    acc = set() if acc is None else acc
    k = e[0]
    if k == 'cell':
        if inprod: acc.add((e[1], e[2]))
    elif k == 'mul':
        if e[1][0] == 'const': nonlinear_cells(e[2], acc, inprod)
        elif e[2][0] == 'const': nonlinear_cells(e[1], acc, inprod)
        else:
            for side in (e[1], e[2]): nonlinear_cells(side, acc, True)
    elif k in ('add', 'sub'):
        nonlinear_cells(e[1], acc, inprod); nonlinear_cells(e[2], acc, inprod)
    return acc

def plan_gate(body, facts):
    """Plans a gate's lift, returning its factors and gating selector or a failure reason."""
    e = parse(body)
    fs = factors(e)
    msels = [None] + sorted({f[2] for f in fs if f[0] == 'cell' and f[1] == 'l' and any(s == f[2] for (_, s) in facts.grange)})
    lp_factors = {f[2] for f in fs if f[0] == 'cell' and f[1] == 'lp'}
    for msel in msels:
        gsels = {s for ss in facts.gated.values() for s in ss} | {s for (_, s) in facts.gprange}
        if facts.sig: gsels |= {s for ss in facts.sig_gated.values() for s in ss}
        for sel in [None] + sorted(gsels & lp_factors):
            facts.active_gate = sel; facts.active_msel = msel
            plan = []
            ok = True
            for f in fs:
                if facts.bounded(f): plan.append(('bounded', f))
                else: ok = False; reason = f'factor not bounded: {lean(f)} interval {facts.interval(f)}'; break
            if ok:
                facts.active_gate = None; facts.active_msel = None
                return ('ok', plan, sel, msel)
    facts.active_gate = None; facts.active_msel = None
    return ('fail', reason, None, None)

def hyp_lines(fs_cells, facts, ctx):
    lines = []
    for kind, col in sorted(fs_cells):
        key = (kind, col)
        if key in ctx: continue
        ctx.add(key)
        if kind == 'l':
            lines.append(f'  have hc_l{col} := C.main r {col}')
            if facts.sig and col in facts.sig_bools: lines.append(f'  have hb_l{col} := S.b{col} r hr; have hr_l{col} := b01_range hb_l{col}')
            elif facts.sig and col in facts.sig_gated and facts.active_gate in facts.sig_gated[col]:
                lines.append(f'  have hb_l{col} := S.gb{col} r hr hgate; have hr_l{col} := b01_range hb_l{col}')
            elif col in facts.bool_cols: lines.append(f'  have hb_l{col} := B.b {col} (by decide) r hr; have hr_l{col} := b01_range hb_l{col}')
            elif col in facts.gated and facts.active_gate in facts.gated[col]:
                lines.append(f'  have hb_l{col} := D.gb {col} {facts.active_gate} (by decide) r hr hgate; have hr_l{col} := b01_range hb_l{col}')
            elif col in facts.dranges:
                lo, hi = facts.dranges[col]
                if (lo, hi) == (0, 1): lines.append(f'  have hb_l{col} := D.b01 {col} (by decide) r hr; have hr_l{col} := b01_range hb_l{col}')
                else: lines.append(f'  obtain ⟨hlo_l{col}, hhi_l{col}⟩ := D.rg {col} ({lo}) ({hi}) (by decide) r hr')
            elif (col, facts.active_gate) in facts.gprange:
                lo, hi = facts.gprange[(col, facts.active_gate)]
                lines.append(f'  obtain ⟨hlo_l{col}, hhi_l{col}⟩ := D.gpr {col} {facts.active_gate} ({lo}) ({hi}) (by decide) r hr hgate')
        elif kind == 'n':
            lines.append(f'  have hc_n{col} := C.main (nextRow t.T r) {col}')
            if facts.sig and col in facts.sig_bools: lines.append(f'  have hb_n{col} := S.b{col} (nextRow t.T r) (nextRow_lt hr); have hr_n{col} := b01_range hb_n{col}')
            elif col in facts.bool_cols: lines.append(f'  have hb_n{col} := B.b {col} (by decide) (nextRow t.T r) (nextRow_lt hr); have hr_n{col} := b01_range hb_n{col}')
            elif col in facts.dranges:
                lo, hi = facts.dranges[col]
                if (lo, hi) == (0, 1): lines.append(f'  have hb_n{col} := D.b01 {col} (by decide) (nextRow t.T r) (nextRow_lt hr); have hr_n{col} := b01_range hb_n{col}')
                else: lines.append(f'  obtain ⟨hlo_n{col}, hhi_n{col}⟩ := D.rg {col} ({lo}) ({hi}) (by decide) (nextRow t.T r) (nextRow_lt hr)')
        elif kind == 'lp':
            if facts.sig and col in facts.sig_pp01: lines.append(f'  have hp_lp{col} := S.pp01 r {col} (by decide); have hpr_lp{col} := b01_range hp_lp{col}')
            elif col in facts.pp_bool: lines.append(f'  have hp_lp{col} := C.pp01 r {col} (by decide); have hpr_lp{col} := b01_range hp_lp{col}')
            elif col in facts.pp_small:
                lo, hi = facts.pp_small[col]
                lines.append(f'  obtain ⟨hlo_lp{col}, hhi_lp{col}⟩ := D.ppr {col} ({lo}) ({hi}) (by decide) r')
            else: lines.append(f'  have hp_lp{col} := C.ppc r {col}')
        elif kind == 'np':
            if facts.sig and col in facts.sig_pp01: lines.append(f'  have hp_np{col} := S.pp01 (nextRow t.T r) {col} (by decide); have hpr_np{col} := b01_range hp_np{col}')
            elif col in facts.pp_bool: lines.append(f'  have hp_np{col} := C.pp01 (nextRow t.T r) {col} (by decide); have hpr_np{col} := b01_range hp_np{col}')
            elif col in facts.pp_small:
                lo, hi = facts.pp_small[col]
                lines.append(f'  obtain ⟨hlo_np{col}, hhi_np{col}⟩ := D.ppr {col} ({lo}) ({hi}) (by decide) (nextRow t.T r)')
            else: lines.append(f'  have hp_np{col} := C.ppc (nextRow t.T r) {col}')
        elif kind in ('pub', 'pub_'):
            lines.append(f'  have hu_{col} := C.pub {col}')
            if col in facts.pub:
                lo, hi = facts.pub[col]
                lines.append(f'  obtain ⟨hlo_u{col}, hhi_u{col}⟩ := D.pubr {col} ({lo}) ({hi}) (by decide)')
    return lines

def lean_goal(e):
    k = e[0]
    if k == 'const': return f'({e[1]})'
    if k == 'cell':
        kind, col = e[1], e[2]
        return {'l': f'(t.main r {col})', 'n': f'(t.main (nextRow t.T r) {col})', 'lp': f'(t.pp r {col})',
                'np': f'(t.pp (nextRow t.T r) {col})', 'pub': f'(t.pub_ {col})', 'pub_': f'(t.pub_ {col})'}[kind]
    if k == 'sel': return {'FIRST': '(first r)', 'LAST': '(last t.T r)', 'TRANS': '(trans t.T r)'}[e[1]]
    op = {'add': '+', 'sub': '-', 'mul': '*'}[k]
    return f'({lean_goal(e[1])} {op} {lean_goal(e[2])})'

def product_nodes(e, acc):
    k = e[0]
    if k in ('add', 'sub', 'mul'):
        product_nodes(e[1], acc); product_nodes(e[2], acc)
        if k == 'mul' and e[1][0] != 'const' and e[2][0] != 'const': acc.append(e)
    return acc

def abs_interval(e, facts):
    k = e[0]
    if k in ('const', 'cell', 'sel'): return facts.interval(e)
    a = abs_interval(e[1], facts); b = abs_interval(e[2], facts)
    if k == 'add': return (a[0] + b[0], a[1] + b[1])
    if k == 'sub': return (a[0] - b[1], a[1] - b[0])
    if e[1][0] == 'const':
        c = e[1][1]; return (min(c*b[0], c*b[1]), max(c*b[0], c*b[1]))
    if e[2][0] == 'const':
        c = e[2][1]; return (min(c*a[0], c*a[1]), max(c*a[0], c*a[1]))
    A = max(abs(a[0]), abs(a[1])); B = max(abs(b[0]), abs(b[1]))
    return (-(A*B), A*B)

def product_bound_proof(f, facts):
    lo, hi = abs_interval(f, facts)
    if not (-P < lo and hi < P): return None
    tac = ''
    cells = cells_in(f)
    if facts.active_msel is not None:
        for (col, sel), (glo, ghi) in sorted(facts.grange.items()):
            if sel == facts.active_msel and ('l', col) in cells:
                tac += f'obtain ⟨hlo_l{col}, hhi_l{col}⟩ := D.gr {col} {sel} ({glo}) ({ghi}) (by decide) r hr hms1; '
        for (idx, sel), (glo, ghi) in sorted(facts.gpub.items()):
            if sel == facts.active_msel and (('pub', idx) in cells or ('pub_', idx) in cells):
                tac += f'obtain ⟨hlo_u{idx}, hhi_u{idx}⟩ := D.gp {idx} {sel} ({glo}) ({ghi}) (by decide) r hr hms1; '
    for i, node in enumerate(product_nodes(f, [])):
        a = abs_interval(node[1], facts); b = abs_interval(node[2], facts)
        A = max(abs(a[0]), abs(a[1])); B = max(abs(b[0]), abs(b[1]))
        x, y = lean_goal(node[1]), lean_goal(node[2])
        tac += f'have hmul_{i} : -({A} * {B}) ≤ {x} * {y} ∧ {x} * {y} ≤ {A} * {B} := mul_abs_bounds (by omega) (by omega); '
    return tac + '(clear h hm; omega)'

def bound_proof(f, facts):
    keys = sorted(split_keys(f, facts))
    tac = ''
    names = []
    cells = cells_in(f)
    for (a, b) in facts.excl:
        for kind in ('l', 'n'):
            if (kind, a) in cells and (kind, b) in cells:
                row = 'r' if kind == 'l' else '(nextRow t.T r)'
                hr = 'hr' if kind == 'l' else '(nextRow_lt hr)'
                tac += f'have hx_{kind}{a}_{b} := D.excl {row} {hr}; '
    for grp in facts.atmost1:
        for kind in ('l', 'n'):
            if sum(1 for c in grp if (kind, c) in cells) >= 2:
                row = 'r' if kind == 'l' else '(nextRow t.T r)'
                hr = 'hr' if kind == 'l' else '(nextRow_lt hr)'
                tac += f'have hoh_{kind} := D.onehot {row} {hr}; '
    rngkeys = [(k, c) for (k, c) in keys if k in ('l', 'n') and c in facts.dranges and facts.dranges[c] != (0, 1) and small_range(facts.dranges[c])]
    keys = [k for k in keys if k not in rngkeys]
    for kind, col in rngkeys:
        row = 'r' if kind == 'l' else '(nextRow t.T r)'
        tac += f'interval_cases hic_{kind}{col} : t.main {row} {col} <;> '
    if facts.active_msel is not None:
        for (col, sel), (lo, hi) in sorted(facts.grange.items()):
            if sel == facts.active_msel and ('l', col) in cells:
                tac += f'obtain ⟨hlo_l{col}, hhi_l{col}⟩ := D.gr {col} {sel} ({lo}) ({hi}) (by decide) r hr hms1; '
        for (idx, sel), (lo, hi) in sorted(facts.gpub.items()):
            if sel == facts.active_msel and (('pub', idx) in cells or ('pub_', idx) in cells):
                tac += f'obtain ⟨hlo_u{idx}, hhi_u{idx}⟩ := D.gp {idx} {sel} ({lo}) ({hi}) (by decide) r hr hms1; '
    for kind, col in keys:
        if kind == 'sel':
            h = f'hsel_{col}'; nm = f'hs{col}'
        elif kind in ('l', 'n'):
            h = f'hb_{kind}{col}'; nm = f'h{kind}{col}'
        else:
            h = f'hp_{kind}{col}'; nm = f'h{kind}{col}'
        names.append(nm)
        tac += f'rcases {h} with {nm} | {nm} <;> '
    if names or rngkeys:
        tac += 'simp only [' + ', '.join(names + [f'hic_{k}{c}' for (k, c) in rngkeys]) + ', mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self, neg_zero, mul_neg, neg_mul, eq_self_iff_true, true_implies, zero_ne_one, one_ne_zero, false_implies] at * <;> '
    pre = ''
    for (col, sel), (lo, hi) in sorted(facts.grange.items()):
        if ('l', sel) in keys and ('l', col) in cells:
            pre += f'have hgr_l{col} : t.main r {sel} = 1 → ({lo} ≤ t.main r {col} ∧ t.main r {col} ≤ {hi}) := fun h1 => D.gr {col} {sel} ({lo}) ({hi}) (by decide) r hr (by rw [h1]; decide); '
    for (idx, sel), (lo, hi) in sorted(facts.gpub.items()):
        if ('l', sel) in keys and (('pub', idx) in cells or ('pub_', idx) in cells):
            pre += f'have hgp_u{idx} : t.main r {sel} = 1 → ({lo} ≤ t.pub_ {idx} ∧ t.pub_ {idx} ≤ {hi}) := fun h1 => D.gp {idx} {sel} ({lo}) ({hi}) (by decide) r hr (by rw [h1]; decide); '
    return pre + tac + '(clear h hm; omega)'

def emit_module(region_ns, gate_names_bodies, facts, modname, imports, bool_cols_lean, sat_gated=False, heartbeats=4000000, product_bounds=False, sig=False):
    """Emits the Lean source of a lift module for one region's gates."""
    out = []
    out.append(f'-- AUTO-GENERATED by ci/lean/lift_gen.py — DO NOT EDIT. Field lift of region `{region_ns}`: every listed gate,')
    out.append('-- satisfied MODULO p on every row with canonical cells (`Canon`) and the boolean facts (`Bools`), holds over ℤ.')
    out.append('-- Method: each gate is a product of bounded factors (|f| < p, proved by omega from the cell facts after case splits on')
    out.append('-- the boolean cells inside products); p prime ⇒ a product of bounded factors that vanishes mod p vanishes over ℤ.')
    for i in imports: out.append(f'import {i}')
    out.append('import Specie.Machines.LiftCore')
    if sig: out.append('import Specie.Machines.SigLiftCore')
    out.append('import Mathlib.Tactic')
    out.append('set_option linter.unusedVariables false')
    out.append(f'set_option maxHeartbeats {heartbeats}')
    out.append('set_option maxRecDepth 8000')
    out.append('')
    out.append(f'namespace {modname}')
    out.append('open Specie.Trace Specie.Machines.LiftCore' + (' Specie.Machines.SigLiftCore' if sig else ''))
    out.append('variable {t : Trace}')
    facts.sig = sig
    PARAMS = '(C : Canon t) (B : Bools t) (D : DRanges t)' + (' (S : SigFacts t)' if sig else '')
    ARGS = 'C B D' + (' S' if sig else '')
    out.append('')
    failures = []
    thms = []
    thm_name = {}
    gated_thms = {}
    for g, body in gate_names_bodies:
        st, plan, sel, msel = plan_gate(body, facts)
        if st == 'fail':
            failures.append((g, plan)); continue
        e = parse(body)
        facts.active_gate = sel; facts.active_msel = msel
        if sel is None:
            thms.append(g); thm_name[g] = f'lift_{g}'
            out.append(f'theorem lift_{g} {PARAMS} (hm : SatModP t {region_ns}.{g}) : Sat t {region_ns}.{g} := by')
            out.append(f'  intro r hr')
        else:
            gated_thms.setdefault(sel, []).append(g)
            out.append(f'theorem lift_{g} {PARAMS} (hm : SatModP t {region_ns}.{g}) : SatOn t {region_ns}.{g} {sel} := by')
            out.append(f'  intro r hr hgate')
        out.append(f'  have h := hm r hr')
        out.append(f'  simp only [{region_ns}.{g}] at h ⊢')
        out.append(f'  have hsel_TRANS := trans_01 t.T r; have hsel_FIRST := first_01 r; have hsel_LAST := last_01 t.T r')
        out.append(f'  have hselr_TRANS := b01_range hsel_TRANS; have hselr_FIRST := b01_range hsel_FIRST; have hselr_LAST := b01_range hsel_LAST')
        ctx = set()
        for f in plan:
            out.extend(hyp_lines(cells_in(f[1]), facts, ctx))
        msel_cell = ('cell', 'l', msel) if msel is not None else None
        def term(e):
            if e[0] == 'mul':
                if msel_cell is not None and e[1] == msel_cell:
                    return f'(mul_liftable_gated C.prime {term(e[1])} (fun hms1 => {term(e[2])}))'
                if msel_cell is not None and e[2] == msel_cell:
                    return f"(mul_liftable_gated' C.prime {term(e[2])} (fun hms1 => {term(e[1])}))"
                return f'(mul_liftable C.prime {term(e[1])} {term(e[2])})'
            if product_bounds:
                pb = product_bound_proof(e, facts)
                if pb is not None: return f'(bounded_liftable _ (by {pb}))'
            return f'(bounded_liftable _ (by {bound_proof(e, facts)}))'
        out.append(f'  exact {term(e)} h')
        out.append('')
        if sel is not None and sat_gated:
            thms.append(g); thm_name[g] = f'lift_{g}_sat'
            out.append(f'theorem lift_{g}_sat {PARAMS} (hm : SatModP t {region_ns}.{g}) : Sat t {region_ns}.{g} := by')
            out.append('  intro r hr')
            src = 'S.pp01' if (sig and sel in facts.sig_pp01) else 'C.pp01'
            out.append(f'  rcases {src} r {sel} (by decide) with h0 | h1')
            out.append(f'  · simp only [{region_ns}.{g}, h0, mul_zero, zero_mul]')
            out.append(f'  · exact lift_{g} {ARGS} hm r hr h1')
            out.append('')
        facts.active_gate = None; facts.active_msel = None
    chunks = [thms[i:i+20] for i in range(0, len(thms), 20)]
    for ci, ch in enumerate(chunks):
        out.append(f'def gates{ci} : List Gate := [{", ".join(region_ns + "." + g for g in ch)}]')
        out.append(f'theorem lift_chunk{ci} {PARAMS} (hm : SatAllModP t gates{ci}) : SatAll t gates{ci} := by')
        out.append('  intro g hg')
        out.append(f'  simp only [gates{ci}, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg')
        alts = ' | '.join('rfl' for _ in ch)
        out.append(f'  rcases hg with {alts}')
        for g in ch:
            out.append(f'  · exact {thm_name[g]} {ARGS} (hm _ (by simp [gates{ci}]))')
        out.append('')
    for sel, gs in gated_thms.items():
        gchunks = [gs[i:i+20] for i in range(0, len(gs), 20)]
        for ci, ch in enumerate(gchunks):
            out.append(f'def gatesOn{sel}_{ci} : List Gate := [{", ".join(region_ns + "." + g for g in ch)}]')
            out.append(f'theorem liftOn{sel}_chunk{ci} {PARAMS} (hm : SatAllModP t gatesOn{sel}_{ci}) : SatAllOn t gatesOn{sel}_{ci} {sel} := by')
            out.append('  intro g hg')
            out.append(f'  simp only [gatesOn{sel}_{ci}, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg')
            out.append(f'  rcases hg with {" | ".join("rfl" for _ in ch)}')
            for g in ch:
                out.append(f'  · exact lift_{g} {ARGS} (hm _ (by simp [gatesOn{sel}_{ci}]))')
            out.append('')
        out.append(f'def gatesOn{sel} : List Gate := {" ++ ".join(f"gatesOn{sel}_{ci}" for ci in range(len(gchunks)))}')
        out.append(f'theorem liftOn{sel} {PARAMS} (hm : SatAllModP t gatesOn{sel}) : SatAllOn t gatesOn{sel} {sel} := by')
        out.append('  intro g hg')
        if len(gchunks) == 1:
            out.append(f'  exact liftOn{sel}_chunk0 {ARGS} (fun g\' hg\' => hm g\' (by simp [gatesOn{sel}, hg\'])) g (by simpa [gatesOn{sel}] using hg)')
        else:
            out.append(f'  simp only [gatesOn{sel}, List.mem_append] at hg')
            galts = 'h0'
            for ci in range(1, len(gchunks)): galts = f'({galts} | h{ci})'
            out.append(f'  rcases hg with {galts}')
            for ci in range(len(gchunks)):
                out.append(f'  · exact liftOn{sel}_chunk{ci} {ARGS} (fun g\' hg\' => hm g\' (by simp [gatesOn{sel}, hg\'])) g h{ci}')
        out.append('')
    out.append(f'def gates : List Gate := {" ++ ".join(f"gates{ci}" for ci in range(len(chunks)))}')
    out.append(f'theorem lift_all {PARAMS} (hm : SatAllModP t gates) : SatAll t gates := by')
    out.append('  intro g hg')
    if len(chunks) == 1:
        out.append(f'  exact lift_chunk0 {ARGS} (fun g\' hg\' => hm g\' (by simp [gates, hg\'])) g (by simpa [gates] using hg)')
    else:
        out.append('  simp only [gates, List.mem_append] at hg')
        alts = 'h0'
        for ci in range(1, len(chunks)): alts = f'({alts} | h{ci})'
        out.append(f'  rcases hg with {alts}')
        for ci in range(len(chunks)):
            out.append(f'  · exact lift_chunk{ci} {ARGS} (fun g\' hg\' => hm g\' (by simp [gates, hg\'])) g h{ci}')
    out.append('')
    out.append(f'end {modname}')
    return '\n'.join(out) + '\n', failures

if __name__ == '__main__':
    print('library module; see ci/lean/lift_regions.py')
