#!/usr/bin/env python3
"""Checks the Lean premises about Poseidon2 permutation inputs against the AIR wiring tables.

Every PermBlock declared in the Lean premise structures is expanded (base column, twelve lanes
of each half) into linear forms over trace cells, preprocessed cells and public inputs, and compared
lane by lane with the tables in formal/extracted. The chain is: Lean premise text, this checker, the
wiring table, the twin test, the AIR constraints. Helper definitions (heightW, indexW, domWord, ...)
are parsed from their Lean source and evaluated, not matched by name.
The checker is strict: it rejects any Lean expression it does not fully understand.
The permutation round structure is outside this check.

Usage: check_perm_wirings.py [--selftest]   (--selftest runs negative controls that must all fail)
"""
import os, re, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
P = 2130706433

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_column_symbols import load_table as _load_col_table, build as _build_col_symbols

_COLSYM = {name: col for col, (name, _b, _o) in _build_col_symbols(_load_col_table())[0].items()}
_COL_SPELLING = {col: name for name, col in _COLSYM.items()}


def _cell(col):
    return _COL_SPELLING.get(col, str(col))
LEAN = {'formal/Specie/Machines/MintPermLift.lean': 'mint_commitment24', 'formal/Specie/Machines/BlockPermLift.lean': 'block_tx24',
        'formal/Specie/Machines/SigPermLiftRaw.lean': 'block_wots24',
        'formal/Specie/Machines/ExpandLiftRaw.lean': 'block_tx24',
        'formal/Specie/Machines/WotsPermLiftRaw.lean': 'block_wots24'}
HELPER_FILES = ['formal/Specie/Machines/BlockPermLift.lean', 'formal/Specie/Machines/OpDigest.lean', 'formal/Specie/Machines/MsgLane.lean',
                'formal/Specie/Machines/MintCommit24.lean', 'formal/Specie/Machines/LockAuth.lean',
                'formal/Specie/Machines/AuthPathFold.lean', 'formal/Specie/Machines/ExpandLiftRaw.lean',
                'formal/Specie/Machines/WotsPermLiftRaw.lean']
TABLES = ['formal/extracted/perm_block_wirings.txt', 'formal/extracted/perm_block_inputs.txt']

def lin_add(a, b, s=1):
    out = dict(a)
    for v, k in b.items(): out[v] = (out.get(v, 0) + s * k) % P
    return {v: k for v, k in out.items() if k}

def lin_mul(a, b):
    if a.keys() <= {''}: c, o = a.get('', 0), b
    elif b.keys() <= {''}: c, o = b.get('', 0), a
    else: raise ValueError('non-linear product in a wiring lane')
    return {v: (c * k) % P for v, k in o.items() if (c * k) % P}

def lin_text(a):
    parts = [f'{k}*{v}' for v, k in sorted(a.items()) if v]
    c = a.get('', 0)
    if c or not parts: parts.append(str(c % P))
    return '+'.join(sorted(parts, key=lambda t: (t.split('*')[-1] if '*' in t else '')) if False else parts)

TOKEN = re.compile(r'(=>|⟨|⟩|≤|∧|\(|\)|\+|\*|-|=|,|:|[A-Za-z_][A-Za-z0-9_.\']*|\d+)')
ROW_VARS = {'r'}
TRACE_VARS = {'t', 'm'}
TRACE, ROW = ('sym', 'trace'), ('sym', 'row')

class WiringError(Exception):
    pass

def tokenize(src):
    out, i = [], 0
    while i < len(src):
        if src[i].isspace(): i += 1; continue
        m = TOKEN.match(src, i)
        if not m or not m.group(1):
            raise WiringError(f'unsupported syntax at {src[i:i + 30]!r}')
        out.append(m.group(1)); i = m.end()
    return out

class Parser:
    def __init__(self, defs, lane, env):
        self.defs, self.lane, self.env = defs, lane, env

    def eval(self, src):
        self.toks = tokenize(src); self.i = 0
        v = self.expr()
        if self.i != len(self.toks):
            raise WiringError(f'trailing, unconsumed Lean syntax: {" ".join(self.toks[self.i:])[:60]!r}')
        return v

    def peek(self): return self.toks[self.i] if self.i < len(self.toks) else None
    def take(self):
        if self.i >= len(self.toks): raise WiringError('expression ends unexpectedly')
        t = self.toks[self.i]; self.i += 1; return t

    def expr(self):
        if self.peek() == 'if': return self.ite()
        v = self.term()
        while self.peek() in ('+', '-'):
            op = self.take(); v = lin_add(v, self.term(), 1 if op == '+' else -1)
        return v

    def ite(self):
        assert self.take() == 'if'
        cond = []
        while self.peek() is not None and self.peek() != 'then': cond.append(self.take())
        if self.peek() != 'then': raise WiringError('`if` without `then`')
        self.take()
        if len(cond) >= 2 and cond[1] == ':':
            cond = cond[2:]
        if (len(cond) == 7 and cond[0].isdigit() and cond[1] == '≤' and cond[2] in ('i', 'i.val')
                and cond[3] == '∧' and cond[4] in ('i', 'i.val') and cond[5] == '≤' and cond[6].isdigit()):
            lo_k, hi_k = int(cond[0]), int(cond[6])
            k = self.lane if lo_k <= self.lane <= hi_k else -1
        elif len(cond) == 3 and cond[0] in ('i', 'i.val') and cond[1] == '=' and cond[2].isdigit():
            k = int(cond[2])
        else:
            raise WiringError(f'unsupported lane condition `{" ".join(cond)}` '
                              f'(expected `i.val = <literal>` or `A ≤ i.val ∧ i.val ≤ B`)')
        yes_start = self.i
        depth = 0
        while not (depth == 0 and self.peek() == 'else'):
            if self.peek() is None: raise WiringError('`if … then` without `else`')
            t = self.take()
            if t == '(': depth += 1
            elif t == ')': depth -= 1
        yes = self.toks[yes_start:self.i]
        self.take()
        other = self.expr()
        sub = Parser(self.defs, self.lane, self.env); sub.toks, sub.i = yes, 0
        taken = sub.expr()
        if sub.i != len(sub.toks):
            raise WiringError(f'trailing syntax in an `if` branch: {" ".join(sub.toks[sub.i:])[:40]!r}')
        return taken if self.lane == k else other

    def term(self):
        v = self.atom()
        while self.peek() == '*':
            self.take(); v = lin_mul(v, self.atom())
        return v

    def atom(self):
        t = self.take()
        if t == '(':
            v = self.expr()
            while self.peek() in (':', ','):
                self.take(); self.take()
            assert self.take() == ')'
            return v
        if t == '-': return lin_mul({'': P - 1}, self.atom())
        if t.isdigit(): return {'': int(t) % P}
        if t in _COLSYM: return {'': _COLSYM[t] % P}
        if t in self.env:
            v = self.env[t]
            if isinstance(v, tuple) and v[0] == 'lam':
                return self.apply_lam(v)
            if isinstance(v, tuple):
                raise WiringError(f'`{t}` is a {v[1]}, used where a value is expected')
            return dict(v)
        if t.endswith('.main') or t.endswith('.pp'):
            kind = 'c' if t.endswith('.main') else 'p'
            self.expect_trace(t.rpartition('.')[0])
            self.expect_row(self.take())
            return {f'{kind}{self.index()}': 1}
        if t.endswith('.pub_'):
            self.expect_trace(t.rpartition('.')[0])
            return {f'P{self.index()}': 1}
        base = t.split('.')[-1]
        if base in self.defs:
            return self.call(base)
        if t.startswith('c_'):
            raise ValueError(f'unparsed token {t!r} in a wiring lane: it LOOKS like a generated column '
                             f'symbol but the symbol map does not define it. Either '
                             f'formal/Specie/Gen/AirColumnSymbols.lean is stale against the AIR column table, '
                             f'or the column it names was retired '
                             f'(python3 ci/lean/gen_column_symbols.py --check)')
        raise ValueError(f'unparsed token {t!r} in a wiring lane')

    def apply_lam(self, lam):
        _, var, body = lam
        if self.peek() == '⟨':
            self.take()
            start, depth = self.i, 0
            while not (depth == 0 and self.peek() in (',', '⟩')):
                if self.peek() is None: raise WiringError('unterminated anonymous constructor')
                tk = self.take()
                if tk == '⟨': depth += 1
                elif tk == '⟩': depth -= 1
            idx_toks = self.toks[start:self.i]
            while self.peek() != '⟩':
                if self.peek() is None: raise WiringError('unterminated anonymous constructor')
                self.take()
            self.take()
            sub = Parser(self.defs, self.lane, self.env); sub.toks, sub.i = idx_toks, 0
            arg = sub.expr()
            if sub.i != len(sub.toks):
                raise WiringError(f'trailing syntax in an index: {" ".join(sub.toks[sub.i:])[:40]!r}')
        else:
            arg = self.atom()
        if set(arg.keys()) - {''}:
            raise WiringError(f'a function argument must be a constant index, got {arg}')
        env = dict(self.env)
        env[var] = arg
        env['i'] = arg
        env['i.val'] = arg
        sub = Parser(self.defs, arg.get('', 0) % P, env)
        sub.toks, sub.i = body, 0
        v = sub.expr()
        if sub.i != len(sub.toks):
            raise WiringError(f'trailing syntax in a lambda body: {" ".join(sub.toks[sub.i:])[:40]!r}')
        return v

    def expect_trace(self, tok):
        if tok in self.env:
            if self.env[tok] != TRACE: raise WiringError(f'cell read on `{tok}`, which is not the current trace')
        elif tok not in TRACE_VARS:
            raise WiringError(f'cell read on unknown trace `{tok}` (expected one of {sorted(TRACE_VARS)})')

    def expect_row(self, tok):
        if tok in self.env:
            if self.env[tok] != ROW: raise WiringError(f'cell read on row `{tok}`, which is bound to a value, not the current row')
        elif tok not in ROW_VARS:
            raise WiringError(f'cell read on row `{tok}` — expected the bound row variable {sorted(ROW_VARS)}')

    def index(self):
        v = self.atom()
        assert set(v.keys()) <= {''}, f'non-constant index {v}'
        return v.get('', 0)

    def call(self, name):
        params, body = self.defs[name]
        args = []
        for _ in params:
            a = self.atom_or_paren()
            args.append(a)
        env = dict(self.env)
        for pname, a in zip(params, args): env[pname] = a
        sub = Parser(self.defs, self.lane, env)
        return sub.eval(body)

    def atom_or_paren(self):
        t = self.peek()
        if t == '(' and self.i + 1 < len(self.toks) and self.toks[self.i + 1] == 'fun':
            depth, j = 0, self.i
            while True:
                if self.toks[j] == '(': depth += 1
                elif self.toks[j] == ')':
                    depth -= 1
                    if depth == 0: break
                j += 1
            inner = self.toks[self.i + 1:j]
            if len(inner) < 3 or inner[0] != 'fun' or inner[2] != '=>':
                raise WiringError(f'unsupported lambda argument {" ".join(inner)[:40]!r}')
            self.i = j + 1
            return ('lam', inner[1], inner[3:])
        if t in self.env: self.take(); return self.env[t]
        if t in TRACE_VARS: self.take(); return TRACE
        if t in ROW_VARS: self.take(); return ROW
        return self.atom()

def load_defs():
    defs = {}
    src = '\n'.join(open(os.path.join(ROOT, f)).read() for f in HELPER_FILES)
    for m in re.finditer(r'^def (\w+)((?: \([^)]*\))*) : (?:Word|Int) :=\s*(.*?)(?=\n(?:def|theorem|structure|/--|end|@|\n))',
                         src, re.M | re.S):
        name, params, body = m.group(1), m.group(2), m.group(3)
        pnames = []
        for pm in re.finditer(r'\(([^:()]+) : ([^)]*)\)', params):
            for v in pm.group(1).split():
                if pm.group(2).strip() not in ('Trace', 'Nat') or v in ('k', 'x', 'dom', 'tid'):
                    pnames.append(v)
                else:
                    pnames.append(v)
        body = re.sub(r'^fun [^=]*=>\s*', '', body.strip(), flags=re.S)
        defs[name] = (pnames, body)
    return defs

def half_lanes(term, defs):
    out = []
    for lane in range(12):
        env = {'i': {'': lane}, 'i.val': {'': lane}}
        out.append(Parser(defs, lane, env).eval(term))
    return out

_MUTATED = set()


def lean_blocks(defs, mutate=None):
    out = []
    for f, air in LEAN.items():
        src = open(os.path.join(ROOT, f)).read()
        if mutate:
            after = mutate(f, src)
            if after != src: _MUTATED.add(f)
            src = after
        for m in re.finditer(r'PermBlock \(cellK [a-z] r\)\s+(\d+)\s*\(packW ', src):
            base = int(m.group(1))
            lo, i = read_paren_arg(src, m.end(), 'ofWord')
            hi, _ = read_paren_arg(src, i, 'ofWord')
            halves = []
            for term in (lo, hi):
                try:
                    halves.append(half_lanes(term, defs))
                except WiringError as e:
                    halves.append(WiringError(f'{term[:50]}: {e}'))
            out.append((air, base, halves[0], halves[1]))
    return out

def read_paren_arg(src, i, head):
    i = src.index('(', i)
    assert src[i + 1:i + 1 + len(head)] == head, src[i:i + 40]
    j, depth = i, 0
    while True:
        if src[j] == '(': depth += 1
        elif src[j] == ')':
            depth -= 1
            if depth == 0: break
        j += 1
    inner = src[i + 1 + len(head):j].strip()
    if inner.startswith('(') and inner.endswith(')'): inner = inner[1:-1]
    return ' '.join(inner.split()), j + 1

def table_lanes(which=None):
    out = {}
    for tbl in (TABLES if which is None else [which]):
        for line in open(os.path.join(ROOT, tbl)):
            if line.startswith('#') or not line.strip(): continue
            air, base, half, lane, expr = line.split()
            k = (air, int(base), half, int(lane))
            if k in out and out[k] != expr:
                raise WiringError(f'the two wiring tables disagree at {k}: {out[k]} vs {expr}')
            out[k] = expr
    return out

def run(mutate=None, quiet=False):
    _MUTATED.clear()
    try:
        defs = load_defs()
    except WiringError as e:
        if not quiet: print(f'UNPARSED helper definition: {e}')
        return 1
    if mutate and mutate[0] == 'def':
        d = dict(defs); name, old, new = mutate[1], mutate[2], mutate[3]
        p, b = d[name]; assert old in b, (name, b[:80]); d[name] = (p, b.replace(old, new)); defs = d
        mutate = None
    table = table_lanes()
    bad = 0
    seen = set()
    for air, base, lo, hi in lean_blocks(defs, mutate[1] if mutate else None):
        for half, lanes in (('lo', lo), ('hi', hi)):
            if isinstance(lanes, WiringError):
                if not quiet: print(f'UNPARSED {air} {base} {half}: {lanes}')
                bad += 1
                for i in range(12): seen.add((air, base, half, i))
                continue
            for i, l in enumerate(lanes):
                key = (air, base, half, i); seen.add(key)
                want = table.get(key)
                got = lin_text(l)
                if want is None:
                    if not quiet: print(f'LEAN block {air} {base} has no table row for {half} lane {i}')
                    bad += 1
                elif sorted(want.split('+')) != sorted(got.split('+')):
                    if not quiet: print(f'WIRING MISMATCH {air} {base} {half} lane {i}: Lean {got} vs table {want}')
                    bad += 1
    curated = table_lanes(TABLES[0])
    for key in curated:
        if key[0] in LEAN.values() and key not in seen:
            if not quiet: print(f'curated table row with no Lean premise: {key}')
            bad += 1
    extra = len([k for k in table if k[0] in LEAN.values() and k not in seen and k not in curated])
    if not quiet:
        print(f'perm wirings: {len(seen)} Lean lanes expanded, '
              f'{len([k for k in table if k[0] in LEAN.values()])} table rows for those AIRs '
              f'({extra} recovered lanes no premise reads), {bad} problems')
    return bad

if __name__ == '__main__':
    if '--selftest' in sys.argv:
        fails = 0
        c1 = run(mutate=('def', 'heightW', '65536', '65537'), quiet=True)
        print(f'selftest: heightW coefficient changed → {c1} problems (expect > 0)')
        fails += (c1 == 0)
        c2 = run(mutate=('def', 'opType', f'5 * t.main r {_cell(4376)}', f'6 * t.main r {_cell(4376)}'),
                 quiet=True)
        print(f'selftest: opType coefficient changed → {c2} problems (expect > 0)')
        fails += (c2 == 0)
        cD = run(mutate=('def', 'DOM_TREE', '1481462611', '1481065299'), quiet=True)
        print(f'selftest: changed DOM_TREE ("XGCS" for "XMSS") → {cD} problems (expect > 0)')
        fails += (cD == 0)
        sig_file = 'formal/Specie/Machines/SigPermLiftRaw.lean'
        with open(os.path.join(ROOT, sig_file)) as f:
            sig_fields = f.read().split('structure SigPermBlocks', 1)[1]
        _sigcol = re.search(r'word t r (\d+|c_[A-Za-z0-9_]+)\b', sig_fields)
        assert _sigcol, 'no input read in SigPermBlocks'
        _c = _sigcol.group(1)
        _ccol = _COLSYM[_c] if _c in _COLSYM else int(_c)
        _c2 = _cell(_ccol + 1)
        cS = run(mutate=('src', lambda f, s: s.replace(f'word t r {_c})', f'word t r {_c2})', 1) if f == sig_file else s), quiet=True)
        print(f'selftest: a signature input column changed ({_c} → {_c2}) → {cS} problems (expect > 0)')
        if not _MUTATED:
            print('   DEAD CONTROL: the mutation matched nothing — it tested nothing'); fails += 1
        fails += (cS == 0)
        for gross_col in (6056, 6057):
            dropped = run(mutate=('def', 'opWord', f't.main r {_cell(gross_col)}', '0'), quiet=True)
            print(f'selftest: release gross column {gross_col} omitted → {dropped} problems (expect 1)')
            fails += (dropped != 1)
        cT = run(mutate=('def', 'tweakW', 'if i.val = 1 then ht', 'if i.val = 1 then idx'), quiet=True)
        print(f'selftest: a tweak lane swapped (ht for idx) → {cT} problems (expect > 0)')
        fails += (cT == 0)
        cW = run(mutate=('src', lambda f, s: s.replace('(digit t r + 1)', '(digit t r + 3)')), quiet=True)
        print(f'selftest: a chain-tweak STEP changed → {cW} problems (expect > 0)')
        fails += (cW == 0)
        if not _MUTATED:
            print('   DEAD CONTROL: the mutation matched nothing — it tested nothing'); fails += 1
        cP = run(mutate=('def', 'pkTweak', 'DOM_PK', 'DOM_CHAIN'), quiet=True)
        print(f'selftest: compress_pk given the CHAIN domain tag → {cP} problems (expect > 0)')
        fails += (cP == 0)
        c3 = run(mutate=('src', lambda f, s: s.replace('PermBlock (cellK t r) 2443', 'PermBlock (cellK t r) 2444')), quiet=True)
        print(f'selftest: a base offset changed → {c3} problems (expect > 0)')
        fails += (c3 == 0)
        if not _MUTATED:
            print('   DEAD CONTROL: the mutation matched nothing — it tested nothing'); fails += 1
        c4 = run(mutate=('def', 'heightW', 'if i.val = 0', 'if i.val + 1 = 0'), quiet=True)
        print(f'selftest: lane condition `i.val + 1 = 0` → {c4} problems (expect > 0)')
        fails += (c4 == 0)
        c5 = run(mutate=('def', 'opType', f't.main r {_cell(2955)}', f't.main 0 {_cell(2955)}'), quiet=True)
        print(f'selftest: cell read on a DIFFERENT row → {c5} problems (expect > 0)')
        fails += (c5 == 0)
        c6 = run(mutate=('def', 'heightW', 't.pub_ 118', 't.pub_ 118 % 7'), quiet=True)
        print(f'selftest: unsupported syntax in a helper → {c6} problems (expect > 0)')
        fails += (c6 == 0)
        c7 = run(mutate=('def', 'indexW', 'else 0', 'else 0 + '), quiet=True)
        print(f'selftest: malformed helper body → {c7} problems (expect > 0)')
        fails += (c7 == 0)
        c8 = run(mutate=('src', lambda f, s: s.replace(
            'PermBlock (cellK t r) 72 (packW (ofWord (word t r 0)) (ofWord (word t r 12)))',
            'PermBlock (cellK t r) 72 (packW (ofWord (word t 0 0)) (ofWord (word t r 12)))')), quiet=True)
        print(f'selftest: row passed as a VALUE through a helper (`word t 0 0`) → {c8} problems (expect > 0)')
        fails += (c8 == 0)
        if not _MUTATED:
            print('   DEAD CONTROL: the mutation matched nothing — it tested nothing'); fails += 1
        c9 = run(mutate=('src', lambda f, s: s.replace(
            'PermBlock (cellK t r) 287 (packW (ofWord (word t r 24)) (ofWord (word t r 36)))',
            'PermBlock (cellK t r) 287 (packW (ofWord (word 0 r 24)) (ofWord (word t r 36)))')), quiet=True)
        print(f'selftest: trace passed as a VALUE through a helper (`word 0 r 24`) → {c9} problems (expect > 0)')
        fails += (c9 == 0)
        if not _MUTATED:
            print('   DEAD CONTROL: the mutation matched nothing — it tested nothing'); fails += 1
        fdefs = dict(load_defs()); fdefs['inner'] = (['t', 'r'], 't.main r 5'); fdefs['fwd'] = (['t', 'r'], 'inner t r')
        env = {'i': {'': 0}, 'i.val': {'': 0}}
        ok_fwd = lin_text(Parser(fdefs, 0, dict(env)).eval('fwd t r'))
        try:
            got = lin_text(Parser(fdefs, 0, dict(env)).eval('fwd t 0'))
            print(f'selftest: nested forwarding `fwd t 0` → ACCEPTED as {got} (expect REJECTED)')
            fails += 1
        except WiringError as e:
            print(f'selftest: nested forwarding `fwd t 0` → rejected ({str(e)[:48]}…); `fwd t r` still {ok_fwd}')
            fails += (ok_fwd != '1*c5')
        c0 = run(quiet=True)
        print(f'selftest: unmutated → {c0} problems (expect 0)')
        fails += (c0 != 0)
        sys.exit(1 if fails else 0)
    sys.exit(1 if run() else 0)
