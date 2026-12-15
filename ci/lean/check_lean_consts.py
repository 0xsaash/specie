#!/usr/bin/env python3
"""Compare Lean-pinned production constants with their Rust definitions.

The checker reads Lean definitions and parameter hypotheses, then compares matching
names with Rust constants. Pins without a production counterpart require an explicit
exception.

Pins are compared with Rust `pub const` values, derived AIR column numbers, array tables and the
conformance constants; a pin that cannot be resolved is reported, never skipped.

Usage: check_lean_consts.py [--selftest]
"""

import os, re, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')
LEAN_DIRS = ['formal/Specie', 'formal/instances']
RUST_DIRS = ['prover/validity/src']
CONFORMANCE = 'conformance/consensus_constants.json'
JSON_ALIAS = {'VSIZE_REF': 'vsize_ref',
              'ACCEPTED_RULES': 'rules_version',
              'ORDER': 'field_prime',
              'KOALA_P': 'field_prime'}
QUALIFIED_PINS = {
    'GROUPS': ('prover/validity/src/air/work24.rs', 'NUM_PIS - PI_WORK',
               "the work accumulator's group width: production writes `PI_WORK = 256` and "
               "`NUM_PIS = PI_WORK + 16`, so the width is their difference — mechanical, with no reliance "
               "on the module comment"),
    'GROUP': ('prover/validity/src/air/multi_wots_batch24.rs', 'GROUP',
              "rows per signature group of the WOTS batch: `Specie.Machines.SigLanes.GROUP` documents itself as `multi_wots_batch24::GROUP`"),
    'XH': ('prover/validity/src/xmss_w24.rs', 'H',
           "the XMSS tree height 16: production calls it `xmss_w24::H`"),
    'MAX_BLOCK_LOAD': ('prover/validity/src/state_machine.rs', 'TOP_SIG_CLASS',
                       "the maximum block load is the top signature class: `TOP_SIG_CLASS = SIG_CLASSES[last]` = 512"),
}


COLUMN_GOLDEN = 'formal/extracted/block_tx24_columns.txt'

ARRAY_PINS = {'SEC_FEE_BPS': 'prover/validity/src/state_machine.rs'}


def lean_array_pins(mutate=None):
    """Map each `def NAME : List Int := [literals]` in the Lean corpus to its arrays."""
    out = {}
    for d in LEAN_DIRS:
        for f in sorted(os.path.relpath(os.path.join(dp, f2), os.path.join(ROOT, d))
                        for dp, _, fns in os.walk(os.path.join(ROOT, d))
                        for f2 in fns if f2.endswith('.lean')):
            if not f.endswith('.lean'):
                continue
            src = open(os.path.join(ROOT, d, f)).read()
            if mutate:
                src = mutate(f, src)
            src = re.sub(r'/-.*?-/', '', src, flags=re.S)
            src = re.sub(r'--.*', '', src)
            for m in re.finditer(r'^def ([A-Z][A-Z0-9_]+) : List (?:Int|Nat) := \[([^\]]*)\]', src, re.M):
                items = [x.strip() for x in m.group(2).split(',') if x.strip()]
                if items and all(re.fullmatch(r'\d+', x) for x in items):
                    out.setdefault(m.group(1), []).append([int(x) for x in items])
    return out


def rust_consts():
    """Map each Rust `pub const` name to its value, resolving constants defined via others."""
    raw = []
    for d in RUST_DIRS:
        for root, _, files in os.walk(os.path.join(ROOT, d)):
            for fn in files:
                if not fn.endswith('.rs'):
                    continue
                src = open(os.path.join(root, fn)).read()
                for m in re.finditer(
                        r'pub const ([A-Z][A-Z0-9_]+)\s*:\s*[A-Za-z0-9_]+\s*=\s*([^;]+);', src):
                    raw.append((m.group(1), m.group(2).strip()))
    out = {}
    for _ in range(len(raw) + 1):
        progress = False
        for name, expr in raw:
            if name in out:
                continue
            v = _eval(expr, out)
            if v is not None:
                out[name] = v
                progress = True
        if not progress:
            break
    return out


def rust_array(relpath, name):
    src = open(os.path.join(ROOT, relpath)).read()
    m = re.search(r'pub const ' + name + r'\s*:\s*\[[^\]]*\]\s*=\s*\[([^\]]*)\]\s*;', src)
    if not m:
        return None
    items = [x.strip().replace('_', '') for x in m.group(1).split(',') if x.strip()]
    return [int(x) for x in items] if all(re.fullmatch(r'\d+', x) for x in items) else None


def column_consts():
    p = os.path.join(ROOT, COLUMN_GOLDEN)
    if not os.path.exists(p):
        return {}
    out = {}
    for line in open(p):
        if line.startswith('#') or not line.strip():
            continue
        name, val = line.rstrip('\n').split('\t')
        out[name] = int(val)
    return out


def _multi_module_consts():
    seen = {}
    for d in RUST_DIRS:
        for root, _, files in os.walk(os.path.join(ROOT, d)):
            for fn in files:
                if not fn.endswith('.rs'):
                    continue
                rel = os.path.join(root, fn)[len(ROOT) + 1:]
                for m in re.finditer(r'pub const ([A-Z][A-Z0-9_]+)\s*:', open(os.path.join(root, fn)).read()):
                    seen.setdefault(m.group(1), set()).add(rel)
    return {n: sorted(v) for n, v in seen.items() if len(v) > 1}


def qualified_consts(relpath):
    src = open(os.path.join(ROOT, relpath)).read()
    local = {}
    raw = [(m.group(1), m.group(2).strip()) for m in re.finditer(
        r'pub const ([A-Z][A-Z0-9_]*)\s*:\s*[A-Za-z0-9_]+\s*=\s*([^;]+);', src)]
    arrays = {m.group(1): [x.strip() for x in m.group(2).split(",") if x.strip()] for m in re.finditer(
        r'pub const ([A-Z][A-Z0-9_]*)\s*:\s*\[[A-Za-z0-9_]+\s*;\s*\d+\]\s*=\s*\[([^\]]*)\]\s*;', src)}
    def _last(expr):
        m = re.fullmatch(r'([A-Z][A-Z0-9_]*)\[\1\.len\(\)\s*-\s*1\]', expr.strip())
        return arrays[m.group(1)][-1] if m and m.group(1) in arrays and arrays[m.group(1)] else expr
    raw = [(n, _last(e)) for n, e in raw]
    glob = rust_consts()
    for _ in range(len(raw) + 1):
        progress = False
        for name, expr in raw:
            if name in local:
                continue
            v = _eval(expr, {**glob, **local})
            if v is not None:
                local[name] = v
                progress = True
        if not progress:
            break
    return local


NO_RUST_COUNTERPART = {
    'POW_LIMB_SLOTS': "POW_WORDS * 12 = 108, the padded limb buffer (99 real limbs + 9 zero padding). "
                      "An earlier reason here said 120, which was never this constant's value. "
                      "Production computes it inline as "
                      "`[0u32; POW_WORDS * N2]` (header.rs:205) rather than naming it; POW_WORDS is "
                      "pinned, and the padding is checked end to end by formal/kat/pow_vectors.json, "
                      "whose export asserts the tail past POW_LIMBS is zero",
    'TX_COUNT_BOUND': "p - 1, the bound Specie.Machines.DecodeRefinement.BodyGate imposes on the transaction count. "
                      "Production has NO count cap by design (tx_wire.rs:744-745 — pre-allocating on an "
                      "attacker-controlled u32 was itself a DoS), so there is nothing to compare it "
                      "against; the bound is supplied by MAX_PAYLOAD and WIRE_FIXED instead. This absence "
                      "IS, assembled in formal/Specie/Block/CV2TxCount.lean",
}



GENERIC_LIST_PINS = {
    'accepted_rules_singleton_iff',
    'rulesVersion_eq_of_singleton',
    'not_accepted_of_ne',
}

REQUIRED_PINS = {
    'ACCEPTED_RULES': "the deployed rulesVersion, pinned as `Q.ACCEPTED_RULES = [1]` at ConcreteBlock's "
                      "payload-specialized endpoint. Without a NUMERIC pin that endpoint's "
                      "`hdr.rulesVersion = 1` conclusion rests on an unchecked configuration literal",
}


def _enclosing_decl(src, pos):
    last = None
    for m in re.finditer(r'^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*'
                         r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'!?]*)", src[:pos], re.M):
        last = m.group(1)
    return last


def lean_pins(mutate=None):
    """Map each Lean pin name to the set of values it is pinned to."""
    out = {}
    for LEAN_DIR in LEAN_DIRS:
      for f in sorted(os.path.relpath(os.path.join(dp, f2), os.path.join(ROOT, LEAN_DIR))
                      for dp, _, fns in os.walk(os.path.join(ROOT, LEAN_DIR))
                      for f2 in fns if f2.endswith('.lean')):
          if not f.endswith('.lean'):
              continue
          src = open(os.path.join(ROOT, LEAN_DIR, f)).read()
          if mutate:
              src = mutate(f, src)
          src = re.sub(r'/-.*?-/', '', src, flags=re.S)
          src = re.sub(r'--.*', '', src)
          for m in re.finditer(r'^(?:def|abbrev) ([A-Z][A-Z0-9_]+) : (?:Int|Nat) := (.+)$', src, re.M):
              lit = m.group(2).strip()
              if re.fullmatch(r'\d+', lit):
                  out.setdefault(m.group(1), set()).add(int(lit))
              elif re.fullmatch(r'0x[0-9a-fA-F]+', lit):
                  out.setdefault(m.group(1), set()).add(int(lit, 16))
          for m in re.finditer(r'\bQ\.([A-Z][A-Z0-9_]+)\s*=\s*(\d+)', src):
              out.setdefault(m.group(1), set()).add(int(m.group(2)))
          for m in re.finditer(r'\bQ\.([A-Z][A-Z0-9_]+)\s*=\s*\[([^\]]*)\]', src):
              items = [x.strip() for x in m.group(2).split(',') if x.strip()]
              if items and all(re.fullmatch(r'\d+', x) for x in items):
                  for x in items:
                      out.setdefault(m.group(1), set()).add(int(x))
              elif _enclosing_decl(src, m.start()) in GENERIC_LIST_PINS:
                  pass
              else:
                  out.setdefault(m.group(1), set()).add(-1)
    return out


def _eval(expr, known):
    e = re.sub(r'\b0[xX][0-9a-fA-F_]+\b', lambda m: m.group(0).replace('_', ''), expr)
    e = re.sub(r'\b\d[\d_]*\b', lambda m: m.group(0).replace('_', ''), e)
    e = e.replace('u64', '').replace('u32', '').replace('usize', '').strip()
    m = re.fullmatch(r'0x([0-9a-fA-F]+)', e)
    if m:
        return int(m.group(1), 16)
    if re.fullmatch(r'\d+', e):
        return int(e)
    e = e.replace('(', '').replace(')', '')
    m = re.fullmatch(r'([A-Z][A-Z0-9_]*)\s*([-+])\s*(\d+)', e)
    if m and m.group(1) in known:
        return known[m.group(1)] + (int(m.group(3)) if m.group(2) == '+' else -int(m.group(3)))
    if re.fullmatch(r'[A-Z][A-Z0-9_]*', e) and e in known:
        return known[e]
    m = re.fullmatch(r'(\d+)\s*<<\s*([A-Z][A-Z0-9_]*|\d+)', e)
    if m:
        sh = int(m.group(2)) if m.group(2).isdigit() else known.get(m.group(2))
        if sh is not None:
            return int(m.group(1)) << sh
    m = re.fullmatch(r'(\d+)\s*<<\s*([A-Z][A-Z0-9_]*|\d+)\s*-\s*(\d+)', e)
    if m:
        sh = int(m.group(2)) if m.group(2).isdigit() else known.get(m.group(2))
        if sh is not None:
            return (int(m.group(1)) << sh) - int(m.group(3))
    if '(' not in expr and ')' not in expr and re.fullmatch(r'[A-Z0-9_\s+\-*]+', e):
        parts = re.split(r'\s*([+\-])\s*', e)
        total, sign, ok = None, 1, True
        for i, part in enumerate(parts):
            if i % 2 == 1:
                sign = 1 if part == '+' else -1
                continue
            prod = 1
            for f in [x.strip() for x in part.split('*')]:
                if re.fullmatch(r'\d+', f):
                    prod *= int(f)
                elif re.fullmatch(r'[A-Z][A-Z0-9_]*', f) and f in known:
                    prod *= known[f]
                else:
                    ok = False
                    break
            if not ok:
                break
            total = prod if total is None else total + sign * prod
        if ok and total is not None:
            return total
    return None


def json_consts():
    import json
    j = json.load(open(os.path.join(ROOT, CONFORMANCE)))
    flat = {}
    def walk(d):
        for k, v in d.items():
            if isinstance(v, dict): walk(v)
            elif isinstance(v, int): flat.setdefault(k, v)
    walk(j)
    return {lean: flat[js] for lean, js in JSON_ALIAS.items() if js in flat}


def run(mutate=None, quiet=False):
    pins, rust = lean_pins(mutate), rust_consts()
    rust.update(json_consts())
    bad, unchecked = [], []
    for name, why in sorted(REQUIRED_PINS.items()):
        if name not in pins:
            bad.append(f'{name}: REQUIRED pin is absent from the Lean corpus, or in a shape this checker '
                       f'does not understand — {why}')
    ambiguous, qualified = _multi_module_consts(), 0
    columns = column_consts()
    if not columns:
        bad.append(f'{COLUMN_GOLDEN} is absent, so the AIR column pins are NOT compared against production '
                   f'— regenerate with: (cd prover/validity && EXTRACT_WRITE=1 cargo test --release '
                   f'--test pq_w24_constraint_extract extract_grouping_constraints)')
    for name, want in sorted(columns.items()):
        if name not in pins:
            bad.append(f'{name} = {want} is emitted into {COLUMN_GOLDEN} from the AIR\'s own constants, but '
                       f'NO Lean pin names it -- the corpus holds no statement about that cell, so a move '
                       f'or an append there is invisible here. Declare it: ci/lean/gen_air_columns.py')
    for name, vals in sorted(pins.items()):
        if len(vals) > 1:
            bad.append(f'{name}: Lean pins it to SEVERAL values {sorted(vals)}')
            continue
        v = next(iter(vals))
        if name in columns:
            want = columns[name]
            if want != v:
                bad.append(f'{name}: Lean {v}, production {COLUMN_GOLDEN} = {want} — the AIR column moved, '
                           f'so every Lean statement naming it is about a DIFFERENT cell')
            else:
                qualified += 1
        elif name in QUALIFIED_PINS:
            relpath, expr, why = QUALIFIED_PINS[name]
            local = qualified_consts(relpath)
            want = _eval(expr, local)
            if want is None:
                bad.append(f'{name}: `{expr}` does not resolve in {relpath} — the qualified comparison '
                           f'cannot run, so this pin is NOT checked ({why})')
            elif want != v:
                bad.append(f'{name}: Lean {v}, production {relpath} `{expr}` = {want} ({why})')
            else:
                qualified += 1
        elif name in ambiguous:
            bad.append(f'{name}: AMBIGUOUS — `pub const {name}` is defined in {len(ambiguous[name])} '
                       f'modules ({", ".join(ambiguous[name][:3])}…); add it to QUALIFIED_PINS naming the '
                       f'module this pin means')
        elif name in rust:
            if rust[name] != v:
                bad.append(f'{name}: Lean {v}, production {rust[name]} ({rust[name]:#x})')
        elif name not in NO_RUST_COUNTERPART:
            unchecked.append(name)
    arrays = lean_array_pins(mutate)
    for name, relpath in sorted(ARRAY_PINS.items()):
        got = arrays.get(name)
        if not got:
            bad.append(f'{name}: declared an ARRAY pin, but the Lean corpus has no '
                       f'`def {name} : List Int := [literals]` — it was renamed, or its elements stopped '
                       f'being literals, and either way the table is no longer compared')
        elif len({tuple(x) for x in got}) > 1:
            bad.append(f'{name}: Lean pins it to SEVERAL different arrays {sorted({tuple(x) for x in got})}')
        else:
            want = rust_array(relpath, name)
            if want is None:
                bad.append(f'{name}: `pub const {name}: [..]` does not resolve to a literal array in '
                           f'{relpath}, so this pin is NOT checked')
            elif want != got[0]:
                bad.append(f'{name}: Lean {got[0]}, production {relpath} = {want}')
            else:
                qualified += 1
    if not quiet:
        for b in bad:
            print(f'  MISMATCH {b}')
        for u in unchecked:
            print(f'  UNCHECKED {u}: Lean pins it but no `pub const {u}` exists — add it to NO_RUST_COUNTERPART '
                  f'with a reason, or fix the name')
        print(f'lean constants: {len(ARRAY_PINS)} array(s) compared elementwise against production')
        print(f'lean constants: {len(pins)} pinned, {len(pins) - len(unchecked) - len(set(NO_RUST_COUNTERPART) & set(pins))} '
              f'compared against production, {len(set(NO_RUST_COUNTERPART) & set(pins))} exempt with a recorded reason, '
              f'{len(bad)} mismatched')
    return len(bad) + len(unchecked)


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        checks = [
            ('one security-fee rate changed (SEC_FEE_BPS[7]: 12 -> 13, one epoch mis-priced)',
             lambda f, s: s.replace('def SEC_FEE_BPS : List Int := [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19]',
                                    'def SEC_FEE_BPS : List Int := [4, 4, 4, 4, 4, 4, 4, 13, 16, 18, 19]')
             if f == 'Machines/SecFee.lean' else s),
            ('DOM_TREE value changed (0x58474353 "XGCS" for 0x584d5353 "XMSS")',
             lambda f, s: s.replace('def DOM_TREE : Int := 1481462611', 'def DOM_TREE : Int := 1481065299')
             if f == 'Machines/AuthPathFold.lean' else s),
            ('a mutated HEX constant (DOM_POW_OUTER)',
             lambda f, s: s.replace('def DOM_POW_OUTER : Nat := 0x5350504F',
                                    'def DOM_POW_OUTER : Nat := 0x5350504E')
             if f == 'Machines/PowSpec.lean' else s),
            ('a one-digit DOM_DIGEST change in a premise hypothesis',
             lambda f, s: s.replace('Q.DOM_DIGEST = 1397773400', 'Q.DOM_DIGEST = 1397773401')),
            ('a changed bridge-mint domain tag',
             lambda f, s: s.replace('Q.DOM_BRIDGE_MINT = 1112362580', 'Q.DOM_BRIDGE_MINT = 1112362581')),
            ('an off-by-one LAST_CHAIN, whose Rust side is the expression `CHAINS - 1`',
             lambda f, s: s.replace('def LAST_CHAIN : Nat := 132', 'def LAST_CHAIN : Nat := 131')),
            ('the corpus stops naming an emitted public input (PI_BLOCK_LOAD dropped)',
             lambda f, s: re.sub(r'abbrev PI_BLOCK_LOAD : Nat := \d+', '', s)
             if f == 'Gen/AirColumns.lean' else s),
            ('a wrong PER_WORD (private const made public for this check)',
             lambda f, s: s.replace('def PER_WORD : Nat := 8', 'def PER_WORD : Nat := 4')),
            ('GROUPS := 17 against work24::NUM_PIS - work24::PI_WORK',
             lambda f, s: s.replace('def GROUPS : Nat := 16', 'def GROUPS : Nat := 17')
             if f == 'RefChainUniform.lean' else s),
        ]
        bad = 0
        _amb = _multi_module_consts()
        print(f'selftest: {len(_amb)} Rust name(s) are defined in >1 module; pinned-and-ambiguous today: '
              f'{sorted(set(lean_pins()) & set(_amb))}')
        if not _amb:
            print('   DEAD CONTROL: no multiply-defined constant found, so the guard tests nothing'); bad += 1
        for label, mut in checks:
            n = run(mutate=mut, quiet=True)
            print(f'selftest: {label} → {"detected" if n else "NOT DETECTED"}')
            bad += (n == 0)
        clean = run(quiet=True)
        print(f'selftest: unmutated → {"clean" if clean == 0 else f"{clean} problems"}')
        sys.exit(1 if (bad or clean) else 0)
    sys.exit(1 if run() else 0)
