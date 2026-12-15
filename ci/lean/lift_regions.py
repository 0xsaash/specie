#!/usr/bin/env python3
"""Drive lift_gen over the regions the authorization chains consume.

Each region names an extracted gate dump, its Lean namespace, and the generated lift module.
For every region the script checks the gate translation against the extracted Lean
definitions, reconciles its range tables with the Lean tables, and checks identity aliases
against their goldens.

Usage: lift_regions.py <region> [...]
"""
import re, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from lift_gen import *
import colsym

REGIONS = {
    'slf_host':         ('block_tx24_slf_host_constraints.txt', 'Specie.Extracted.SlfHost', 'Specie.Gen.LiftSlfHost', 'Specie/Gen/LiftSlfHost.lean'),
    'head_counts':      ('block_tx24_head_counts_constraints.txt', 'Specie.Extracted.HeadCounts', 'Specie.Gen.LiftHeadCounts', 'Specie/Gen/LiftHeadCounts.lean'),
    'change_word':      ('block_tx24_change_word_constraints.txt', 'Specie.Extracted.ChangeWord', 'Specie.Gen.LiftChangeWord', 'Specie/Gen/LiftChangeWord.lean'),
    'w0_mux':           ('block_tx24_w0_mux_constraints.txt', 'Specie.Extracted.W0Mux', 'Specie.Gen.LiftW0Mux', 'Specie/Gen/LiftW0Mux.lean'),
    'slo_seg':          ('block_tx24_slo_seg_constraints.txt', 'Specie.Extracted.SloSeg', 'Specie.Gen.LiftSloSeg', 'Specie/Gen/LiftSloSeg.lean'),
    'slastout':         ('block_tx24_slastout_constraints.txt', 'Specie.Extracted.SlastOut', 'Specie.Gen.LiftSlastOut', 'Specie/Gen/LiftSlastOut.lean'),
    'tx_version':       ('block_tx24_tx_version_constraints.txt', 'Specie.Extracted.TxVersion', 'Specie.Gen.LiftTxVersion', 'Specie/Gen/LiftTxVersion.lean'),
    'op_selectors':     ('block_tx24_op_selectors_constraints.txt', 'Specie.Extracted.OpSelectors', 'Specie.Gen.LiftOpSelectors', 'Specie/Gen/LiftOpSelectors.lean'),
    'padding_tail':     ('block_tx24_padding_tail_constraints.txt', 'Specie.Extracted.PaddingTail', 'Specie.Gen.LiftPaddingTail', 'Specie/Gen/LiftPaddingTail.lean'),
    'anydel':           ('block_tx24_anydel_constraints.txt', 'Specie.Extracted.AnyDel', 'Specie.Gen.LiftAnyDel', 'Specie/Gen/LiftAnyDel.lean'),
    'block_load':       ('block_tx24_block_load_constraints.txt', 'Specie.Extracted.BlockLoad', 'Specie.Gen.LiftBlockLoad', 'Specie/Gen/LiftBlockLoad.lean'),
    'lock_content':     ('block_tx24_lock_content_constraints.txt', 'Specie.Extracted.LockContent', 'Specie.Gen.LiftLockContent', 'Specie/Gen/LiftLockContent.lean'),
    'lock_floor':       ('block_tx24_lock_floor_constraints.txt', 'Specie.Extracted.LockFloor', 'Specie.Gen.LiftLockFloor', 'Specie/Gen/LiftLockFloor.lean'),
    'sec_accum':        ('block_tx24_sec_accum_constraints.txt', 'Specie.Extracted.SecAccum', 'Specie.Gen.LiftSecAccum', 'Specie/Gen/LiftSecAccum.lean'),
    'coinbase_carry':   ('block_tx24_coinbase_carry_constraints.txt', 'Specie.Extracted.CoinbaseCarry', 'Specie.Gen.LiftCoinbaseCarry', 'Specie/Gen/LiftCoinbaseCarry.lean'),
    'sec_div':          ('block_tx24_sec_div_constraints.txt', 'Specie.Extracted.SecDiv', 'Specie.Gen.LiftSecDiv', 'Specie/Gen/LiftSecDiv.lean'),
    'fee_ceiling_full': ('block_tx24_fee_ceiling_full_constraints.txt', 'Specie.Extracted.FeeCeilFull', 'Specie.Gen.LiftFeeCeilFull', 'Specie/Gen/LiftFeeCeilFull.lean'),
    'expiry_full':      ('block_tx24_expiry_full_constraints.txt', 'Specie.Extracted.ExpiryFull', 'Specie.Gen.LiftExpiryFull', 'Specie/Gen/LiftExpiryFull.lean'),
    'op_structure':     ('block_tx24_op_structure_constraints.txt', 'Specie.Extracted.OpStructure', 'Specie.Gen.LiftOpStructure', 'Specie/Gen/LiftOpStructure.lean'),
    'dig_fold':         ('block_tx24_dig_fold_constraints.txt', 'Specie.Extracted.DigFold', 'Specie.Gen.LiftDigFold', 'Specie/Gen/LiftDigFold.lean'),
    'fork_domain':      ('block_tx24_fork_domain_constraints.txt', 'Specie.Extracted.ForkDomain', 'Specie.Gen.LiftForkDomain', 'Specie/Gen/LiftForkDomain.lean'),
    'bridge_welds':     ('block_tx24_bridge_welds_constraints.txt', 'Specie.Extracted.Bridge', 'Specie.Gen.LiftBridgeWelds', 'Specie/Gen/LiftBridgeWelds.lean'),
    'state_rail':       ('block_tx24_state_rail_constraints.txt', 'Specie.Extracted.StateRail', 'Specie.Gen.LiftStateRail', 'Specie/Gen/LiftStateRail.lean'),
    'auth_seam':        ('block_tx24_auth_seam_constraints.txt', 'Specie.Extracted.AuthSeam', 'Specie.Gen.LiftAuthSeam', 'Specie/Gen/LiftAuthSeam.lean'),
    'salt':             ('block_tx24_coinbase_salt_constraints.txt', 'Specie.Extracted.Salt', 'Specie.Gen.LiftSalt', 'Specie/Gen/LiftSalt.lean'),
    'tx_cap':           ('block_tx24_tx_cap_constraints.txt', 'Specie.Extracted.Cap', 'Specie.Gen.LiftCap', 'Specie/Gen/LiftCap.lean'),
    'amount':           ('block_tx24_amount_constraints.txt', 'Specie.Extracted.Amount', 'Specie.Gen.LiftAmount', 'Specie/Gen/LiftAmount.lean'),
    'op_digest':        ('block_tx24_op_digest_constraints.txt', 'Specie.Extracted.OpDigest', 'Specie.Gen.LiftOpDigest', 'Specie/Gen/LiftOpDigest.lean'),
    'placement':        ('block_tx24_placement_constraints.txt', 'Specie.Extracted.Placement', 'Specie.Gen.LiftPlacement', 'Specie/Gen/LiftPlacement.lean'),
    'floor':            ('block_tx24_floor_constraints.txt', 'Specie.Extracted.Floor', 'Specie.Gen.LiftFloor', 'Specie/Gen/LiftFloor.lean'),
    'bridge_opdigest':  ('block_tx24_bridge_opdigest_constraints.txt', 'Specie.Extracted.BridgeOpDigest', 'Specie.Gen.LiftBridgeOpDigest', 'Specie/Gen/LiftBridgeOpDigest.lean'),
    'acb_bind':         ('block_tx24_acb_bind_constraints.txt', 'Specie.Extracted.AcbBind', 'Specie.Gen.LiftAcbBind', 'Specie/Gen/LiftAcbBind.lean'),
    'emission':         ('block_tx24_emission_constraints.txt', 'Specie.Extracted.Emission', 'Specie.Gen.LiftEmission', 'Specie/Gen/LiftEmission.lean'),
    'fee_deriv':        ('block_tx24_fee_deriv_constraints.txt', 'Specie.Extracted.FeeDeriv', 'Specie.Gen.LiftFeeDeriv', 'Specie/Gen/LiftFeeDeriv.lean'),
    'tx_sums':          ('block_tx24_tx_sums_constraints.txt', 'Specie.Extracted.TxSums', 'Specie.Gen.LiftTxSums', 'Specie/Gen/LiftTxSums.lean'),
    'conservation':     ('block_tx24_conservation_constraints.txt', 'Specie.Extracted.Cons', 'Specie.Gen.LiftCons', 'Specie/Gen/LiftCons.lean'),
    'merkle_rails':     ('block_tx24_merkle_rails_constraints.txt', 'Specie.Extracted.Rails', 'Specie.Gen.LiftMerkleRails', 'Specie/Gen/LiftMerkleRails.lean'),
    'grouping':         ('block_tx24_grouping_constraints.txt', 'Specie.Extracted.Grouping', 'Specie.Gen.LiftGrouping', 'Specie/Gen/LiftGrouping.lean'),
    'batch_msg':        ('block_wots24_batch_msg_set_constraints.txt', 'Specie.Extracted.BatchMsg', 'Specie.Gen.LiftBatchMsg', 'Specie/Gen/LiftBatchMsg.lean'),
    'auth_path':        ('block_wots24_auth_path_constraints.txt', 'Specie.Extracted.AuthPath', 'Specie.Gen.LiftAuthPath', 'Specie/Gen/LiftAuthPath.lean'),
    'sig':              ('block_wots24_owner_weld_constraints.txt', 'Specie.Extracted.Sig', 'Specie.Gen.LiftSig', 'Specie/Gen/LiftSig.lean'),
}
SIG_REGIONS = {'batch_msg', 'auth_path', 'sig'}
SAT_GATED = {'placement', 'acb_bind', 'emission', 'tx_sums', 'merkle_rails', 'batch_msg', 'auth_path', 'sig'}
HEARTBEATS = {}
PRODUCT_BOUNDS = {'fee_deriv'}

def _identity_goldens():
    import json
    here = os.path.dirname(os.path.abspath(__file__))
    tbl = json.load(open(os.path.join(here, 'gate_identity_regions.json')))
    by_ns = {v['ns']: v for v in tbl.values() if v.get('lift')}
    out = {name: by_ns[tup[1]]['golden'] for name, tup in REGIONS.items() if tup[1] in by_ns}
    assert len(out) >= 30, (f'only {len(out)} identity region(s) resolved from gate_identity_regions.json '
                            f'— the namespace keys stopped matching REGIONS, so pinned regions would be '
                            f'treated as positional and their lifts skipped')
    return out


IDENTITY_GOLDENS = _identity_goldens()



def _lean_table(name):
    src = open(os.path.join(ROOT, 'Specie', 'Machines/LiftCore.lean')).read()
    m = re.search(r'def ' + name + r'[^\n]*:=\s*(\[[^\]]*\])', src, re.S)
    assert m, (f'lift_regions: could not find `def {name}` in Machines/LiftCore.lean. It is one of the premise '
               f'tables the lifts assume — re-point this parser rather than re-typing the table.')
    body = m.group(1)
    rows = re.findall(r'\(([^)]*)\)', body)
    if rows:
        return [tuple(int(x) for x in re.findall(r'-?\d+', r)) for r in rows]
    return [(int(x),) for x in re.findall(r'-?\d+', body)]


def _parse_pub_range_table():
    return {c: (lo, hi) for c, lo, hi in _lean_table('pubRangeTable')}


def _reconcile(pp_small, dranges, bool_cols):
    want_pp = {c: (lo, hi) for c, lo, hi in _lean_table('ppRangeTable')}
    assert pp_small == want_pp, f'ppRangeTable drift: generator {pp_small} vs LiftCore {want_pp}'
    want_rg = {c: (lo, hi) for c, lo, hi in _lean_table('derivedRangeTable')}
    cols01 = {r[0] for r in _lean_table('derived01Cols')}
    bad = []
    for c, (lo, hi) in sorted(dranges.items()):
        if c in want_rg:
            if (lo, hi) != want_rg[c]:
                bad.append(f'col {c}: generator {(lo, hi)} vs derivedRangeTable {want_rg[c]}')
        elif (lo, hi) == (0, 1) and (c in cols01 or c in bool_cols):
            pass
        else:
            bad.append(f'col {c}: {(lo, hi)} is in no LiftCore table (derivedRangeTable / derived01Cols / '
                       f'boolColsList), so nothing discharges it')
    missing = sorted(set(want_rg) - set(dranges))
    assert not bad, 'lift_regions: generator tables disagree with LiftCore:\n  ' + '\n  '.join(bad)
    assert not missing, f'lift_regions: derivedRangeTable rows the generator does not carry: {missing}'

def _parse_pub_range_table():
    src = open(os.path.join(ROOT, 'Specie', 'Machines/LiftCore.lean')).read()
    m = re.search(r'def pubRangeTable[^\n]*:=\s*(\[[^\]]*\])', src)
    assert m, ('lift_regions: could not find `def pubRangeTable` in Machines/LiftCore.lean. It is the source of the '
               'PI ranges the lifts assume — re-point this parser rather than re-typing the table.')
    rows = re.findall(r'\((\d+),\s*(-?\d+),\s*(-?\d+)\)', m.group(1))
    assert rows, f'lift_regions: pubRangeTable parsed empty from `{m.group(1)[:80]}`'
    return {int(c): (int(lo), int(hi)) for c, lo, hi in rows}

def load_identities(tsv, role=None):
    """Loads alias-to-expression identities from a golden, optionally only those of one role."""
    space = colsym.golden_spaces()[tsv]
    out = {}
    for line in open(os.path.join(ROOT, 'extracted', tsv)):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'): continue
        alias, r, expr = line.split('\t', 2)
        if role is None or r == role: out[alias] = colsym.desym(expr, space)
    return out

def check_identity_defs(region, idents_all, defs):
    """Returns problems for golden aliases missing or defined differently in Lean."""
    problems = []
    for alias, expr in sorted(idents_all.items()):
        if alias not in defs:
            problems.append(f'{region}: identity `{alias}` is pinned by the golden but NOT DEFINED in Lean')
        elif defs[alias] != expr:
            problems.append(
                f'{region}: identity `{alias}` is DEFINED WITH A DIFFERENT EXPRESSION than the golden pins '
                f'— the alias no longer denotes the constraint it names.\n  golden: {expr}\n  lean:   {defs[alias]}')
    return problems


ALIAS = r'(?:(?:o|pin_)?gc\d+|oid_[a-z0-9_]+)'


def load_bodies(txt):
    """Reads the gate bodies of an extracted constraint dump."""
    return [l.strip() for l in open(os.path.join(ROOT, 'extracted', txt)) if l.strip() and not l.startswith('#')]

def lean_defs(ns_file):
    """Maps gate aliases to their expression bodies in an extracted Lean module."""
    d = {}
    for line in open(os.path.join(ROOT, ns_file)):
        m = re.match(r'def (' + ALIAS + r') \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$', line.strip())
        if m: d[m.group(1)] = m.group(2)
    return d

def main():
    bool_cols = [int(x) for x in re.search(r'\[(.*)\]', open(os.path.join(ROOT, 'Specie/Gen/LiftBoolCols.lean')).read()).group(1).split(',')]
    pp01 = [0, 1, 2, 3, 6, 7, 8, 32, 33, 34, 35, 36, 39, 40, 41, 42]
    pp_small = {37: (0, 32768), 38: (0, 8192)}
    dranges = {2963: (0, 1), 2957: (0, 1), 2958: (0, 1), 2970: (0, 1), 4824: (0, 1), 3444: (0, 1), 2962: (0, 1), 3445: (0, 1), 2960: (0, 1), 2961: (0, 1), 2965: (0, 1), 4827: (0, 1073741824), 4828: (0, 1073741824),
               2959: (0, 1), 3443: (0, 2), 4377: (0, 1), 2967: (0, 1), 2968: (0, 1), 5395: (0, 1), 531: (0, 131070), 532: (0, 131070),
               538: (0, 904264930), 539: (0, 904264930), 540: (0, 904264930), 541: (0, 904264930),
               527: (0, 904264930), 528: (0, 904264930), 529: (0, 904264930), 530: (0, 904264930),
               4373: (0, 13798)}
    pub_ranges = _parse_pub_range_table()
    _reconcile(pp_small, dranges, set(bool_cols))
    facts = Facts(bool_cols, pp01, pp_small, pub_ranges, dranges)
    import glob
    consumers = {}
    for f in glob.glob(os.path.join(ROOT, 'Specie', '*.lean')):
        base = os.path.basename(f)
        if base.startswith('Extracted') and not base.endswith('Proof.lean'): continue
        src = open(f).read()
        if src.startswith('-- AUTO-GENERATED'): continue
        for ns, g in re.findall(r'Specie\.Extracted\.(\w+)\.(' + ALIAS + r')\b', src): consumers.setdefault(ns, set()).add(g)
        if re.search(r'Specie\.Extracted\.gc\d+\b', src):
            sys.exit(f'{base} names a gate in the bare `Specie.Extracted` namespace, which no region '
                     f'declares. Its gates would be keyed under no region and the lift would NARROW.')
        opened = re.findall(r'^(?:open|namespace)\s+.*?Specie\.Extracted\.(\w+)\b', src, re.M)
        if len(set(opened)) == 1:
            for g in re.findall(r'(?<![\w.])(' + ALIAS + r')\b', src): consumers.setdefault(opened[0], set()).add(g)
    total_fail = 0
    for name in sys.argv[1:]:
        txt, ns, mod, outf = REGIONS[name]
        bodies = load_bodies(txt)
        lean_file = 'Specie/' + ns.split('.')[-1].replace('LockAuth', 'LockAuth') + '.lean'
        lean_file = {'Specie.Extracted.LockAuth': 'Specie/ExtractedLockAuth.lean', 'Specie.Extracted.Cons': 'Specie/Gen/ExtractedConservation.lean',
                     'Specie.Extracted.Rails': 'Specie/Gen/ExtractedMerkleRails.lean'}.get(ns, 'Specie/Gen/Extracted' + ns.split('.')[-1] + '.lean')
        defs = lean_defs(lean_file)
        pairs = []
        need = consumers.get(ns.split('.')[-1], set())
        for i, b in enumerate(bodies):
            g = f'gc{i}'
            assert g in defs, (name, g)
            assert defs[g] == lean(parse(b)), (name, g, defs[g][:80], lean(parse(b))[:80])
        if name in IDENTITY_GOLDENS:
            idents = load_identities(IDENTITY_GOLDENS[name], role='lift')
            all_idents = load_identities(IDENTITY_GOLDENS[name])
            unknown = sorted(a for a in need if not re.fullmatch(r'gc\d+', a) and a not in all_idents)
            assert not unknown, (f'{name}: consumers name aliases absent from the identity golden: {unknown}')
            by_lean = {}
            for b in bodies: by_lean.setdefault(lean(parse(b)), []).append(b)
            # lift does not begin with the `-- AUTO-GENERATED` line the skip tests for, so the lift counted
            idprob = check_identity_defs(name, all_idents, defs)
            assert not idprob, '\n'.join(idprob)
            def _order(a):
                m = re.fullmatch(r'(?:o|pin_)?gc(\d+)', a)
                return (0, int(m.group(1)), '') if m else (1, 0, a)
            for alias in sorted(idents, key=_order):
                assert alias in defs, (name, alias, 'alias not emitted by the extractor')
                hits = by_lean.get(idents[alias], [])
                assert len(hits) == 1, (
                    f'{name}: identity `{alias}` resolves to {len(hits)} txt bodies — '
                    f'{"GONE or CHANGED" if not hits else "AMBIGUOUS"}; reconcile, do not re-point it')
                pairs.append((alias, hits[0]))
        else:
            for i, b in enumerate(bodies):
                g = f'gc{i}'
                if g in need: pairs.append((g, b))
        if not pairs:
            print(f'{name}: no consumer references — skipped'); continue
        text, failures = emit_module(ns, pairs, facts, mod, [lean_file.replace('/', '.').replace('.lean', '')], None, sat_gated=(name in SAT_GATED), heartbeats=HEARTBEATS.get(name, 4000000), product_bounds=(name in PRODUCT_BOUNDS), sig=(name in SIG_REGIONS))
        open(os.path.join(ROOT, outf), 'w').write(text)
        print(f'{name}: {len(pairs)} gates, {len(pairs) - len(failures)} lifted, {len(failures)} NOT liftable from the facts')
        for g, why in failures: print(f'   {g}: {why}')
        total_fail += len(failures)
    return total_fail

def identity_def_mismatch_is_detected():
    idents = {'ogc1': '(FIRST * (l 7))', 'pin_gc3': '(LAST * (pub_ 66))'}
    ok = {'ogc1': '(FIRST * (l 7))', 'pin_gc3': '(LAST * (pub_ 66))'}
    assert check_identity_defs('t', idents, ok) == [], 'matching definitions must pass'
    mutated = dict(ok, ogc1='0')
    probs = check_identity_defs('t', idents, mutated)
    assert len(probs) == 1 and 'DIFFERENT EXPRESSION' in probs[0], probs
    missing = {k: v for k, v in ok.items() if k != 'pin_gc3'}
    probs = check_identity_defs('t', idents, missing)
    assert len(probs) == 1 and 'NOT DEFINED' in probs[0], probs
    print('identity-def control OK: matching passes; a rewritten body and a missing pin row both fail')


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        identity_def_mismatch_is_detected(); sys.exit(0)
    sys.exit(1 if main() else 0)
