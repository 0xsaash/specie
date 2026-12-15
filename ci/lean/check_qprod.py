#!/usr/bin/env python3
"""Checks that every literal in RefChainPrim.Qprod equals the production value.

Qprod is the Lean parameter set claimed to be the one the chain runs. Its fields are a record
literal, which check_lean_consts.py cannot read, so this script compares each field against the
Rust constants in prover/validity/src and conformance/consensus_constants.json. The lane parameter
sets QT and QB are checked for their non-zero numeric literals. A zero is read as a field the lane
does not use, and the number of such skips is printed.
Prints a count and exits 0, or exits 1 naming every field that disagrees.
"""
import json, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), '..', '..'))
RS = ('prover/validity/src/state_machine.rs', 'prover/validity/src/hash.rs', 'prover/validity/src/registry_w24.rs',
      'prover/validity/src/bridge_register.rs', 'prover/validity/src/digest_w24.rs', 'prover/validity/src/header.rs',
      'prover/validity/src/indexed_tree_w24.rs', 'prover/validity/src/nullifier_w24.rs')

EXEMPT = {
    'MAX_TARGET_NBITS':
        'no pub const and no conformance key — the LAUNCH difficulty ceiling, an open protocol decision. '
        'The value is the fixture\'s 0x1e010000 = 2^232, which conformance/difficulty_kats.json and '
        'prover/validity/tests/difficulty.rs both label "testnet sizing".',
}

def rust_consts():
    out = {}
    for f in RS:
        p = os.path.join(ROOT, f)
        if not os.path.exists(p):
            continue
        for m in re.finditer(r'pub const ([A-Z][A-Z0-9_]*): [a-z0-9]+ = ([^;]+);', open(p).read()):
            out.setdefault(m.group(1), m.group(2).strip())
    return out

def signing_domain(network='Mainnet'):
    p = os.path.join(ROOT, 'prover/validity/src/signing_domain.rs')
    if not os.path.exists(p):
        return None, None
    src = open(p).read()
    mid = re.search(r'^\s*' + network + r'\s*=\s*(\d+)\s*,', src, re.M)
    msch = re.search(r'fn fork_schedule\(self\)(.*?)\n    \}', src, re.S)
    sched = None
    if msch:
        arm = re.search(r'Network::' + network + r'\s*=>\s*&\[([^\]]*)\]', msch.group(1))
        if arm:
            pairs = re.findall(r'\(\s*(\d+)\s*,\s*(\d+)\s*\)', arm.group(1))
            sched = '[' + ', '.join(f'({h}, {f})' for h, f in pairs) + ']'
    return (int(mid.group(1)) if mid else None), sched

def ev(x, rs):
    if re.fullmatch(r'[0-9_]+|0x[0-9a-fA-F_]+', x):
        x = x.replace('_', '')
    if x.startswith('0x'):
        return int(x, 16)
    m = re.fullmatch(r'\(1u64 << (\d+)\) - 1', x)
    if m:
        return (1 << int(m.group(1))) - 1
    if x == '1u64 << DEPTH':
        return 1 << 30
    m = re.fullmatch(r'SIG_CLASSES\[SIG_CLASSES.len\(\) - 1\]', x)
    if m:
        cls = re.search(r'pub const SIG_CLASSES[^=]*=\s*\[([^\]]*)\]',
                        open(os.path.join(ROOT, 'prover/validity/src/state_machine.rs')).read())
        return int(re.findall(r'\d+', cls.group(1))[-1]) if cls else None
    try:
        return int(x)
    except ValueError:
        return None

def main():
    src = open(os.path.join(ROOT, 'formal/instances/RefChainPrim.lean')).read()
    m = re.search(r'^def Qprod : Params :=\s*\{(.*?)\}\s*$', src, re.S | re.M)
    if not m:
        print('check_qprod.py: Qprod not found in RefChainPrim.lean', file=sys.stderr); return 2
    body = re.sub(r'--.*', '', m.group(1))
    fields = {k: v.strip() for k, v in
              re.findall(r'([A-Za-z][A-Za-z0-9_]*)\s*:=\s*(\[[^\]]*\]|[^,}]+)', body)}
    if not fields:
        print('check_qprod.py: no fields parsed from Qprod', file=sys.stderr); return 2

    hoisted = {n: int(v) for n, v in re.findall(r'^def ([A-Z][A-Z0-9_]*) : (?:Int|Nat) := (\d+)\s*$', src, re.M)}
    def _resolve(lit):
        m_ = re.fullmatch(r'(?:Specie\.RefChainPrim\.)?([A-Z][A-Z0-9_]*)', lit.strip())
        return str(hoisted[m_.group(1)]) if m_ and m_.group(1) in hoisted else lit

    rs = rust_consts()
    conf = json.load(open(os.path.join(ROOT, 'conformance/consensus_constants.json')))
    _net_id, _fork_sched = signing_domain('Mainnet')
    prod = {
        'MAX_RELEASE_AMOUNT': (ev(rs['MAX_RELEASE_AMOUNT'], rs), 'state_machine.rs MAX_RELEASE_AMOUNT'),
        'FLOOR': (ev(rs['FLOOR'], rs), 'state_machine.rs FLOOR'),
        'A_MAX': (ev(rs['A_MAX'], rs), 'hash.rs A_MAX'),
        'MAX_INPUTS': (ev(rs['MAX_INPUTS'], rs), 'state_machine.rs MAX_INPUTS'),
        'MAX_OUTPUTS': (ev(rs['MAX_OUTPUTS'], rs), 'state_machine.rs MAX_OUTPUTS'),
        'MAXCB': (ev(rs['MAXCB'], rs), 'state_machine.rs MAXCB'),
        'CAPACITY': (ev(rs['CAPACITY'], rs), 'indexed_tree_w24.rs CAPACITY'),
        'AGG_LAG': (ev(rs['AGG_LAG'], rs) if 'AGG_LAG' in rs else None, 'AGG_LAG'),
        'REGISTRATION_FEE': (ev(rs['REGISTRATION_FEE'], rs), 'bridge_register.rs REGISTRATION_FEE'),
        'DOM_DIGEST': (ev(rs['DOM_DIGEST'], rs), 'digest_w24.rs DOM_DIGEST'),
        'DOM_LAST_OUTPUT': (ev(rs['DOM_LAST_OUTPUT'], rs) if 'DOM_LAST_OUTPUT' in rs else None,
                            'digest_w24.rs DOM_LAST_OUTPUT'),
        'netId': (_net_id, 'signing_domain.rs Network::Mainnet discriminant'),
        'DOM_BRIDGE_MINT': (ev(rs['DOM_BRIDGE_MINT'], rs), 'hash.rs DOM_BRIDGE_MINT'),
        'DOM_REGISTRY': (ev(rs['DOM_REGISTRY'], rs), 'registry_w24.rs DOM_REGISTRY'),
        'DOM_NULLIFIER': (ev(rs['DOM_NULLIFIER'], rs), 'DOM_NULLIFIER'),
        'DOM_BRIDGE_ROOT': (ev(rs['DOM_BRIDGE_ROOT'], rs), 'hash.rs DOM_BRIDGE_ROOT'),
        'F_FEE': (ev(rs['F_FEE'], rs) if 'F_FEE' in rs else conf['f_fee_units'],
                  'F_FEE / conformance f_fee_units'),
        'DOM_CHAIN_ID': (ev(rs['DOM_CHAIN_ID'], rs), 'bridge_register.rs DOM_CHAIN_ID'),
        'DOM_BRIDGE_SALT': (ev(rs['DOM_BRIDGE_SALT'], rs), 'hash.rs DOM_BRIDGE_SALT'),
        'MAX_BLOCK_LOAD': (ev(rs['TOP_SIG_CLASS'], rs), 'state_machine.rs TOP_SIG_CLASS'),
        'MAX_PAYLOAD': (ev(rs['MAX_PAYLOAD'], rs), 'state_machine.rs MAX_PAYLOAD'),
        'FORMAT_VERSION': (ev(rs['FORMAT_VERSION'], rs), 'header.rs FORMAT_VERSION'),
        'FUTURE_BOUND': (12 * conf['block_interval_seconds'], '12 x conformance block_interval_seconds'),
    }
    bad, ok = [], 0
    for f, lit in fields.items():
        if f in EXEMPT:
            print(f"  exempt  {f:<18} {EXEMPT[f][:84]}")
            continue
        if f == 'forkSchedule':
            if _fork_sched is None:
                bad.append('forkSchedule: signing_domain.rs schedule did not parse — '
                           'the comparison cannot be made')
            elif lit.replace(' ', '') == _fork_sched.replace(' ', ''):
                ok += 1
                print(f"  ok      {f:<18} {lit}  == signing_domain.rs Network::Mainnet.fork_schedule()")
            else:
                bad.append(f'forkSchedule: Qprod has {lit}, '
                           f'signing_domain.rs Mainnet has {_fork_sched}')
            continue
        if f == 'ACCEPTED_RULES':
            want = f"[{conf['rules_version']}]"
            if lit.replace(' ', '') == want:
                ok += 1; print(f"  ok      {f:<18} {lit}  == [conformance rules_version]")
            else:
                bad.append(f"{f}: Qprod has {lit}, conformance rules_version gives {want}")
            continue
        if f not in prod or prod[f][0] is None:
            bad.append(f"{f}: no production value resolved — the comparison cannot be made")
            continue
        got = ev(_resolve(lit), rs)
        want, src_name = prod[f]
        if got == want:
            ok += 1; print(f"  ok      {f:<18} {want}  == {src_name}")
        else:
            bad.append(f"{f}: Qprod has {got}, {src_name} has {want}")
    missing = set(prod) - set(fields) - set(EXEMPT)
    for f in sorted(missing):
        bad.append(f"{f}: production defines it and Qprod does not carry it")
    for b in bad:
        print(f"  MISMATCH {b}", file=sys.stderr)
    print(f"Qprod: {ok} field(s) match production, {len(EXEMPT)} exempt with a reason, {len(bad)} problem(s)")
    n_qprod_bad = len(bad)
    for relpath, nm in (('formal/instances/RefChainTx.lean', 'QT'),
                        ('formal/instances/RefChainRingTwin.lean', 'QB')):
        src2 = open(os.path.join(ROOT, relpath)).read()
        m2 = re.search(rf'^def {nm} : Params :=\s*\{{(.*?)\}}\s*$', src2, re.S | re.M)
        if not m2:
            bad.append(f'{nm}: not found in {relpath} — the comparison cannot be made')
            continue
        body2 = re.sub(r'--.*', '', m2.group(1))
        f2 = {k: v.strip() for k, v in
              re.findall(r'([A-Za-z][A-Za-z0-9_]*)\s*:=\s*(\[[^\]]*\]|[^,}]+)', body2)}
        if not f2:
            bad.append(f'{nm}: no fields parsed from {relpath}')
            continue
        lit_ok = skipped = 0
        for fld, lit in sorted(f2.items()):
            if not re.fullmatch(r'\d+', lit):
                skipped += 1; continue
            if lit == '0':
                skipped += 1; continue
            if fld == 'netId':
                if _net_id is None:
                    bad.append(f'{nm}.netId: signing_domain.rs discriminant did not parse')
                elif int(lit) == _net_id:
                    lit_ok += 1
                else:
                    bad.append(f'{nm}.netId: {lit}, signing_domain.rs Mainnet is {_net_id}')
                continue
            if fld not in prod or prod[fld][0] is None:
                bad.append(f'{nm}.{fld}: non-zero literal {lit} with no production value resolved')
                continue
            want2, src_name2 = prod[fld]
            if ev(lit, rs) == want2:
                lit_ok += 1
            else:
                bad.append(f'{nm}.{fld}: {lit}, {src_name2} has {want2}')
        print(f"{nm}: {lit_ok} non-zero literal(s) match production, {skipped} field(s) carry no numeric "
              f"claim (zeroed or symbolic)")

    for b in bad[n_qprod_bad:]:
        print(f"  MISMATCH {b}", file=sys.stderr)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
