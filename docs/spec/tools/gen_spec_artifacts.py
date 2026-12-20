#!/usr/bin/env python3
"""Generate (--write) or check the explicit spec artifact bundle and supplemental constants.

Derives docs/spec/generated/profile-consts.tex (source-derived limits and envelope pins) and
docs/spec/spec-artifacts.json (sha256, size and normative scope of each published artifact) from
the conformance exports, profiles and prover/node sources, after cross-checking them.
Without --write it fails if either file is stale, or if the specification's reference-values
table, bundle digest or bundle version do not match the manifest. It also refuses any artifact
that contains the source mainnet genesis identifier.

Usage: gen_spec_artifacts.py [--write]
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]

def check_field_sum_bounds(c):
    """Check that block public-input amount-limb sums cannot wrap the field."""
    a = c['aggregate_consensus']
    classes = a['sig_classes']
    top = a['top_sig_class']
    segments = a['seg_per_sig_equiv']
    if not classes or classes != sorted(set(classes)) or top != classes[-1]:
        raise ValueError('SIG_CLASSES must be increasing with TOP_SIG_CLASS its maximum')
    if top <= 0 or segments <= 0:
        raise ValueError('capacity constants must be positive')
    p = c['field_prime']
    if top * (2**16 - 1) >= p or (segments * top - 1) * (2**16 - 1) >= p:
        raise ValueError('block PI amount-limb sums may wrap the field')

def check_state_capacity_bound(c, maxcb):
    """Check that the worst-case live-slot count plus one maximum block stays below state capacity."""
    initial = c['emission_initial_units']
    interval = c['halving_interval_blocks']
    floor = c['floor_units']
    hist_max = c['fee_model']['hist_max_height']
    capacity = c['capacity']
    if min(initial, interval, floor, hist_max, capacity, maxcb) <= 0:
        raise ValueError('state-capacity inputs must be positive')

    terminal_issued = (interval - 1) * initial
    era = 1
    while initial >> era:
        terminal_issued += interval * (initial >> era)
        era += 1

    live_bound = terminal_issued // floor + maxcb * hist_max
    block_segments = c['aggregate_consensus']['seg_per_sig_equiv'] * c['aggregate_consensus']['top_sig_class'] - 1
    if live_bound >= capacity:
        raise ValueError('derived live-state occupancy may reach CAPACITY')
    if live_bound + block_segments >= capacity:
        raise ValueError('state-capacity margin does not cover one maximum-class block under payload-root')
    return terminal_issued, live_bound, capacity - live_bound

def conformance_scope(path):
    """Return the scope record for a KAT file, tagging the placement cases that test abstract checks."""
    scope = {'outcome_scope': 'normative for the stated check, not whole-block validity',
             'reason_scope': 'informative', 'abstract_checks': []}
    if path != 'conformance/placement_kats.json':
        return scope
    checks = {
        'range_output': ('slot range', 'IndexOutOfRange'),
        'range_input': ('slot range', 'IndexOutOfRange'),
        'input_wrong_slot': ('slot check', 'InputSlotMismatch'),
        'input_empty_slot': ('slot check', 'InputSlotMismatch'),
        'input_same_slot_twice_in_tx': ('slot check', 'InputSlotConsumed'),
        'input_same_slot_twice_across_txs': ('slot check', 'InputSlotConsumed'),
        'input_created_this_block': ('slot check', 'InputSlotMismatch'),
        'output_occupied_in_parent': ('insertion check', 'OutputSlotOccupied'),
        'output_freed_this_block': ('insertion check', 'OutputSlotOccupied'),
        'output_written_twice': ('insertion check', 'OutputSlotOccupied'),
    }
    seen = set()
    for i, case in enumerate(json.loads((ROOT/path).read_text())['negatives']):
        name = case['name']
        if name not in checks:
            continue
        check, reason = checks[name]
        if name in seen or case['reject'] != reason:
            raise ValueError('abstract-check tag drift: '+name)
        seen.add(name)
        scope['abstract_checks'].append({'case': '/negatives/'+str(i), 'name': name,
            'check': check, 'reason_field': 'reject', 'reason_scope': 'normative'})
    if seen != set(checks):
        raise ValueError('missing tagged placement cases: '+str(set(checks)-seen))
    return scope

def literal(path, name):
    """Read an integer `pub const` from a Rust source file, requiring exactly one definition."""
    text = (ROOT / path).read_text()
    matches = re.findall(r'^pub const '+name+r'\s*:\s*\w+\s*=\s*([^;]+);', text, re.M)
    if len(matches) != 1:
        raise ValueError(f'{path}: expected exactly one {name}')
    expr = matches[0].strip()
    if re.fullmatch(r'\d+', expr): return int(expr)
    if re.fullmatch(r'1\s*<<\s*\d+', expr): return 1 << int(expr.split('<<')[1])
    raise ValueError(f'unsupported constant expression: {expr}')

def check_release_fri(vectors):
    """Require the release fixtures to use the production FRI parameters."""
    config = 'prover/fold/specie-fold/src/config.rs'
    production = tuple(literal(config, name) for name in
                       ('PROD_LOG_BLOWUP', 'PROD_NUM_QUERIES', 'PROD_POW_BITS'))
    if vectors['prod_fri'] is not True or vectors['fri_params'] != str(production):
        raise ValueError(f'release fixtures must use production FRI {production}; regenerate on Linux')

def outputs():
    """Validate all inputs and return the generated constants file and artifact manifest text."""
    c = json.loads((ROOT/'conformance/consensus_constants.json').read_text())
    btc = json.loads((ROOT/'docs/spec/bitcoin-anchor-profile.json').read_text())
    network_params = json.loads((ROOT/'docs/spec/network-parameters.json').read_text())
    if network_params['spec_version'] != c['spec_version']:
        raise ValueError('network parameter publication version differs from the specification')
    publication_genesis = network_params['publication_genesis']
    if publication_genesis != {'identifier_hex':'00'*32,
                               'role':'dummy publication value; not an operational network pin'}:
        raise ValueError('publication genesis must remain the designated dummy value')
    check_field_sum_bounds(c)
    maxcb = literal('prover/validity/src/state_machine.rs','MAXCB')
    if maxcb != 2:
        raise ValueError('MAXCB changed: review the fixed two-position ring-leaf and block-proof PI layouts')
    terminal_issued, state_occupancy_bound, state_capacity_margin = check_state_capacity_bound(c, maxcb)
    reg = json.loads((ROOT/'conformance/registration_kats.json').read_text())
    release = json.loads((ROOT/'node/test/fixtures/release_accept.json').read_text())
    check_release_fri(release)
    d_release = release['d_release']
    if len(d_release) != 8 or any(type(x) is not int or not 0 <= x < c['field_prime'] for x in d_release):
        raise ValueError('release commitment must be eight canonical elements from the production envelope')
    e = reg['envelope_conformance']
    ce = c['registration']['envelope_conformance']
    if (e['release_trace_width'], e['release_num_pis']) != (ce['release_trace_width'], ce['release_num_pis']):
        raise ValueError('registration_kats.json and consensus_constants.json disagree on release envelope dimensions')
    sig = c['signature']
    bridge = next(v for v in c.values() if isinstance(v, dict) and 'max_bridge_proofs' in v)
    if bridge['max_bridge_proofs'] != 32:
        raise ValueError('bridge operation count changed: review the K=32 batched bridge rule')
    if (sig['wots_w'], sig['wots_chain_len'], sig['wots_chains']) != (4, 3, 133):
        raise ValueError('WOTS profile change requires revising the base-4 algorithm')
    macros = {
        'valMAXCB': maxcb,
        'valMAXRELEASEPROOFBYTES': literal('prover/validity/src/tx_wire.rs','MAX_RELEASE_PROOF_BYTES'),
        'valMAXRELEASEVKBYTES': literal('prover/validity/src/tx_wire.rs','MAX_RELEASE_VK_BYTES'),
        'valEnvelopeVersion': reg['supported_envelope_versions'][0],
        'valReleaseTraceWidth': e['release_trace_width'],
        'valReleaseNumPis': e['release_num_pis'],
        'valBTCAnchorVersion': btc['anchor_version'],
        'valBTCAnchorPayloadBytes': btc['anchor_payload_bytes'],
        'valBTCAnchorConfirmations': btc['minimum_confirmations'],
        'valBTCFinalizationDepth': btc['minimum_specie_depth'],
        'valTerminalIssuedUnits': f'{terminal_issued:,}'.replace(',', '{,}'),
        'valStateOccupancyBound': f'{state_occupancy_bound:,}'.replace(',', '{,}'),
        'valStateCapacityMargin': f'{state_capacity_margin:,}'.replace(',', '{,}'),
    }
    if reg['supported_envelope_versions'] != [1]:
        raise ValueError('new envelope versions require a spec/profile review')
    tex = '% GENERATED by docs/spec/tools/gen_spec_artifacts.py; source-derived limits and envelope pins.\n'
    tex += ''.join('\\newcommand{\\'+k+'}{'+str(v)+'}\n' for k,v in macros.items())
    tex += '\\newcommand{\\valBTCAnchorMagic}{'+btc['anchor_magic_ascii']+'}\n'
    tex += '\\newcommand{\\valBTCAnchorScriptPrefix}{'+btc['script_prefix_hex']+'}\n'
    tex += '\\newcommand{\\valBTCGenesisHash}{'+btc['bitcoin_genesis_hash_display']+'}\n'
    tex += '\\newcommand{\\valBTCConsensusPin}{'+btc['bitcoin_core_consensus_reference']+'}\n'
    tex += '\\newcommand{\\valDReleaseFirst}{'+','.join(str(x) for x in d_release[:4])+'}\n'
    tex += '\\newcommand{\\valDReleaseLast}{'+','.join(str(x) for x in d_release[4:])+'}\n'
    chainparams = (ROOT/'node/src/chainstate/chainparams.cpp').read_text()
    targets = re.findall(r'^static constexpr uint256 MAINNET_POW_LIMIT\{"([0-9a-f]{64})"\};', chainparams, re.M)
    if len(targets) != 1:
        raise ValueError('expected one exact mainnet maximum target')
    target = int(targets[0], 16)
    if target != 1 << 232:
        raise ValueError('maximum target changed: review its compact encoding')
    if (network_params['max_target_hex'] != targets[0]
            or network_params['max_target_compact'] != '0x1e010000'):
        raise ValueError('published maximum target differs from source')
    tex += '\\newcommand{\\valMAXTARGET}{2^{232}}\n'
    tex += '\\newcommand{\\valMAXTARGETCOMPACT}{'+network_params['max_target_compact'][2:]+'}\n'
    tex += '\\newcommand{\\valPublicationGenesisId}{'+publication_genesis['identifier_hex']+'}\n'
    domain_source = (ROOT/'prover/validity/src/signing_domain.rs').read_text()
    if network_params['launch_fork_schedule'] != [[0,0]]:
        raise ValueError('published signing-domain launch schedule changed')
    for network in ['mainnet', 'testnet', 'regtest']:
        ids = re.findall(r'^\s*'+network.title()+r'\s*=\s*(\d+),', domain_source, re.M)
        if len(ids) != 1:
            raise ValueError('exported signing network identifier differs from source')
        if network_params['signing_network_ids'][network] != int(ids[0]):
            raise ValueError('published signing network identifier differs from source')
        if not re.search(r'Network::'+network.title()+r'\s*=>\s*&\[\(0,\s*0\)\]', domain_source):
            raise ValueError('signing-domain schedule changed: review the published launch schedule')
        tex += '\\newcommand{\\val'+network.title()+'NetworkId}{'+ids[0]+'}\n'
    if btc != {
        'profile_version': 1,
        'bitcoin_network': 'mainnet',
        'bitcoin_genesis_hash_display': '000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f',
        'bitcoin_core_consensus_reference': '27472a542c605df547b957dd947fa301f6efa63a',
        'anchor_magic_ascii': 'SPCA',
        'anchor_magic_by_network': {'mainnet': 'SPCA', 'testnet': 'SPCT', 'regtest': 'SPCR'},
        'anchor_version': 1,
        'script_prefix_hex': '6a2d',
        'anchor_payload_bytes': 45,
        'minimum_confirmations': 6,
        'minimum_specie_depth': 6,
        'commitment': 'specie_header_identifier',
    }:
        raise ValueError('Bitcoin anchor profile changed: review the wire format and finality rule')
    # Deliberate whitelist: fixtures outside it do not acquire normative authority.
    roles = {
        'conformance/consensus_constants.json':'consensus numeric values; genesis_constants and registration.envelope_conformance.min_* are informative export metadata; exact network and verifier pins are specified separately',
        'docs/spec/generated/consts.tex':'generated rendering of consensus constants',
        'docs/spec/generated/profile-consts.tex':'source-derived limits and envelope pins',
        'docs/spec/poseidon2-w24-profile.json':'complete width-24 permutation profile',
        'docs/spec/bitcoin-anchor-profile.json':'Bitcoin mainnet binding, anchor wire format and confirmation floor',
        'conformance/registration_kats.json':'supported_envelope_versions, release_trace_width and release_num_pis normative; envelope_conformance.min_* describe the standalone prover configuration and do not select the recursive release envelope; vectors constrain their stated cases only',
        'node/test/fixtures/release_accept.json':'production release-envelope D_release and release acceptance cases',
        'docs/spec/network-parameters.json':'maximum target and signing domains normative; publication_genesis is an illustrative dummy, not an operational network pin',
        'prover/validity/src/signing_domain.rs':'Network::fork_schedule launch entries only',
        'docs/spec/verifier-profile.json':'proof verifier source, build, runtime settings, formats and artifact digests',
        'docs/spec/verifier-profile/release-common.bin':'trusted release-envelope common circuit data',
        'docs/spec/verifier-profile/reference-verifier-linux-x86_64.so.gz':'designated proof-verifier binary at the profile entry points',
        'conformance/mainnet/fold_vk.bin':'depth-7 chain-aggregate verifier data; network bindings as recorded in the verifier profile',
        'conformance/regtest/fold_vk.bin':'depth-3 chain-aggregate verifier data; network bindings as recorded in the verifier profile',
    }
    vectors = ['tx','registry','payload','producer_body','parse_boundary','placement','difficulty','execution','nullifier','bridge_lock','bridge_release','coinbase','history_accumulator','fee_model']
    for name in vectors:
        roles['conformance/'+name+'_kats.json']='conformance cases only; not network genesis or verifier designation'
    records=[]
    genesis_values = re.findall(r'^static constexpr uint256 MAINNET_GENESIS_HASH\{"([0-9a-f]{64})"\};', chainparams, re.M)
    if len(genesis_values) != 1:
        raise ValueError('expected one source mainnet genesis identifier for the publication check')
    genesis_bytes = bytes.fromhex(genesis_values[0])
    undisclosed = (genesis_bytes, genesis_bytes[::-1], genesis_bytes.hex().encode(),
                   genesis_bytes[::-1].hex().encode())
    for path,scope in sorted(roles.items()):
        data=tex.encode() if path=='docs/spec/generated/profile-consts.tex' else (ROOT/path).read_bytes()
        publication_data = gzip.decompress(data) if path.endswith('.gz') else data
        if any(value in publication_data for value in undisclosed):
            raise ValueError('artifact exposes the source mainnet genesis identifier: '+path)
        record = {'path':path,'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'normative_scope':scope}
        if path.endswith('_kats.json'):
            record['conformance'] = conformance_scope(path)
        records.append(record)
    manifest={'bundle_version':5,'spec_version':c['spec_version'],'rules_version':c['rules_version'],
              'export_version':json.loads((ROOT/'conformance/VERSION').read_text())['export_version'],
              'network_designation':{'parameters':'docs/spec/network-parameters.json',
                  'max_target_hex':network_params['max_target_hex'], 'max_target_compact':network_params['max_target_compact'],
                  'signing_network_ids':network_params['signing_network_ids'],
                  'launch_fork_schedule':network_params['launch_fork_schedule'],
                  'publication_genesis':publication_genesis, 'verifier_profile':'docs/spec/verifier-profile.json',
                  'genesis_rule':'the selected network definition fixes the exact header and identifier subject to the specification genesis-validity requirements'},
              'files':records}
    return tex, json.dumps(manifest,indent=2)+'\n'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    tex,manifest=outputs()
    errors=[]
    for path,expected in [('docs/spec/generated/profile-consts.tex',tex),('docs/spec/spec-artifacts.json',manifest)]:
        p=ROOT/path
        if args.write:p.write_text(expected)
        elif not p.exists() or p.read_text()!=expected:errors.append(path)
    if not args.write:
        spec = (ROOT/'docs/spec/specie-data-structures-spec.tex').read_text()
        table = spec.split(r'\label{app:kat}', 1)[1].split(r'\end{tabular}', 1)[0]
        table_paths = set(re.findall(r'\\path\{([^{}]+)\}', table))
        for entry in json.loads(manifest)['files']:
            name = Path(entry['path']).name
            if name.endswith('_kats.json') and name not in table_paths:
                errors.append('reference-values table: '+name)
        digest = hashlib.sha256(manifest.encode()).hexdigest()
        if '% SPEC_ARTIFACT_BUNDLE_SHA256: '+digest not in spec:
            errors.append('specification bundle digest')
        bundle_section = spec.split(r'\paragraph{Normative artifact bundle.}', 1)[1].split(r'\begin{longtable}', 1)[0]
        printed_digests = re.findall(r'\\texttt\{([0-9a-f]{64})\}', bundle_section)
        if printed_digests != [digest]:
            errors.append('printed specification bundle digest')
        if f"Bundle version ${json.loads(manifest)['bundle_version']}$" not in bundle_section:
            errors.append('printed specification bundle version')
    if errors:
        print('STALE spec artifacts:', ', '.join(errors));return 1
    print('Spec artifact bundle and source-derived constants '+('written' if args.write else 'match'))
    return 0

if __name__=='__main__':raise SystemExit(main())
