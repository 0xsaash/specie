#!/usr/bin/env python3
"""Check the published verifier snapshot's artifacts, source and recorded evidence.

Reads docs/spec/verifier-profile.json and verifies that every recorded artifact matches its size
and SHA-256, that the gzipped reference binary decompresses to the recorded digest, and that the
pinned source trees have no production changes. Trees are compared by their Git object IDs, which
depend only on content, so the check does not need the commit the profile was exported from. It also cross-checks
the export metadata, genesis bindings, runtime constants, release public-input layout, acceptance
report and validation record against the source and conformance vectors.

Usage: python3 docs/spec/tools/check_release_profile.py (exits with a message on any mismatch)
"""
import gzip
import hashlib
import json
import re
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]


def recorded_bins(profile):
    """Return the cargo bin targets named by the profile's recorded build command."""
    argv = profile['build']['command'].split()
    return {argv[i + 1] for i, a in enumerate(argv) if a == '--bin' and i + 1 < len(argv)}


def outside_recorded_build(path, bins):
    """Tell whether a path lies outside the compilation closure of the recorded build."""
    if '/vendor/' in path or path.startswith('vendor/'):
        return False
    parts = path.split('/')
    for i, part in enumerate(parts[:-1]):
        if part in ('tests', 'benches') and 'src' not in parts[:i]:
            return True
    head, _, tail = path.rpartition('/src/bin/')
    return bool(head) and tail.endswith('.rs') and '/' not in tail and tail[:-3] not in bins


def overlay_index(entries):
    """Split source_overlay into path-only exemptions and content-pinned (sha256) exemptions."""
    paths, pinned = set(), {}
    for a in entries:
        if a.get('sha256'):
            pinned[a['path']] = a['sha256']
        else:
            paths.add(a['path'])
    return paths, pinned


def production_changes(paths, overlays, bins, content_overlays=None):
    """Return the changed paths that could reach the published verifier binary."""
    content_overlays = content_overlays or {}
    out = set()
    for p in paths:
        if p in overlays or outside_recorded_build(p, bins):
            continue
        want = content_overlays.get(p)
        if want is not None:
            f = ROOT/p
            try:
                got = hashlib.sha256(f.read_bytes()).hexdigest()
            except OSError:
                got = None
            if got == want:
                continue
        out.add(p)
    return out


def committed_changes(path, pinned):
    """Returns the committed paths under `path` whose content differs from the pinned object."""
    current = subprocess.check_output(['git','rev-parse','HEAD:'+path],cwd=ROOT,text=True).strip()
    if current == pinned:
        return []
    known = subprocess.run(['git','cat-file','-e',pinned],cwd=ROOT,capture_output=True).returncode == 0
    if not known:
        raise ValueError('pinned source tree mismatch: '+path)
    if subprocess.check_output(['git','cat-file','-t',pinned],cwd=ROOT,text=True).strip() != 'tree':
        return [path]
    diff = subprocess.check_output(['git','diff','--name-only',pinned,current],cwd=ROOT,text=True).splitlines()
    return [path+'/'+name for name in diff]


def check():
    from gen_spec_artifacts import check_release_fri, literal

    profile = json.loads((ROOT/'docs/spec/verifier-profile.json').read_text())
    artifacts = []

    def visit(value):
        if isinstance(value, dict):
            if {'path', 'bytes', 'sha256'} <= value.keys():
                data = (ROOT/value['path']).read_bytes()
                if len(data) != value['bytes'] or hashlib.sha256(data).hexdigest() != value['sha256']:
                    raise ValueError('artifact mismatch: '+value['path'])
                artifacts.append(value['path'])
            for child in value.values(): visit(child)
        elif isinstance(value, list):
            for child in value: visit(child)
    visit(profile)

    binary = profile['reference_binary']
    data = gzip.decompress((ROOT/binary['path']).read_bytes())
    if len(data) != binary['uncompressed_bytes'] or hashlib.sha256(data).hexdigest() != binary['uncompressed_sha256']:
        raise ValueError('decompressed reference binary mismatch')
    revision = profile['source_revision']
    overlays, content_overlays = overlay_index(profile['source_overlay'])
    bins = recorded_bins(profile)
    for path, tree in profile['source_tree_objects'].items():
        changed = committed_changes(path, tree)
        changed += subprocess.check_output(['git','diff','--name-only','HEAD','--',path],cwd=ROOT,text=True).splitlines()
        changed += subprocess.check_output(['git','ls-files','--others','--exclude-standard','--',path],cwd=ROOT,text=True).splitlines()
        if production_changes(changed, overlays, bins, content_overlays):
            raise ValueError('acceptance source differs from the pinned tree: '+path)
    release = profile['release']
    metadata = json.loads((ROOT/'docs/spec/verifier-profile/export-metadata.json').read_text())
    if (len(metadata) != 3 or metadata[0]['release_degree_bits'] != release['degree_bits']
            or metadata[0]['release_public_inputs'] != release['wrapper_public_inputs']
            or metadata[0]['d_release'] != release['d_release']
            or metadata[0]['outer_fri'] != profile['aggregate']['outer_fri']
            or {row['aggregate'] for row in metadata[1:]} != {'depth7', 'depth3'}
            or any(row['degree_bits'] != profile['aggregate']['degree_bits']
                   or row['public_inputs'] != profile['aggregate']['public_inputs']
                   for row in metadata[1:])):
        raise ValueError('exported circuit metadata differs from the designated profile')
    pins = (ROOT/'prover/fold/specie-fold/src/network_pins.rs').read_text()
    bindings = {}
    for name, identifier in [('TESTNET','2'), ('REGTEST','3')]:
        pin = re.search(r'pub const '+name+r'_GENESIS_ID_HEX: &str = "([0-9a-f]{64})";', pins)
        if pin is None: raise ValueError('missing source genesis binding: '+name)
        bindings[identifier] = pin[1]
    if '(Network::Mainnet, None)' not in pins or bindings != profile['aggregate']['baked_genesis_network_bindings']:
        raise ValueError('profile network bindings differ from the current aggregate circuit')
    vectors = json.loads((ROOT/'node/test/fixtures/release_accept.json').read_text())
    check_release_fri(vectors)
    config = 'prover/fold/specie-fold/src/config.rs'
    expected_runtime = {
        'inner_fri': {key: literal(config, name) for key, name in
                      [('log_blowup', 'PROD_LOG_BLOWUP'), ('num_queries', 'PROD_NUM_QUERIES'),
                       ('proof_of_work_bits', 'PROD_POW_BITS')]},
        'extension_degree': literal(config, 'D'),
        'inner_extension_degree': literal(config, 'D_INNER'),
        'hash_output_elements': literal(config, 'NHO'),
    }
    if any(profile['runtime'].get(key) != value for key, value in expected_runtime.items()):
        raise ValueError('profile runtime differs from the production source constants')
    # The wrapped proof has one hash output (NHO limbs) more than the burn AIR statement, because the
    # wrap appends the preprocessed commitment after the statement's inputs.
    preproc_limbs = literal(config, 'NHO')
    if (release['d_release'] != vectors['d_release']
            or release['wrapper_public_inputs']
               != release['statement_public_inputs'] + preproc_limbs):
        raise ValueError(
            'release commitment or public-input layout mismatch: wrapper '
            f"{release['wrapper_public_inputs']} != statement "
            f"{release['statement_public_inputs']} + NHO {preproc_limbs}")
    report = json.loads((ROOT/'docs/spec/verifier-profile/acceptance.json').read_text())
    cases = report['cases']
    expected_cases = []
    for network, path in [('depth7','conformance/mainnet/aggregate_kats/vectors.json'),
                          ('depth3','conformance/regtest/aggregate_kats/vectors.json')]:
        data = json.loads((ROOT/path).read_text())
        expected_cases.extend((network+'/'+v['name'], v['rc']) for v in data['cases'])
        expected_cases.append((network+'/live_genesis', data['live_rc_valid']))
    expected_cases.extend(('release/'+v['name'], v['expected_code']) for v in vectors['vectors'])
    if (report['library_sha256'] != binary['uncompressed_sha256'] or not report['passed']
            or report['production_fri_mode'] != 0
            or [(v['case'], v['expected']) for v in cases] != expected_cases
            or any(v['actual'] != v['expected'] for v in cases)):
        raise ValueError('acceptance evidence does not match the designated binary or cases')
    record = json.loads((ROOT/'docs/spec/verifier-profile/validation-record.json').read_text())
    archive = (ROOT/'docs/spec/verifier-profile/validation-logs.zip').read_bytes()
    if (record['source_revision'] != revision or not record['build']['passed']
            or record['export_version'] != json.loads((ROOT/'conformance/VERSION').read_text())['export_version']
            or record['reference_verifier_cases'] != {'report':'acceptance.json','passed':len(cases),'failed':0}
            or record['common_data']['sha256'] != release['common_data']['sha256']
            or record['log_archive_sha256'] != hashlib.sha256(archive).hexdigest()):
        raise ValueError('validation record differs from the source, artifacts or acceptance report')
    print(f'Verifier profile: {len(artifacts)} artifact records match; {len(cases)} recorded acceptance cases pass')


if __name__ == '__main__':
    try:
        check()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        raise SystemExit('Verifier profile mismatch: '+str(exc))
