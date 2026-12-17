#!/usr/bin/env python3
"""Refresh the published verifier snapshot from an export run.

Usage: refresh_verifier_profile.py EXPORT_DIR [--date YYYY-MM-DD]

EXPORT_DIR holds what ci/circuit.sh's snapshot step (or a manual export, see
docs/spec/verifier-profile/README.md) produced:
  release-common.bin            written by export_verifier_profile
  export-metadata.stdout.json   its standard output
  libspecie_fold.so             the reference library, uncompressed
  acceptance.json               check_verifier_binary.py --report output
  acceptance.log                check_verifier_binary.py standard output
  compiler.txt, env.txt         rustc -vV and the build environment

Rewrites the files under docs/spec/verifier-profile/, verifier-profile.json, the validation
record, spec-artifacts.json, profile-consts.tex and the bundle digest printed in the
specification. A file whose content is unchanged keeps its bytes, so a rerun on the same
export changes nothing. Then runs check_release_profile.py and gen_spec_artifacts.py.
Run it after the circuit source and the rebaked conformance files are in the working tree;
the pinned source trees are read from the working tree.
"""
import argparse
import datetime
import gzip
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SNAP = ROOT / 'docs/spec/verifier-profile'
PROFILE = ROOT / 'docs/spec/verifier-profile.json'
RECORD = SNAP / 'validation-record.json'
SPEC = ROOT / 'docs/spec/specie-data-structures-spec.tex'
LOG_MEMBERS = ['acceptance.json', 'acceptance.log', 'compiler.txt', 'env.txt', 'export-metadata.stdout.json']


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj):
    return json.dumps(obj, indent=2) + '\n'


def write_if_changed(path, data):
    """Write bytes only when they differ; return whether the file changed."""
    if path.exists() and path.read_bytes() == data:
        return False
    path.write_bytes(data)
    return True


def tree_id(path):
    """Git object ID of a path as it stands in the working tree (ignored files excluded)."""
    if (ROOT / path).is_file():
        return subprocess.check_output(['git', 'hash-object', '--', path], cwd=ROOT, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=os.path.join(tmp, 'index'))
        subprocess.check_call(['git', 'read-tree', 'HEAD'], cwd=ROOT, env=env)
        subprocess.check_call(['git', 'add', '-A', '--', path], cwd=ROOT, env=env)
        return subprocess.check_output(['git', 'write-tree', '--prefix=' + path.rstrip('/') + '/'],
                                       cwd=ROOT, env=env, text=True).strip()


def parse_metadata(stdout):
    """The release line, then the depth7 and depth3 aggregate lines, first occurrence of each."""
    release, aggregates = None, {}
    for line in stdout.splitlines():
        line = line.strip()
        if not line.startswith('{'):
            continue
        row = json.loads(line)
        if 'release_degree_bits' in row and release is None:
            release = row
        elif row.get('aggregate') in ('depth7', 'depth3'):
            aggregates.setdefault(row['aggregate'], row)
    if release is None or set(aggregates) != {'depth7', 'depth3'}:
        raise ValueError('export-metadata.stdout.json lacks the release or an aggregate line')
    return [release, aggregates['depth7'], aggregates['depth3']]


def refresh_records(node):
    """Recompute bytes and sha256 of every {path, bytes, sha256} record in the profile."""
    if isinstance(node, dict):
        if {'path', 'bytes', 'sha256'} <= node.keys() and (ROOT / node['path']).is_file():
            data = (ROOT / node['path']).read_bytes()
            node['bytes'], node['sha256'] = len(data), sha256(data)
        for child in node.values():
            refresh_records(child)
    elif isinstance(node, list):
        for child in node:
            refresh_records(child)


def log_archive(export):
    """Deterministic zip of the export logs: fixed order, fixed timestamps, deflate."""
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w') as z:
        for name in LOG_MEMBERS:
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, (export / name).read_bytes())
    return buf.getvalue()


def archive_matches(path, export):
    """True if the existing archive already holds exactly these log members."""
    if not path.exists():
        return False
    with zipfile.ZipFile(path) as z:
        if z.namelist() != LOG_MEMBERS:
            return False
        return all(z.read(n) == (export / n).read_bytes() for n in LOG_MEMBERS)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('export_dir')
    parser.add_argument('--date', default=datetime.date.today().isoformat())
    args = parser.parse_args()
    export = Path(args.export_dir).resolve()
    for name in ['release-common.bin', 'libspecie_fold.so'] + LOG_MEMBERS:
        if not (export / name).is_file():
            raise SystemExit('missing export file: ' + str(export / name))

    changed = []
    library = (export / 'libspecie_fold.so').read_bytes()
    report = json.loads((export / 'acceptance.json').read_text())
    if report.get('library_sha256') != sha256(library) or not report.get('passed'):
        raise SystemExit('acceptance.json does not report a passing run of this libspecie_fold.so')
    # The published library must be built from the recorded directories (/build, /cargo):
    # a home or temp path means a non-reproducible build and leaks the builder's layout.
    leaked = sorted({m.decode() for m in re.findall(rb'/(?:root|home|Users|tmp)/[\x21-\x7e]{0,40}', library)})
    if leaked:
        raise SystemExit('libspecie_fold.so embeds build paths outside /build and /cargo; rebuild '
                         'per docs/spec/verifier-profile/README.md. First: ' + ', '.join(leaked[:3]))

    # Snapshot files.
    if write_if_changed(SNAP / 'release-common.bin', (export / 'release-common.bin').read_bytes()):
        changed.append('release-common.bin')
    metadata = parse_metadata((export / 'export-metadata.stdout.json').read_text())
    if write_if_changed(SNAP / 'export-metadata.json', dump(metadata).encode()):
        changed.append('export-metadata.json')
    gz_path = SNAP / 'reference-verifier-linux-x86_64.so.gz'
    if not gz_path.exists() or gzip.decompress(gz_path.read_bytes()) != library:
        gz_path.write_bytes(gzip.compress(library, compresslevel=9, mtime=0))
        changed.append(gz_path.name)
    if write_if_changed(SNAP / 'acceptance.json', (export / 'acceptance.json').read_bytes()):
        changed.append('acceptance.json')
    logs_path = SNAP / 'validation-logs.zip'
    if not archive_matches(logs_path, export):
        logs_path.write_bytes(log_archive(export))
        changed.append(logs_path.name)

    # Profile.
    profile = json.loads(PROFILE.read_text())
    for path in profile['source_tree_objects']:
        profile['source_tree_objects'][path] = tree_id(path)
    fold_tree = profile['source_tree_objects']['prover/fold']
    profile['profile_id'] = re.sub(r'-[0-9a-f]{9}$', '-' + fold_tree[:9], profile['profile_id'])
    binary = profile['reference_binary']
    binary['uncompressed_bytes'], binary['uncompressed_sha256'] = len(library), sha256(library)
    release_meta, agg7, agg3 = metadata
    release = profile['release']
    release['degree_bits'] = release_meta['release_degree_bits']
    release['wrapper_public_inputs'] = release_meta['release_public_inputs']
    release['d_release'] = release_meta['d_release']
    profile['aggregate']['outer_fri'] = release_meta['outer_fri']
    if (agg7['degree_bits'], agg7['public_inputs']) != (agg3['degree_bits'], agg3['public_inputs']):
        raise SystemExit('the depth7 and depth3 aggregate keys differ in shape; the profile records one shape')
    profile['aggregate']['degree_bits'] = agg7['degree_bits']
    profile['aggregate']['public_inputs'] = agg7['public_inputs']
    refresh_records(profile)
    if write_if_changed(PROFILE, dump(profile).encode()):
        changed.append('verifier-profile.json')

    # Validation record.
    record = json.loads(RECORD.read_text())
    before = dump(record)
    record['export_version'] = json.loads((ROOT / 'conformance/VERSION').read_text())['export_version']
    record['reference_verifier_cases'] = {'report': 'acceptance.json', 'passed': len(report['cases']), 'failed': 0}
    record['common_data']['sha256'] = release['common_data']['sha256']
    record['log_archive_sha256'] = sha256(logs_path.read_bytes())
    record['prover_pin']['prover_source_tree'] = profile['source_tree_objects']['prover/validity']
    keys = {k['ring_depth']: k['sha256'] for k in profile['aggregate']['keys']}
    record['deployment']['note'] = re.sub(
        r'Fold keys mainnet [0-9a-f]{8}\.\.\., regtest [0-9a-f]{8}\.\.\.; release common data [0-9a-f]{8}\.\.\.',
        'Fold keys mainnet %s..., regtest %s...; release common data %s...'
        % (keys[7][:8], keys[3][:8], release['common_data']['sha256'][:8]),
        record['deployment']['note'])
    if dump(record) != before:
        record['date'] = args.date
        RECORD.write_text(dump(record))
        changed.append('validation-record.json')
        # The record is itself a profile artifact; re-hash it.
        refresh_records(profile)
        write_if_changed(PROFILE, dump(profile).encode())

    # Spec bundle and its printed digest.
    subprocess.check_call([sys.executable, 'docs/spec/tools/gen_spec_artifacts.py', '--write'], cwd=ROOT)
    digest = sha256((ROOT / 'docs/spec/spec-artifacts.json').read_bytes())
    spec = SPEC.read_text()
    old = re.search(r'^% SPEC_ARTIFACT_BUNDLE_SHA256: ([0-9a-f]{64})$', spec, re.M)
    if old is None:
        raise SystemExit('specification has no SPEC_ARTIFACT_BUNDLE_SHA256 line')
    if old[1] != digest:
        SPEC.write_text(spec.replace(old[1], digest))
        changed.append('specie-data-structures-spec.tex (bundle digest)')

    print('refreshed: ' + (', '.join(changed) if changed else 'nothing; the snapshot already matches'))
    subprocess.check_call([sys.executable, 'docs/spec/tools/check_release_profile.py'], cwd=ROOT)
    subprocess.check_call([sys.executable, 'docs/spec/tools/gen_spec_artifacts.py'], cwd=ROOT)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        raise SystemExit('refresh_verifier_profile: ' + str(exc))
