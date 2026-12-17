#!/usr/bin/env python3
"""Replay committed acceptance vectors through the designated Linux C ABI.

Loads the reference verifier shared library with ctypes, runs the aggregate and batch-release
vectors in production FRI mode, and writes a report of expected versus actual return codes.

Options:
  --library PATH   shared library to load (required)
  --report PATH    where to write the acceptance report (required)
"""
import argparse
import ctypes as ct
import hashlib
import json
import struct
from pathlib import Path

from gen_spec_artifacts import check_release_fri

ROOT = Path(__file__).resolve().parents[3]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    vectors = json.loads((ROOT / 'node/test/fixtures/release_accept.json').read_text())
    check_release_fri(vectors)
    lib = ct.CDLL(str(args.library.resolve()))
    ptr, size, u64 = ct.POINTER(ct.c_ubyte), ct.c_size_t, ct.c_uint64
    lib.specie_fold_set_fri_mode.argtypes = [ct.c_uint32]
    lib.specie_fold_set_fri_mode.restype = None
    lib.specie_fold_active_fri_mode.restype = ct.c_uint32
    lib.specie_fold_set_fri_mode(0)
    assert lib.specie_fold_active_fri_mode() == 0
    agg = lib.specie_verify_aggregate
    agg.argtypes = [ptr, size, ptr, u64, ptr, ptr, ptr, ptr, size]
    agg.restype = ct.c_int32
    release = lib.specie_accept_batch_release_stateless
    release.argtypes = [ct.c_uint32, u64, ptr, size, ptr, size, ptr, size, ptr, ptr, ptr, ptr]
    release.restype = ct.c_int32
    rows = []
    constants = json.loads((ROOT / 'conformance/consensus_constants.json').read_text())
    state_offset = constants['header_offsets']['state_root']
    headers = json.loads((ROOT / 'conformance/header_kats.json').read_text())
    genesis = next(v for v in headers['vectors'] if v['name'] == 'genesis')
    live_root = bytes.fromhex(genesis['header_hex'])[state_offset:state_offset+48]

    def buf(value, length=None):
        if isinstance(value, str):
            value = bytes.fromhex(value)
        if length is not None:
            assert len(value) == length
        return (ct.c_ubyte * len(value)).from_buffer_copy(value)

    def record(name, actual, expected):
        rows.append({'case': name, 'actual': actual, 'expected': expected})
        print(f'{name}: {actual} (expected {expected})', flush=True)

    for network, rel in [('depth7', 'conformance/mainnet/aggregate_kats'), ('depth3', 'conformance/regtest/aggregate_kats')]:
        base = ROOT / rel
        data = json.loads((base / 'vectors.json').read_text())
        for case in data['cases']:
            vk = bytearray((base / 'vk.bin').read_bytes())
            proof = bytearray((base / 'aggregate.bin').read_bytes())
            header = bytearray.fromhex(data['header_hex'])
            height = data['height']
            name = case['name']
            if name == 'flipped_agg_byte': proof[data['flip_offset']] ^= 1
            elif name == 'wrong_stateroot': header[state_offset] ^= 1
            elif name == 'wrong_height': height += 1
            elif name == 'truncated_vk': vk = vk[:len(vk)//2]
            elif name == 'bad_magic': proof[0] ^= 1
            elif name == 'padded_agg': proof.append(0)
            elif name == 'non_canonical_agg_field':
                limb = struct.unpack_from('<I', proof, 5)[0]
                assert limb < 0x7F000001
                struct.pack_into('<I', proof, 5, limb + 0x7F000001)
            elif name != 'valid': raise ValueError(f'unhandled case: {name}')
            rc = agg(buf(vk), len(vk), buf(header, 292), height, buf(data['cum_work_be_hex'], 32),
                     buf(data['genesis_root_hex'], 48), buf(data['genesis_id_hex'], 32), buf(proof), len(proof))
            record(f'{network}/{name}', rc, case['rc'])
        vk = (base / 'vk.bin').read_bytes()
        proof = (base / 'live_aggregate.bin').read_bytes()
        rc = agg(buf(vk), len(vk), buf(data['live_header_hex'], 292), data['live_height'],
                 buf(data['live_cum_work_be_hex'], 32), buf(live_root, 48),
                 buf(data['live_genesis_id_hex'], 32), buf(proof), len(proof))
        record(f'{network}/live_genesis', rc, data['live_rc_valid'])

    for case in vectors['vectors']:
        rels = bytes.fromhex(case['releases_bytes'])
        proof, vk = bytes.fromhex(case['proof_bytes']), bytes.fromhex(case['vk_bytes'])
        rc = release(3, case['height'], buf(rels), len(rels),
                     buf(proof), len(proof), buf(vk), len(vk), buf(case['param_words'], 240),
                     buf(case['reg_vk_commit'], 48), buf(case['reg_burn_contract'], 48), buf(case['reg_anchor'], 48))
        record('release/'+case['name'], rc, case['expected_code'])
    assert lib.specie_fold_active_fri_mode() == 0
    passed = all(row['actual'] == row['expected'] for row in rows)
    report = {'scope': 'committed aggregate and release C-ABI acceptance vectors; not full protocol conformance',
              'library_sha256': hashlib.sha256(args.library.read_bytes()).hexdigest(),
              'production_fri_mode': 0, 'passed': passed, 'cases': rows}
    args.report.write_text(json.dumps(report, indent=2)+'\n')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
