#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: regtest mining performs real Blake3 proof of work.

Every network, regtest included, grinds a nonce at mint and verifies it at block connect. The
test mines blocks and checks that each header carries a non-null hashpow equal to the block id,
that the blocks connected with PoW verification on, and that the reported difficulty is a real
non-zero target. The block id is recomputed from the raw header through the node's own PoW
library, checked against the nBits target, and every smaller nonce is checked to miss the target,
so the miner stopped at the first solution. The easy regtest target keeps the grind to a few nonces.
"""
import os
import struct
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.pow import OFF_BITS, OFF_NONCE, pow_hash, _target_from_nbits
from test_framework.util import CANONICAL_OWNER, assert_equal

ZERO32 = "0" * 64
NBLOCKS = 8


class RealPowMiningTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        node.generatetoowner(CANONICAL_OWNER, NBLOCKS)
        assert_equal(node.getblockcount(), NBLOCKS)

        nonces = []
        for h in range(1, NBLOCKS + 1):
            bh = node.getblockhash(h)
            hdr = node.getblockheader(bh)
            assert hdr["hashpow"] != ZERO32, f"block {h} carries a real Blake3 PoW"
            assert_equal(hdr["hash"], hdr["hashpow"])

            raw = bytearray.fromhex(node.getblockheader(bh, False))
            assert_equal(len(raw), 292)
            nbits = struct.unpack_from("<I", raw, OFF_BITS)[0]
            assert_equal(f"{nbits:08x}", hdr["bits"])
            target = _target_from_nbits(nbits)
            nonce = struct.unpack_from("<I", raw, OFF_NONCE)[0]
            assert_equal(nonce, hdr["nonce"])
            pid = pow_hash(bytes(raw))
            assert_equal(pid[::-1].hex(), bh)
            assert int.from_bytes(pid, "little") <= target, f"block {h} id does not meet its nBits target"
            # The miner grinds from nonce 0 and stops at the first nonce that meets the target.
            for n in range(nonce):
                struct.pack_into("<I", raw, OFF_NONCE, n)
                assert int.from_bytes(pow_hash(bytes(raw)), "little") > target, \
                    f"block {h}: nonce {n} already met the target, so the miner did not grind to the first solution"
            nonces.append(nonce)
        assert max(nonces) > 0, f"every block was accepted at nonce 0, so no grinding was observed: {nonces}"

        info = node.getmininginfo()
        assert float(info["difficulty"]) > 0.0, "difficulty is a real (non-zero) target"

        print("feature_realpow_mining OK: regtest grinds + verifies real Blake3 (hashpow set = block id, blocks connected)")


if __name__ == "__main__":
    RealPowMiningTest().main()
