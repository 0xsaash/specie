#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a checkpointed -prove/-provemock node resumes cleanly across a restart.

The node mines past AGG_LAG so the producer folds and writes a non-zero restart pointer. The
producer environment must be built after chainstate startup, because it validates that pointer
against the confirmed chain. The test restarts the node and asserts it comes back up, resumes
coverage from the pointer instead of re-folding from scratch (folds_this_session counts exactly
the heights above the pointer read before the restart), and keeps mining through the enforced
aggregate-proof gate.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, rpc_port, p2p_port, wait_until

AGG_LAG = 6
PROVE_ARGS = ["-aggproof=1", "-provemock=1"]


def read_pointer(path):
    """Return (height, block hash) from the producer restart pointer: u64 LE height, 32-byte hash."""
    with open(path, "rb") as f:
        raw = f.read()
    return int.from_bytes(raw[:8], "little"), raw[8:40][::-1].hex()


class ProveRestartTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start(PROVE_ARGS)
        self.nodes.append(node)

    def run_test(self):
        n0 = self.nodes[0]

        target = AGG_LAG + 5
        n0.generatetoowner(CANONICAL_OWNER, target)
        assert_equal(n0.getblockcount(), target)
        pointer = os.path.join(n0.datadir, "regtest", "producerstate", "pointer")
        assert os.path.exists(pointer), \
            "producer never checkpointed a restart pointer — the crash precondition is not set up"
        print(f"  [setup] mined to height {target}; producer restart pointer present")

        RESTART_CYCLES = 3
        for cycle in range(1, RESTART_CYCLES + 1):
            ptr_hashes = {h: n0.getblockhash(h) for h in range(target + 1)}
            n0.stop()
            ptr_height, ptr_hash = read_pointer(pointer)
            assert AGG_LAG <= ptr_height <= target, ptr_height
            assert_equal(ptr_hash, ptr_hashes[ptr_height])
            n0.start(PROVE_ARGS)
            assert_equal(n0.getblockcount(), target)
            ap = n0.getaggproofinfo()
            assert_equal(ap["halted"], False)
            assert_equal(ap["proving"], True)
            assert ap["coverage_height"] >= target - AGG_LAG, ap
            # Coverage is published before the fold counters, so wait for both.
            wait_until(lambda: (lambda ap: ap["coverage_height"] == target
                                and ap["folds_this_session"] == target - ptr_height)(n0.getaggproofinfo()),
                       timeout=60, check_interval=0.2)
            ap = n0.getaggproofinfo()
            assert_equal(ap["coverage_height"], target)
            # Only the heights above the restart pointer are folded again, and the producer
            # keeps the pointer it resumed from, advanced to the tip.
            assert_equal(ap["folds_this_session"], target - ptr_height)
            assert_equal(read_pointer(pointer), (target, n0.getblockhash(target)))
            print(f"  [restart {cycle}/{RESTART_CYCLES}] resumed at height {target}, "
                  f"coverage={ap['coverage_height']}, proving={ap['proving']}, halted=False — no crash")

        n0.generatetoowner(CANONICAL_OWNER, 1)
        assert_equal(n0.getblockcount(), target + 1)
        print(f"  [mine] mined block {target + 1} after the last restart — producer bootstrapped, no deadlock")

        print("prove_restart OK: a checkpointed -prove node survives repeated restarts and resumes coverage "
              "from its restart pointer each time")

if __name__ == "__main__":
    ProveRestartTest().main()
