#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the -servemembership follower and membership proofs end to end on a real node.
The test mines past AGG_LAG, checks the follower tracks tip - AGG_LAG, fetches a membership
proof for a real coinbase commitment and folds it in Python (as a light client would) to the
frontier root.
It then forces a deep reorg (invalidateblock plus a longer branch) and re-verifies, and restarts the
node to check the follower resumes at the same height and root and keeps advancing.
present=false is expected for coins above the frontier and for never-created commitments, because
this index-keyed tree cannot prove absence.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import COINBASE_MATURITY, CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal, rpc_port, p2p_port
from test_framework import wots

AGG_LAG = 6


def fold(leaf, index, siblings):
    """Folds a membership proof leaf-to-root as a light client would, index bits LSB first."""
    cur = leaf
    for l, s in enumerate(siblings):
        cur = wots.h2(s, cur) if (index >> l) & 1 else wots.h2(cur, s)
    return cur


def _root_matches(a_hex, b_hex):
    return a_hex == b_hex or a_hex == bytes.fromhex(b_hex)[::-1].hex()


class FrontierMembershipTest(SpecieTestFramework):
    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-servemembership"])
        self.nodes.append(node)

    def _coinbase_commitment(self, node, height):
        cb = node.getblock(node.getblockhash(height), 2)["coinbase"][0]
        return wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"]))

    def _check_frontier(self, node):
        info = node.getfrontierinfo()
        assert_equal(info["enabled"], True)
        assert_equal(info["healthy"], True)
        exp = max(0, node.getblockcount() - AGG_LAG)
        assert_equal(info["height"], exp)
        hdr = node.getblockheader(node.getblockhash(exp))
        assert _root_matches(info["root"], hdr["stateroot"]), (info["root"], hdr["stateroot"])
        return info

    def _prove_and_fold(self, node, height, frontier_root):
        c = self._coinbase_commitment(node, height)
        p = node.getmembershipproof(c.hex())
        assert_equal(p["present"], True)
        assert_equal(p["leaf"], c.hex())
        assert_equal(len(p["siblings"]), 30)
        sibs = [bytes.fromhex(s) for s in p["siblings"]]
        folded = fold(bytes.fromhex(p["leaf"]), p["index"], sibs)
        assert_equal(folded.hex(), frontier_root)
        return p

    def run_test(self):
        node = self.nodes[0]

        node.generatetoowner(CANONICAL_OWNER, 30)
        info = self._check_frontier(node)
        assert_equal(info["height"], 24)

        p = self._prove_and_fold(node, 2, info["root"])
        print(f"  [fold] coinbase@2 index={p['index']} folds to the frontier root — verified")

        c28 = self._coinbase_commitment(node, 28)
        assert_equal(node.getmembershipproof(c28.hex())["present"], False)

        fake = wots.commit(1, bytes(48), bytes(48))
        assert_equal(node.getmembershipproof(fake.hex())["present"], False)

        DEPTH = 6
        h = node.getblockcount()
        node.generatetoowner(CANONICAL_OWNER, DEPTH + 1)
        x_fork = node.getblockhash(h + 1)
        x_tip = node.getbestblockhash()
        self._check_frontier(node)

        node.invalidateblock(x_fork)
        assert_equal(node.getblockcount(), h)
        self._check_frontier(node)

        node.generatetoowner(CANONICAL_OWNER2, DEPTH)
        self._check_frontier(node)

        node.reconsiderblock(x_fork)
        assert_equal(node.getbestblockhash(), x_tip)
        info2 = self._check_frontier(node)
        assert_equal(info2["height"], h + 1)

        self._prove_and_fold(node, 2, info2["root"])
        print("  [reorg] follower reconciled across disconnect + reconnect; common coinbase re-folds")

        # The follower's coin state is durable but its height must be restored too; a restart that
        # resets the height to 0 would stall the follower and make it deny every coin exists.
        node.restart(["-servemembership"])
        info3 = self._check_frontier(node)
        assert_equal(info3["healthy"], True)
        assert_equal(info3["height"], info2["height"])
        assert_equal(info3["root"], info2["root"])
        self._prove_and_fold(node, 2, info3["root"])
        print(f"  [restart] follower resumed at height {info3['height']} and still serves proofs")

        node.generatetoowner(CANONICAL_OWNER, DEPTH)
        info4 = self._check_frontier(node)
        assert_equal(info4["healthy"], True)
        assert info4["height"] > info3["height"], "follower must keep advancing after a restart"
        self._prove_and_fold(node, 2, info4["root"])
        print(f"  [restart] and advanced to {info4['height']} — restore is not a one-shot")

        print("feature_frontier_membership OK: follower tracks tip - AGG_LAG, proofs fold to the frontier "
              "root, it reconciles across a deep reorg, and it survives a restart")


if __name__ == "__main__":
    FrontierMembershipTest().main()
