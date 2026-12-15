#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Manual load test: blasts a multi-node regtest mesh with real signed transactions.
It checks the whole transaction path under load: mempool acceptance, relay to every node's
mempool, block inclusion, convergence on one tip, and retirement of the spent coins.
Each coin has a distinct one-time owner key, so every spend is signed exactly once.
Not part of the gate glob (name starts with tool_); run it by hand:
  python3 node/test/functional/tool_tx_blast.py
Env: SPECIE_BLAST_TXS, SPECIE_BLAST_NODES, SPECIE_BLAST_BATCH, SPECIE_BLAST_PROVE (0 = relay only;
1 = node0 produces aggregate proofs and the others validate them). Skips without the signer library.
"""
import os
import struct
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

os.environ.setdefault("SPECIE_PROVERD", os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "..", "fold", "target", "release", "specie-proverd")))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import COINBASE_MATURITY, rpc_port, p2p_port

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin
    _HAVE_SIGNER = True
except Exception as e:
    _HAVE_SIGNER = False
    _SIGNER_ERR = e

TXS = int(os.environ.get("SPECIE_BLAST_TXS", "300"))
NNODES = int(os.environ.get("SPECIE_BLAST_NODES", "3"))
BATCH = int(os.environ.get("SPECIE_BLAST_BATCH", "40"))
PROVE = os.environ.get("SPECIE_BLAST_PROVE", "0") == "1"
MATURITY = COINBASE_MATURITY
AGG_LAG = 6
FEE = 10_000_000


def salt(n):
    b = bytearray(48)
    struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF)
    return bytes(b)


def seed_for(n):
    b = bytearray(48)
    struct.pack_into("<Q", b, 0, 0xA5A5_0000_0000_0000 | (n & 0xFFFFFFFF))
    struct.pack_into("<Q", b, 8, n & 0xFFFFFFFFFFFFFFFF)
    return bytes(b)


def mining_owner(n):
    b = bytearray(48)
    struct.pack_into("<I", b, 0, (0x40000000 | (n & 0x3fffffff)))
    return bytes(b).hex()


def sink_owner(n):
    b = bytearray(48)
    struct.pack_into("<I", b, 8, (n & 0xffffffff))
    struct.pack_into("<I", b, 12, 0x0badf00d & 0x7fffffff)
    return bytes(b)


class TxBlast(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = NNODES

    def setup_nodes(self):
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            n = TestNode(i, dd, rpc_port(i), p2p_port(i))
            if PROVE and i == 0:
                n.start(["-aggproof=1", "-prove", "-provefri=1"], rpc_timeout=600)
                from test_framework.util import get_auth_cookie
                from test_framework.authproxy import AuthServiceProxy
                user, pw = get_auth_cookie(n.datadir, n.chain)
                n._rpc = AuthServiceProxy(f"http://{user}:{pw}@127.0.0.1:{n.rpcport}/", timeout=300)
            elif PROVE:
                n.start(["-aggproof=1"])
            else:
                n.start(None)
            self.nodes.append(n)

    def mesh(self):
        for i in range(1, self.num_nodes):
            self.connect_nodes(i, i - 1)
        from test_framework.util import wait_until
        wait_until(lambda: all(n.getconnectioncount() >= 1 for n in self.nodes), timeout=30)

    def sync_mempools(self, want_txids, timeout=120):
        want = set(want_txids)
        t0 = time.time()
        while True:
            have = [set(n.getrawmempool()) for n in self.nodes]
            missing = [len(want - h) for h in have]
            if all(m == 0 for m in missing):
                return
            if time.time() - t0 > timeout:
                raise AssertionError(f"sync_mempools timeout: per-node missing={missing} (of {len(want)})")
            time.sleep(0.5)

    def wait_agg(self, node, height, timeout=600):
        anc = node.getblockhash(height)
        t0 = time.time()
        while not node.getaggregate(anc)["stored"]:
            if time.time() - t0 > timeout:
                raise AssertionError(f"producer did not store agg({height}) in {timeout}s")
            time.sleep(2)

    def run_test(self):
        if not _HAVE_SIGNER:
            print(f"tool_tx_blast SKIP: WOTS+ signer dylib not available ({_SIGNER_ERR})")
            return
        self.mesh()
        n0 = self.nodes[0]
        need = TXS if not PROVE else min(TXS, 40)
        print(f"=== tx-blast: {self.num_nodes} regtest nodes, mode={'PROVE (aggproof over real txs)' if PROVE else 'throughput+relay'}, "
              f"target {need} txs, ONE-TIME keys (distinct owner per coin) ===")

        signers = [wots.Signer(seed_for(i)) for i in range(need)]
        print(f"  mining {need} coinbases (distinct owners) + {MATURITY} maturity blocks ...")
        for i in range(need):
            n0.generatetoowner(signers[i].owner.hex(), 1)
        n0.generatetoowner(mining_owner(8000), MATURITY)
        self.sync_blocks(timeout=120)
        coins = [MiniWallet(signers[h - 1]).coinbase_from_block(n0, h) for h in range(1, need + 1)]
        print(f"  pool ready: {len(coins)} spendable coins (unique owners); tip height={n0.getblockcount()} (synced on all nodes)")

        if PROVE:
            return self._run_prove(signers, coins)
        return self._run_throughput(signers, coins)

    def _run_throughput(self, signers, coins):
        print(f"  pre-signing {len(coins)} txs (WOTS+ is the bottleneck) ...")
        ts0 = time.time()
        built = []
        for i, c in enumerate(coins):
            out = Coin(c.amount - FEE, sink_owner(i), salt(i))
            tx_hex, tid = MiniWallet(signers[i]).build_spend([c], [out])
            built.append((tx_hex, tid.hex()))
        print(f"  signed {len(built)} txs in {time.time()-ts0:.1f}s")

        print(f"  BLASTING {len(built)} txs round-robin across {self.num_nodes} nodes ...")
        txids = []
        t0 = time.time()
        for i, (tx_hex, tid) in enumerate(built):
            self.nodes[i % self.num_nodes].sendrawtransaction(tx_hex, 0)
            txids.append(tid)
        dt = time.time() - t0
        print(f"  submitted {len(txids)} txs in {dt:.2f}s ({len(txids)/dt:.0f} tx/s accept) — confirming relay to ALL mempools")

        self.sync_mempools(txids, timeout=180)
        depths = [n.getmempoolinfo()["size"] for n in self.nodes]
        print(f"  ✓ all {len(txids)} txs present in EVERY mempool (per-node sizes {depths})")

        print(f"  mining the mempool into blocks (batch {BATCH}/block) ...")
        remaining = list(txids)
        blkn = 0
        while remaining:
            batch = remaining[:BATCH]
            remaining = remaining[BATCH:]
            self.nodes[0].generateblock(mining_owner(1000 + blkn), batch)
            blkn += 1
            self.sync_blocks(timeout=120)
        print(f"  ✓ mined all txs into {blkn} blocks; tip height={self.nodes[0].getblockcount()}")

        for i, n in enumerate(self.nodes):
            assert n.getmempoolinfo()["size"] == 0, f"node{i} mempool not drained"
        tips = {n.getbestblockhash() for n in self.nodes}
        assert len(tips) == 1, f"nodes diverged: {tips}"
        dead = sum(1 for c in coins if self.nodes[0].getcoin(c.commitment().hex())["live"] is False)
        assert dead == len(coins), f"only {dead}/{len(coins)} spent coins are dead in R"
        print(f"  ✓ mempools empty, all {self.num_nodes} nodes on ONE tip {list(tips)[0][:16]}, "
              f"all {len(coins)} spent coins retired from the live set")
        print(f"\nOK tx-blast (throughput+relay): {len(txids)} real WOTS-signed txs accepted, relayed to every "
              f"node, mined into {blkn} blocks, {self.num_nodes} nodes converged.")

    def _run_prove(self, signers, coins):
        n0 = self.nodes[0]
        print(f"  PROVE tier: blasting {len(coins)} txs, then mining tx-bearing blocks through the aggproof gate")
        txids = []
        for i, c in enumerate(coins):
            out = Coin(c.amount - FEE, sink_owner(i), salt(i))
            tx_hex, tid = MiniWallet(signers[i]).build_spend([c], [out])
            self.nodes[i % self.num_nodes].sendrawtransaction(tx_hex, 0)
            txids.append(tid.hex())
        self.sync_mempools(txids, timeout=180)
        print(f"  ✓ {len(txids)} txs relayed to every mempool; draining through the producer (wait_agg per gated block)")

        remaining = list(txids)
        blkn = 0
        tx_block_heights = []
        while remaining:
            h_next = n0.getblockcount() + 1
            need = h_next - AGG_LAG
            if need > 0:
                self.wait_agg(n0, need)
            batch = remaining[:min(BATCH, 8)]
            remaining = remaining[len(batch):]
            n0.generateblock(mining_owner(2000 + blkn), batch)
            tx_block_heights.append(n0.getblockcount())
            blkn += 1
            self.sync_blocks(timeout=180)
        print(f"  ✓ mined {len(txids)} txs into {blkn} tx-bearing blocks through the producer")

        while n0.getblockcount() < tx_block_heights[-1] + AGG_LAG:
            need = n0.getblockcount() + 1 - AGG_LAG
            if need > 0:
                self.wait_agg(n0, need)
            n0.generatetoowner(mining_owner(3000 + n0.getblockcount()), 1)
            self.sync_blocks(timeout=180)

        tb = tx_block_heights[len(tx_block_heights) // 2]
        bh = n0.getblockhash(tb)
        ntx = len(n0.getblock(bh, 1)["tx"]) if "tx" in n0.getblock(bh, 1) else n0.getblock(bh)["nTx"]
        self.wait_agg(n0, tb)
        holders = []
        for i, n in enumerate(self.nodes):
            st = n.getaggregate(bh)["stored"]
            holders.append(f"node{i}={'yes' if st else 'NO'}")
            assert st, f"node{i} missing the aggregate for tx-bearing block @{tb}"
        tips = {n.getbestblockhash() for n in self.nodes}
        assert len(tips) == 1, f"nodes diverged: {tips}"
        print(f"  ✓ tx-bearing block @{tb} ({ntx} coinbase+txs): aggregate held by ALL nodes [{', '.join(holders)}]")
        print(f"\nOK tx-blast (aggproof over real txs): {len(txids)} txs mined into tx-bearing blocks; the "
              f"producer folded their aggregates (executionRoot over real spends) and {self.num_nodes-1} "
              f"validators crossed the ENFORCED gate on the relayed aggregate. One tip {list(tips)[0][:16]}.")


if __name__ == "__main__":
    TxBlast().main()
