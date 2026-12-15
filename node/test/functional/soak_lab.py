#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Experimental overnight randomized regtest soak (not part of CI).

Grows a large chain on two nodes while mixing tx kinds (random v1 spends, bridge register and lock,
txs originated on node1 and relayed), full and empty blocks, heavier-replacement reorgs and
Bitcoin-anchoring floor advances. Every round it checks: both nodes converge to one tip, height
never regresses, neither node halts, and the finality floor is monotonic and not above the tip.
A breach prints seed, round and journal and stops. All random choices come from one seeded PRNG, so
--seed S replays the op sequence (block hashes differ). Usage:
  python3 soak_lab.py [--seconds N] [--seed S] [--record]    (default ~8h, random seed printed)
"""
import os
import sys
import time
import random

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import COINBASE_MATURITY, rpc_port, p2p_port
from test_framework import wots, btc_anchor, bridge_tx
from test_framework.miniwallet import MiniWallet, Coin
from test_framework.messages import hash256

SEED_WALLET = bytes([0xA1 + i for i in range(48)])
FLOOR = 21000


def _arg(flag, default=None, cast=str):
    """Return the value following flag on the command line, cast, or default."""
    if flag in sys.argv:
        i = sys.argv.index(flag)
        if i + 1 < len(sys.argv):
            return cast(sys.argv[i + 1])
    return default


class Soak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.seconds = int(_arg("--seconds", 8 * 3600, int))
        self.soak_seed = int(_arg("--seed", random.randrange(1 << 31), int))
        self.record = "--record" in sys.argv

    def setup_nodes(self):
        self._checkpoint = btc_anchor.checkpoint_header()
        self._anchor_args = btc_anchor.anchor_args(self._checkpoint)
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start(self._anchor_args)
            self.nodes.append(node)

    def rsalt(self):
        return self.rng.randbytes(2) + bytes(46)

    def refill(self):
        tip = self.n0.getblockcount()
        while self.next_recover + COINBASE_MATURITY <= tip:
            h = self.next_recover
            try:
                c = self.w.coinbase_from_block(self.n0, h)
                if c.amount > FLOOR + 2_000_000:
                    self.coins.append(c)
            except Exception:
                pass
            self.next_recover += 1

    def coin(self):
        self.refill()
        return self.coins.pop() if self.coins else None

    def mine_block(self):
        for _ in range(2):
            try:
                self.n0.generateblock(self.oh); return True
            except Exception:
                time.sleep(0.2)
        try:
            self.n0.generatetoowner(self.oh, 1)
        except Exception:
            pass
        self.stats["mint_fail"] += 1
        return False

    def send_v1(self):
        c = self.coin()
        if not c:
            return
        outs = []
        if self.rng.random() < 0.4:
            pay = self.rng.randint(FLOOR, min(c.amount // 2, 5_000_000))
            outs.append(Coin(pay, self.o, self.rsalt()))
        fee = self.rng.randint(2, 5000)
        outs.append(Coin(c.amount - sum(x.amount for x in outs) - fee, self.o, self.rsalt()))
        wire, _ = self.w.build_spend([c], outs)
        try:
            self.n0.sendrawtransaction(wire); self.stats["v1"] += 1
        except Exception:
            self.stats["v1_reject"] += 1

    def send_lock(self):
        if not self.chains:
            return
        c = self.coin()
        if not c:
            return
        cid = self.rng.choice(self.chains[:4])
        a_lock = self.rng.randint(FLOOR, min(c.amount // 2, 1_000_000))
        wire, _ = bridge_tx.build_lock(self.signer, c, cid, a_lock, self.rsalt(), self.rsalt(),
                                       self.o, self.rsalt(), mint_selector=self.rng.randint(1, 1000))
        try:
            if self.n0.testmempoolaccept([wire], 0)[0]["allowed"]:
                self.n0.sendrawtransaction(wire, 0); self.stats["lock"] += 1
            else:
                self.stats["lock_reject"] += 1
        except Exception:
            self.stats["lock_reject"] += 1

    def send_register(self):
        c = self.coin()
        if not c:
            return
        tag = 1000 + self.stats["register"] + self.stats["register_reject"]
        wire, _, cid = bridge_tx.build_register(self.signer, c, tag, self.o, self.rsalt())
        try:
            if self.n0.testmempoolaccept([wire], 0)[0]["allowed"]:
                self.n0.sendrawtransaction(wire, 0); self.chains.append(cid); self.stats["register"] += 1
            else:
                self.stats["register_reject"] += 1
        except Exception:
            self.stats["register_reject"] += 1

    def inject_via_n1(self):
        c = self.coin()
        if not c:
            return
        wire, _ = self.w.build_spend([c], [Coin(c.amount - 1000, self.o, self.rsalt())])
        try:
            self.n1.sendrawtransaction(wire); self.stats["inject"] += 1
        except Exception:
            self.stats["v1_reject"] += 1

    def do_reorg(self):
        depth = self.rng.randint(1, 3)
        tip = self.n0.getblockcount()
        if tip <= depth + 12:
            return
        target = self.n0.getblockhash(tip - depth + 1)
        self.n0.setnetworkactive(False)
        try:
            self.n0.invalidateblock(target)
            self.n0.generatetoowner(self.oh, depth + 1)
            self.stats["reorg"] += 1
        except Exception:
            try:
                self.n0.reconsiderblock(target)
            except Exception:
                pass
            self.stats["reorg_abort"] += 1
        finally:
            self.n0.setnetworkactive(True)
            self.connect_nodes(0, 1)

    def do_anchor(self):
        tip = self.n0.getblockcount()
        H = self._floor + self.rng.randint(1, 5)
        if not (self._floor < H and H + 1 <= tip - 3):
            return
        root = bytes.fromhex(self.n0.getanchor(tip - H)["id"])
        tx = btc_anchor.anchor_tx(H, root)
        hdr = btc_anchor.grind_header(self._btc_prev, hash256(tx))
        self.n0.submitbtcheaders([hdr.hex()])
        self._btc_prev = btc_anchor.block_hash(hdr)
        for _ in range(2):
            bur = btc_anchor.grind_header(self._btc_prev, b"\x00" * 32)
            self.n0.submitbtcheaders([bur.hex()])
            self._btc_prev = btc_anchor.block_hash(bur)
        try:
            res = self.n0.submitanchor(hdr.hex(), tx.hex(), [], 0, 1)
            if res.get("advanced"):
                self._floor = res["finality_floor"]; self.stats["anchor"] += 1
        except Exception:
            pass

    def _inv(self, cond, msg):
        if not cond:
            print(f"\n{'!' * 8} INVARIANT FAILURE @ round {self.stats['rounds']} (seed {self.soak_seed}): {msg}")
            print(f"    replay with: python3 soak_lab.py --seed {self.soak_seed}")
            print("    round journal:", self._journal[-1] if self._journal else "(none)")
            self.progress(final=True)
            raise AssertionError(msg)

    def check_invariants(self):
        n0, n1 = self.n0, self.n1
        end = time.time() + 25
        while time.time() < end and n0.getbestblockhash() != n1.getbestblockhash():
            time.sleep(0.3)
        t0, t1 = n0.getbestblockhash(), n1.getbestblockhash()
        self._inv(t0 == t1, f"nodes diverged: node0={t0} node1={t1}")
        h0, h1 = n0.getblockcount(), n1.getblockcount()
        self._inv(h0 == h1, f"height mismatch {h0} != {h1}")
        self._inv(h0 >= self._last_height, f"chain height regressed {self._last_height} -> {h0}")
        self._last_height = h0
        for i, n in enumerate(self.nodes):
            try:
                halted = n.getaggproofinfo().get("halted")
            except Exception:
                halted = None
            self._inv(halted in (False, None), f"node{i} reports HALTED")
        try:
            floor = n0.getfinalityinfo()["finality_floor"]
            self._inv(floor >= self._last_floor_seen, f"finality floor regressed {self._last_floor_seen} -> {floor}")
            self._inv(floor <= h0, f"finality floor {floor} above tip {h0}")
            self._last_floor_seen = floor
        except Exception:
            pass

    def progress(self, final=False):
        s, el = self.stats, time.time() - self._t0
        tip = self.n0.getblockcount()
        rate = tip / el if el else 0
        print(f"[{int(el):>6}s] round {s['rounds']:>5} tip={tip:>6} ({rate:4.1f} blk/s) "
              f"mempool={len(self.n0.getrawmempool()):>4} floor={self._floor:>5} chains={len(self.chains):>3} "
              f"| v1={s['v1']} lock={s['lock']} reg={s['register']} inj={s['inject']} reorg={s['reorg']} "
              f"anchor={s['anchor']} mintfail={s['mint_fail']} rabort={s['reorg_abort']} | rej v1={s['v1_reject']} lock={s['lock_reject']} reg={s['register_reject']}"
              + ("  [FINAL]" if final else ""), flush=True)

    def run_test(self):
        self.rng = random.Random(self.soak_seed)
        self.n0, self.n1 = self.nodes
        self.connect_nodes(0, 1)
        self.signer = wots.Signer(SEED_WALLET)
        self.w = MiniWallet(self.signer)
        self.o = self.signer.owner
        self.oh = self.o.hex()
        self.coins, self.next_recover, self.chains = [], 1, []
        self._floor, self._btc_prev = 0, btc_anchor.block_hash(self._checkpoint)
        self._last_height, self._last_floor_seen = 0, 0
        self._journal, self._t0 = [], time.time()
        self.stats = dict(rounds=0, v1=0, v1_reject=0, lock=0, lock_reject=0, register=0,
                          register_reject=0, inject=0, reorg=0, anchor=0, mint_fail=0, reorg_abort=0)
        print(f"== SOAK seed={self.soak_seed} seconds={self.seconds} nodes={self.n0.rpcport}/{self.n1.rpcport} ==",
              flush=True)

        self.n0.generatetoowner(self.oh, 45); self.sync_blocks(); self.refill()
        for _ in range(4):
            self.send_register()
        self.n0.generateblock(self.oh); self.sync_blocks()

        deadline = time.time() + self.seconds
        while time.time() < deadline:
            rng = self.rng
            ops = []
            for _ in range(rng.randint(1, 4)):
                self.send_v1(); ops.append("v1")
            if rng.random() < 0.30:
                self.send_lock(); ops.append("lock")
            if rng.random() < 0.10:
                self.send_register(); ops.append("register")
            if rng.random() < 0.30:
                self.inject_via_n1(); ops.append("inject")
            if rng.random() < 0.85:
                k = rng.randint(1, 3)
                for _ in range(k):
                    self.mine_block()
                ops.append(f"mine_full x{k}")
            else:
                self.n0.generatetoowner(self.oh, 1); ops.append("mine_empty")
            self.sync_blocks()
            if rng.random() < 0.15:
                self.do_reorg(); ops.append("reorg")
            if rng.random() < 0.20:
                self.do_anchor(); ops.append("anchor")
            self.sync_blocks()
            self.check_invariants()
            self.stats["rounds"] += 1
            if self.record:
                self._journal.append((self.stats["rounds"], ops))
            else:
                self._journal = [(self.stats["rounds"], ops)]
            if self.stats["rounds"] % 25 == 0:
                self.progress()

        self.progress(final=True)
        print(f"== SOAK complete: {self.stats['rounds']} rounds, tip {self.n0.getblockcount()}, "
              f"no invariant failures. seed={self.soak_seed} ==", flush=True)
        self.signer.close()


if __name__ == "__main__":
    Soak().main()
