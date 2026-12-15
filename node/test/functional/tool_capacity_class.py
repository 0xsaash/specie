#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Capacity-class boundary checks using the exported consensus ladder.

CAP_MODE=connect checks assembly at CAP_K * 32 inputs (default: the top class).
CAP_MODE=matured checks that an ancestry-derived matured coin takes a body-only
maximum-load block over the cap, while a smaller control block connects.
CAP_MODE=relay checks peer rejection of an over-cap block.
CAP_MODE=prove times the node's fold producer through a connected class block.

Examples:
    python3 node/test/functional/tool_capacity_class.py
    CAP_MODE=matured python3 node/test/functional/tool_capacity_class.py
    CAP_MODE=prove CAP_K=16 CAP_FRI=0 python3 node/test/functional/tool_capacity_class.py

Proving uses every preceding block in the fixture chain and can take hours.
"""
import json
import os
from pathlib import Path
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import rpc_port, p2p_port

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin, txid as tx_digest, serialize_tx, WORKED_EXAMPLE_EXPIRY
    _HAVE = True
except Exception as e:
    _HAVE, _ERR = False, e

_constants = json.loads((Path(__file__).resolve().parents[3] / "conformance" / "consensus_constants.json").read_text())["aggregate_consensus"]
SIG_CLASSES = tuple(_constants["sig_classes"])
TOP = _constants["top_sig_class"]
assert TOP == SIG_CLASSES[-1]

FIX = 1_000_000
FEE = 10_000_000


def salt(n):
    b = bytearray(48); struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF); return bytes(b)
def sink(n):
    b = bytearray(48); struct.pack_into("<I", b, 8, n & 0xffffffff); struct.pack_into("<I", b, 12, 0x0badf00d); return bytes(b)
def mowner(n):
    b = bytearray(48); struct.pack_into("<I", b, 0, 0x40000000 | (n & 0x3fffffff)); return bytes(b).hex()


MODE = os.environ.get("CAP_MODE", "connect")
os.environ.setdefault("SPECIE_PROVERD", os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "..", "prover", "fold", "target", "release", "specie-proverd")))


def prove_lines(node):
    """Return per-block (build, prove) seconds the fold daemon logged, in height order."""
    import re
    out = []
    try:
        txt = open(os.path.join(node.datadir, "node.out"), errors="replace").read()
    except Exception:
        return out
    for m in re.finditer(r"build ([0-9.]+)s / prove ([0-9.]+)s", txt):
        out.append((float(m.group(1)), float(m.group(2))))
    return out


class CapacityClass(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2 if MODE == "relay" else 1

    def setup_nodes(self):
        for i in range(self.num_nodes):
            nd = TestNode(i, os.path.join(self.tmpdir, f"n{i}"), rpc_port(i), p2p_port(i))
            if MODE == "prove":
                fri = os.environ.get("CAP_FRI", "1")
                nd.start(["-aggproof=0", "-prove", f"-provefri={fri}"], rpc_timeout=1500)
            else:
                nd.start(None)
            self.nodes.append(nd)

    def run_test(self):
        if not _HAVE:
            print(f"tool_capacity_class SKIP: signer dylib unavailable ({_ERR})"); return
        n = self.nodes[0]
        sg = wots.Signer(bytes((0x41 + i) & 0xff for i in range(48)))
        w = MiniWallet(sg)
        self.sc = 0
        self.mblk = 0

        def fund(need):
            coins = []
            nfan = (need + 30) // 31
            base = n.getblockcount()
            n.generatetoowner(sg.owner.hex(), nfan + 8)
            cbs = [w.coinbase_from_block(n, h) for h in range(base + 1, base + nfan + 1)]
            for cb in cbs:
                outs = []
                for _ in range(31):
                    self.sc += 1
                    outs.append(Coin(FIX, sg.owner, salt(self.sc)))
                floom = Coin(cb.amount - 31 * FIX - FEE, sg.owner, salt(self.sc + 10_000_000))
                txh, tid = w.build_spend([cb], outs + [floom])
                n.sendrawtransaction(txh, 0)
                n.generateblock(mowner(self.mblk), [tid.hex()]); self.mblk += 1
                coins.extend(outs)
            n.generatetoowner(mowner(self.mblk), 8); self.mblk += 1
            return coins[:need]

        def big_tx(inputs):
            self.sc += 1
            out = [Coin(sum(c.amount for c in inputs) - FEE, sink(self.sc), salt(self.sc))]
            dig = tx_digest(inputs, out, FEE, WORKED_EXAMPLE_EXPIRY)
            one = sg.sign(dig)
            txh = serialize_tx(inputs, out, [one] * len(inputs), FEE, WORKED_EXAMPLE_EXPIRY).hex()
            return txh, dig.hex()

        def drain_basefee(nblocks=None):
            if nblocks is None:
                nblocks = int(os.environ.get("CAP_DRAIN", "220"))
            n.generatetoowner(mowner(self.mblk), nblocks); self.mblk += 1

        def mine_class_block(k, label):
            coins = fund(32 * k)
            drain_basefee()
            tids = []
            for j in range(k):
                txh, tid = big_tx(coins[j * 32:(j + 1) * 32])
                n.sendrawtransaction(txh, 0); tids.append(tid)
            load = 32 * k
            try:
                n.generateblock(mowner(self.mblk), tids); self.mblk += 1
                print(f"  {label}: load={load} → CONNECTED (class {load if load <= TOP else 'INVALID'})", flush=True)
                return True
            except Exception as e:
                print(f"  {label}: load={load} → REJECTED: {str(e)[:90]}", flush=True)
                return False

        def out_tx(coin, nout):
            FEE_M = 300_000
            val = coin.amount - FEE_M
            per = val // nout
            outs = []
            for i in range(nout):
                self.sc += 1
                amt = per + (val - per * nout if i == 0 else 0)
                outs.append(Coin(amt, sg.owner, salt(self.sc)))
            txh, tid = w.build_spend([coin], outs)
            return txh, tid.hex()

        if MODE == "matured":
            SEG_PER = 8
            def seg_load(s):  return s // SEG_PER + 1
            def cls(load):
                for c in SIG_CLASSES:
                    if c >= load:
                        return c
                return 0
            NOUT = 32
            N_MAT = 1
            seg_budget = (SEG_PER * TOP - 1) - 1
            full = seg_budget // (1 + NOUT)
            rem = seg_budget - full * (1 + NOUT)
            assert rem >= 2, "remainder must be a buildable (≥1-out) tx"
            s_test = 1 + (full + 1) + (full * NOUT + (rem - 1))
            s_ctrl = 1 + full + (full * NOUT)
            assert cls(max(full + 1, seg_load(s_test))) == TOP, "test block must be body-only class TOP"
            assert cls(max(full,     seg_load(s_ctrl))) == TOP, "control block must be body-only class TOP"
            assert cls(max(full + 1, seg_load(s_test + N_MAT))) == 0,   "test must go over-cap once matured is added"
            assert cls(max(full,     seg_load(s_ctrl + N_MAT))) == TOP, "control must stay in-class with matured"
            print(f"=== capacity matured: n_matured tips a body-only class-{TOP} block over-cap (capacity count residual) ===", flush=True)
            print(f"  test  block: {full+1} txs, body seg {s_test} → body-only class {TOP}; +matured({N_MAT}) → seg {s_test+N_MAT} → INVALID", flush=True)
            print(f"  ctrl  block: {full} txs, body seg {s_ctrl} → body-only class {TOP}; +matured({N_MAT}) → seg {s_ctrl+N_MAT} → class {TOP}", flush=True)

            coins = fund(full + 1)
            drain_basefee()
            full_tids = []
            for j in range(full):
                txh, tid = out_tx(coins[j], NOUT)
                n.sendrawtransaction(txh, 0); full_tids.append(tid)
            txh, small_tid = out_tx(coins[full], rem - 1)
            n.sendrawtransaction(txh, 0)

            base = n.getblockcount()
            rejected, err = False, ""
            try:
                n.generateblock(mowner(self.mblk), full_tids + [small_tid]); self.mblk += 1
            except Exception as e:
                rejected, err = True, str(e)[:100]
            still = n.getblockcount() == base
            print(f"  TEST  (body-only class {TOP}, matured tips over): "
                  f"{'REJECTED' if rejected and still else 'CONNECTED (!!)'}{('  — ' + err) if rejected else ''}", flush=True)
            assert rejected and still, "the matured-tips-over block must be rejected at connect (capacity count BlockClassInvalid gate)"

            base = n.getblockcount()
            n.generateblock(mowner(self.mblk), full_tids); self.mblk += 1
            connected = n.getblockcount() == base + 1
            print(f"  CTRL  (body-only class {TOP}, matured stays in-class): "
                  f"{'CONNECTED' if connected else 'REJECTED (!!)'}", flush=True)
            assert connected, "the matured-safe sibling must connect — otherwise the reject was not matured-specific"
            print(f"\nOK capacity-matured: both blocks are body-only class {TOP}; the ancestry-matured coinbase "
                  f"tips ONLY the {full+1}-tx block to BlockClassInvalid (rejected at connect), while its matured-safe "
                  f"{full}-tx sibling connects. The capacity count accept-but-unprovable residual is closed.", flush=True)
            return

        if MODE == "prove":
            import time
            K = int(os.environ.get("CAP_K", "4"))
            load = 32 * K
            fri = os.environ.get("CAP_FRI", "1")
            assert load <= TOP, f"K={K} gives load {load} > TOP_SIG_CLASS; an over-cap block is unprovable by design"
            print(f"=== capacity PROVE: class {load} (K={K} 32-in txs), FRI={'production' if fri == '0' else 'dev'} ===",
                  flush=True)
            assert mine_class_block(K, f"class {load}"), "the class block must connect before it can be proven"
            H = n.getblockcount()
            print(f"  class block is height {H}; the producer must fold blocks 1..{H} in order", flush=True)

            deadline = time.time() + int(os.environ.get("CAP_PROVE_TIMEOUT", "36000"))
            last = -1
            while time.time() < deadline:
                lines = prove_lines(n)
                if len(lines) >= H:
                    break
                if len(lines) != last:
                    last = len(lines)
                    done = lines[-1] if lines else (0, 0)
                    print(f"    folded {len(lines)}/{H} (last: build {done[0]:.1f}s / prove {done[1]:.1f}s)", flush=True)
                time.sleep(15)
            lines = prove_lines(n)
            assert len(lines) >= H, (f"producer folded only {len(lines)}/{H} blocks before the timeout — raise "
                                     f"CAP_PROVE_TIMEOUT, or use dev FRI (CAP_FRI=1)")

            cb, cp = lines[H - 1]
            base = lines[:H - 1]
            bb = sum(x[0] for x in base) / len(base) if base else 0.0
            bp = sum(x[1] for x in base) / len(base) if base else 0.0
            print(f"\n  baseline (blocks 1..{H-1}, near-empty): build {bb:.1f}s / prove {bp:.1f}s "
                  f"= {bb+bp:.1f}s mean over {len(base)} blocks", flush=True)
            print(f"  class {load} block  (height {H})       : build {cb:.1f}s / prove {cp:.1f}s "
                  f"= {cb+cp:.1f}s", flush=True)
            if bb + bp > 0:
                print(f"  => a class-{load} block costs {(cb+cp)/(bb+bp):.2f}x an empty one "
                      f"(+{(cb+cp)-(bb+bp):.1f}s absolute)", flush=True)
            print(f"\nOK capacity-prove: class {load} block proved end-to-end through the real producer.",
                  flush=True)
            return

        if MODE == "relay":
            import time
            n0, n1 = self.nodes[0], self.nodes[1]
            self.connect_nodes(1, 0)
            from test_framework.util import wait_until
            wait_until(lambda: n1.getconnectioncount() >= 1 and n0.getconnectioncount() >= 1, timeout=30)
            K = TOP // 32 + 1
            print(f"=== capacity relay: node0 mines an OVER-CAP block (K={K}, load {32*K}); node1 must REJECT on relay ===", flush=True)
            coins = fund(32 * K)
            drain_basefee()
            self.sync_blocks(timeout=180)
            base = n1.getblockcount()
            assert n0.getblockcount() == base, "nodes not in sync before the over-cap block"
            tids = []
            for j in range(K):
                txh, tid = big_tx(coins[j * 32:(j + 1) * 32])
                n0.sendrawtransaction(txh, 0); tids.append(tid)
            n0.generateblock(mowner(self.mblk), tids); self.mblk += 1
            over_hash = n0.getbestblockhash()
            print(f"  node0 mined the over-cap block @{n0.getblockcount()} ({over_hash[:16]}); node1 base height {base}", flush=True)
            time.sleep(8)
            h1 = n1.getblockcount()
            has_it = False
            try:
                has_it = n1.getblock(over_hash) is not None
            except Exception:
                has_it = False
            rejected = (h1 == base) and not has_it
            marks = []
            try:
                for l in open(os.path.join(n1.datadir, "node.out")).read().splitlines():
                    if any(m in l for m in ("BlockClassInvalid", "capacity", "invalid", "reject", "INVALID")):
                        marks.append(l.strip())
            except Exception:
                pass
            print(f"  node1: height={h1} (base {base}), has over-cap block={has_it} → {'REJECTED' if rejected else 'ACCEPTED (!!)'}", flush=True)
            for l in marks[-4:]:
                print("    node1 log: " + l, flush=True)
            print(f"\n{'OK' if rejected else 'FAIL'} capacity relay: node0 mined load-{32*K} block; node1 "
                  f"{'REJECTED it on receipt (SubmitBlock BlockClassInvalid) — stayed at height ' + str(base) if rejected else 'WRONGLY ACCEPTED it'}.", flush=True)
            assert rejected, "node1 must reject the over-cap block on relay"
            return

        K = int(os.environ.get("CAP_K", str(TOP // 32)))
        load = 32 * K
        over = load > TOP
        print(f"=== capacity class: ONE block, K={K} (32-in txs) → load {load}"
              f"{'  [OVER TOP CLASS — expect REJECT at assembly]' if over else f'  [expect class {load} CONNECT]'} ===", flush=True)
        connected = mine_class_block(K, f"load {load}")
        if over:
            print(f"\n{'OK' if not connected else 'FAIL'} capacity-class: load {load} (> {TOP}) was "
                  f"{'REJECTED at assembly — never minted a block peers would refuse' if not connected else 'WRONGLY ASSEMBLED (self-fork risk)'}. "
                  f"tip={n.getblockcount()}", flush=True)
            assert not connected, f"an over-capacity block (load {load}) must be refused at assembly"
        else:
            print(f"\n{'OK' if connected else 'FAIL'} capacity-class: class {load} block CONNECTED={connected}. "
                  f"tip={n.getblockcount()}", flush=True)
            assert connected, f"class {load} block should connect"


if __name__ == "__main__":
    CapacityClass().main()
