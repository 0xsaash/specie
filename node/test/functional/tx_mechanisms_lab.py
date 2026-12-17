#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Manual lab: a local 2-node regtest network that runs the transaction rules as a matrix.
It uses instant regtest mining, a Python MiniWallet with real signatures (no wallet daemon), and
two connected nodes so tx and block relay are covered. Each row prints PASS or FAIL.
The lab runs on the node-only fee fixture with a 2 KiB payload target.
Groups cover wire decoding, value rules, shapes, signatures, expiry, maturity, shape bounds,
double spends, chained spends, relay, reorgs, eviction, template selection, base-fee congestion,
competing chains and bridge register/lock. A lab, not a CI gate.
  python3 tx_mechanisms_lab.py          run the matrix and tear down
  python3 tx_mechanisms_lab.py --keep   leave both nodes running for interactive RPC
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, JSONRPCException, fee_fixture_binary
from test_framework import wots, bridge_tx
from test_framework.miniwallet import (MiniWallet, Coin, txid as tx_digest, serialize_tx,
                                       WORKED_EXAMPLE_EXPIRY, F_FEE, sec_fee)
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_generic, ser_string, CInv, MSG_BLOCK

SEED = bytes([0xA1 + i for i in range(48)])
FLOOR = 21000
BURN = bytes(48)

OFF_VERSION, OFF_N_IN, OFF_N_OUT = 0, 1, 2
OFF_IN0_AMOUNT, OFF_IN0_OWNER = 3, 11


def _salt(tag):
    return bytes([tag & 0xff, (tag >> 8) & 0xff]) + bytes(46)


def _set(hex_str, off, val):
    b = bytearray.fromhex(hex_str); b[off] = val; return b.hex()


class TxMechanismsLab(SpecieTestFramework):
    def set_test_params(self):
        self.binary = fee_fixture_binary()
        self.num_nodes = 2

    def _row(self, group, label, ok):
        self.rows.append((group, label, ok))
        if not ok:
            self.failures += 1
        print(f"  [{'PASS' if ok else 'FAIL'}] {group}: {label}")

    def _dry(self, group, label, tx_hex, expect_allowed, expect_reason=None):
        reason = None
        try:
            res = self.nodes[0].testmempoolaccept([tx_hex])[0]
            allowed, reason = bool(res.get("allowed")), res.get("reject-reason")
        except Exception as e:
            allowed, reason = False, f"decode/-22 ({str(e)[:40]})"
        ok = (allowed == expect_allowed) and (expect_reason is None or reason == expect_reason)
        if not ok:
            print(f"      (mismatch: allowed={allowed} reason={reason})")
        self._row(group, label, ok)

    def _sign(self, inputs, outputs, fee_max, expiry=WORKED_EXAMPLE_EXPIRY):
        dig = tx_digest(inputs, outputs, fee_max, expiry)
        sigs = [self.w.signer.sign(dig) for _ in inputs]
        return serialize_tx(inputs, outputs, sigs, fee_max, expiry).hex(), dig.hex()

    def _relayed(self, txid, timeout=20):
        end = time.time() + timeout
        while time.time() < end:
            if all(txid in n.getrawmempool() for n in self.nodes):
                return True
            time.sleep(0.2)
        return False

    def _gone(self, txid, timeout=20):
        end = time.time() + timeout
        while time.time() < end:
            if all(txid not in n.getrawmempool() for n in self.nodes):
                return True
            time.sleep(0.2)
        return False

    def run_test(self):
        self.rows, self.failures = [], 0
        n0, n1 = self.nodes
        self.connect_nodes(0, 1)
        o = self.w = None

        t0 = time.time()
        signer = wots.Signer(SEED)
        self.w = MiniWallet(signer)
        o = signer.owner
        oh = o.hex()
        n0.generatetoowner(oh, 72)
        self.sync_blocks()
        TIP = n0.getblockcount()
        coins = {h: self.w.coinbase_from_block(n0, h) for h in range(1, 65)}
        c1 = coins[1]
        self._ci = 33
        def take():
            c = coins[self._ci]; self._ci += 1; return c
        self.take = take
        print(f"== network up (keygen {time.time()-t0:.1f}s) node0={n0.rpcport} node1={n1.rpcport} tip={TIP} owner={oh[:20]}… ==")

        pristine, _ = self.w.build_spend([c1], [Coin(c1.amount - 1000, o, _salt(0x01))])

        print("== A. wire / decode contract ==")
        self._dry("A", "pristine canonical spend accepts", pristine, True)
        self._dry("A", "version != 1 rejected", _set(pristine, OFF_VERSION, 2), False)
        self._dry("A", "n_in claims 33 (> buffer) rejected", _set(pristine, OFF_N_IN, 33), False)
        self._dry("A", "n_out claims 33 (> buffer) rejected", _set(pristine, OFF_N_OUT, 33), False)
        self._dry("A", "non-canonical input owner (limb >= p) rejected", _set(pristine, OFF_IN0_OWNER + 31, 0xff), False)
        self._dry("A", "input amount > A_MAX (bit 32 set) rejected", _set(pristine, OFF_IN0_AMOUNT + 4, 0x01), False)
        self._dry("A", "trailing byte rejected", pristine + "00", False)
        self._dry("A", "short buffer rejected", pristine[:200], False)

        print("== B. value rules ==")
        at_floor, _ = self._sign([c1], [Coin(c1.amount, o, _salt(0x02))], fee_max=F_FEE + sec_fee(0, c1.amount))
        self._dry("B", "fee_max at the minimal includable ceiling (F_FEE + sec) accepts", at_floor, True)
        self._dry("B", "fee_max below F_FEE floor rejected",
                  self._sign([c1], [Coin(c1.amount, o, _salt(0x03))], fee_max=F_FEE - 1)[0], False)
        self._dry("B", "fixed output below FLOOR (2-out) rejected",
                  self._sign([c1], [Coin(FLOOR - 1, o, _salt(0x04)), Coin(c1.amount - FLOOR, o, _salt(0x05))],
                             fee_max=1000 + sec_fee(0, c1.amount))[0], False)
        # The surplus of inputs over outputs returns as change at inclusion; maxfeerate caps fee_max.
        self._dry("B", "submitted surplus (Σin−Σout) far above fee_max accepts (it returns as change)",
                  self._sign([c1], [Coin(FLOOR, o, _salt(0x06)), Coin(FLOOR, o, _salt(0x0a))],
                             fee_max=1000 + sec_fee(0, c1.amount))[0], True)
        self._dry("B", "fee_max above the default maxfeerate rejected (max-fee-exceeded)",
                  self._sign([c1], [Coin(FLOOR, o, _salt(0x0b)), Coin(FLOOR, o, _salt(0x0c))],
                             fee_max=2**31)[0], False, "max-fee-exceeded")
        self._dry("B", "over-spend (Σout > Σin) rejected",
                  self._sign([c1], [Coin(c1.amount + 1, o, _salt(0x07))], fee_max=F_FEE)[0], False)
        self._dry("B", "fee_max below realized fee (ceiling < cost) rejected",
                  self._sign([c1], [Coin(c1.amount, o, _salt(0x08)), Coin(FLOOR, o, _salt(0x09))],
                             fee_max=1)[0], False)

        print("== C. tx shapes ==")
        c2 = coins[2]
        self._dry("C", "1-in / 1-out (consolidation)",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x10))], fee_max=1000 + sec_fee(0, c1.amount))[0], True)
        self._dry("C", "1-in / 2-out (payment + floating change)",
                  self._sign([c1], [Coin(FLOOR, o, _salt(0x11)), Coin(c1.amount - FLOOR, o, _salt(0x12))],
                             fee_max=1000 + sec_fee(0, c1.amount))[0], True)
        self._dry("C", "2-in / 2-out (multi-input)",
                  self.w.build_spend([c1, c2], [Coin(FLOOR, o, _salt(0x13)),
                                                Coin(c1.amount + c2.amount - FLOOR - 1000, o, _salt(0x14))])[0], True)
        big_in = [coins[h] for h in range(1, 9)]
        self._dry("C", "8-in / 1-out (fan-in consolidation)",
                  self._sign(big_in, [Coin(sum(c.amount for c in big_in) - 1000, o, _salt(0x15))],
                             fee_max=1000 + sec_fee(0, sum(c.amount for c in big_in)))[0], True)
        self._dry("C", "0-output v1 tx rejected (MalformedNoOutputs)",
                  self._sign([c1], [], fee_max=F_FEE)[0], False)
        self._dry("C", "payment to a fresh owner (not self) accepts",
                  self._sign([c1], [Coin(FLOOR, _salt(0xBB), _salt(0x16)), Coin(c1.amount - FLOOR, o, _salt(0x17))],
                             fee_max=1000 + sec_fee(0, c1.amount))[0], True)

        print("== D. signatures ==")
        good, _ = self.w.build_spend([c1], [Coin(c1.amount - 1000, o, _salt(0x20))])
        self._dry("D", "valid XMSS-root signature accepts", good, True)
        self._dry("D", "corrupted signature byte rejected", _set(good, len(good) // 2 - (len(good) // 2 % 2), 0xff), False)
        alt = wots.Signer(bytes([0x5A + i for i in range(48)]))
        wrong = serialize_tx([c1], [Coin(c1.amount - 1000, o, _salt(0x21))],
                             [alt.sign(tx_digest([c1], [Coin(c1.amount - 1000, o, _salt(0x21))], 1000))],
                             1000).hex()
        self._dry("D", "signature by the WRONG key rejected", wrong, False)
        alt.close()

        print("== E. tx-expiry ==")
        self._dry("E", "far-future expiry accepts",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x30))], 1000 + sec_fee(0, c1.amount), expiry=TIP + 1000)[0], True)
        self._dry("E", "expiry == tip+6 still valid (admission boundary)",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x31))], 1000 + sec_fee(0, c1.amount), expiry=TIP + 6)[0], True)
        self._dry("E", "expiry == tip+5 rejected (below admission margin)",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x33))], 1000 + sec_fee(0, c1.amount), expiry=TIP + 5)[0], False, "tx-expired")
        self._dry("E", "already-expired (expiry < next height) rejected",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x32))], 1000 + sec_fee(0, c1.amount), expiry=max(1, TIP - 1))[0], False)

        print("== F. coinbase maturity ==")
        immature = self.w.coinbase_from_block(n0, TIP)
        self._dry("F", "matured coinbase (h1) spendable",
                  self._sign([c1], [Coin(c1.amount - 1000, o, _salt(0x40))], 1000 + sec_fee(0, c1.amount))[0], True)
        self._dry("F", f"immature coinbase (h{TIP}, not yet +{COINBASE_MATURITY}) unspendable",
                  self._sign([immature], [Coin(immature.amount - 1000, o, _salt(0x41))], 1000 + sec_fee(0, immature.amount))[0], False)

        print("== M. shape bounds (MAX_INPUTS/MAX_OUTPUTS = 32) ==")
        in32 = [coins[h] for h in range(1, 33)]
        tx32in = self._sign(in32, [Coin(sum(c.amount for c in in32) - 1000, o, _salt(0x200))],
                            fee_max=1000 + sec_fee(0, sum(c.amount for c in in32)))[0]
        self._dry("M", "32-in / 1-out at MAX_INPUTS accepts", tx32in, True)
        self._dry("M", "n_in field = 33 (> MAX_INPUTS) rejected", _set(tx32in, OFF_N_IN, 33), False)
        outs31 = [Coin(FLOOR, o, _salt(0x300 + i)) for i in range(31)]
        outs31.append(Coin(c1.amount - 31 * FLOOR - 1000, o, _salt(0x3FF)))
        tx32out = self._sign([c1], outs31, fee_max=1000 + sec_fee(0, c1.amount))[0]
        self._dry("M", "1-in / 32-out at MAX_OUTPUTS accepts", tx32out, True)
        self._dry("M", "n_out field = 33 (> MAX_OUTPUTS) rejected", _set(tx32out, OFF_N_OUT, 33), False)

        print("== G. double-spend / conflict ==")
        cD = self.take()
        s1, s1id = self.w.build_spend([cD], [Coin(cD.amount - 1000, o, _salt(0x50))]); s1id = s1id.hex()
        s2, s2id = self.w.build_spend([cD], [Coin(cD.amount - 9000, o, _salt(0x51))]); s2id = s2id.hex()
        n0.sendrawtransaction(s1)
        refused = False
        try:
            n0.sendrawtransaction(s2)
        except JSONRPCException as e:
            refused = e.error.get("code") == -26 and e.error.get("message") == "txn-mempool-conflict"
        self._row("G", "higher-fee same-coin double-spend rejected (no RBF, incumbent wins)",
                  refused and s1id in n0.getrawmempool() and s2id not in n0.getrawmempool())
        self._row("G", "in-batch duplicate input (one coin twice in a tx) rejected",
                  not self.nodes[0].testmempoolaccept([self._sign([cD, cD], [Coin(cD.amount, o, _salt(0x52))], 1000)[0]])[0]["allowed"])
        s3, s3id = self.w.build_spend([cD], [Coin(cD.amount - 2000, o, _salt(0x53))]); s3id = s3id.hex()
        n1_refused = False
        try:
            n1.sendrawtransaction(s3)
        except JSONRPCException as e:
            n1_refused = e.error.get("code") == -26 and e.error.get("message") == "txn-mempool-conflict"
        self._row("G", "conflict is refused on the PEER that already relayed the incumbent", n1_refused)
        n0.generateblock(oh); self.sync_blocks()
        self._row("G", "incumbent confirmed on both nodes, conflicts gone", self._gone(s1id) and self._gone(s3id))

        print("== H. chained spends ==")
        cH = self.take()
        p1, p1id = self.w.build_spend([cH], [Coin(cH.amount - 1000, o, _salt(0x60))]); p1id = p1id.hex()
        n0.sendrawtransaction(p1)
        guess = Coin(cH.amount - 1000, o, _salt(0x60))
        p2try, _ = self.w.build_spend([guess], [Coin(cH.amount - 3000, o, _salt(0x61))])
        self._row("H", "spend of an UNCONFIRMED output is rejected (ChainedSpendNotAllowed / not live)",
                  not n0.testmempoolaccept([p2try])[0]["allowed"])
        n0.generateblock(oh); self.sync_blocks()
        blk = n0.getblock(n0.getbestblockhash(), 2)
        change = None
        for tx in blk["tx"]:
            if tx.get("txid") == p1id:
                v = tx["vout"][-1]; change = Coin(v["amount"], bytes.fromhex(v["owner"]), bytes.fromhex(v["salt"]))
        self._row("H", "recovered p1's confirmed, re-floated change output", change is not None)
        if change is not None:
            p2, p2id = self.w.build_spend([change], [Coin(change.amount - 1000, o, _salt(0x62))]); p2id = p2id.hex()
            n0.sendrawtransaction(p2)
            self._row("H", "the CONFIRMED change spends in a follow-up tx", self._relayed(p2id))
            n0.generateblock(oh); self.sync_blocks()
            self._row("H", "chained child confirmed on both nodes", self._gone(p2id))

        print("== I. P2P relay ==")
        cI = self.take()
        r0, r0id = self.w.build_spend([cI], [Coin(cI.amount - 1000, o, _salt(0x70))]); r0id = r0id.hex()
        n0.sendrawtransaction(r0)
        self._row("I", "tx broadcast on node0 relays to node1", self._relayed(r0id))
        cJ = self.take()
        r1, r1id = self.w.build_spend([cJ], [Coin(cJ.amount - 1000, o, _salt(0x71))]); r1id = r1id.hex()
        n1.sendrawtransaction(r1)
        self._row("I", "tx broadcast on node1 relays to node0 (reverse)", self._relayed(r1id))
        h_before = n1.getblockcount()
        n0.generateblock(oh)
        self.sync_blocks()
        self._row("I", "block mined on node0 relays to node1", n1.getblockcount() == h_before + 1)

        print("== J. reorg + mempool re-add ==")
        cK = self.take()
        rb, rbid = self.w.build_spend([cK], [Coin(cK.amount - 1000, o, _salt(0x80))]); rbid = rbid.hex()
        n0.sendrawtransaction(rb)
        n0.generateblock(oh)
        blk = n0.getbestblockhash()
        confirmed = rbid not in n0.getrawmempool()
        n0.invalidateblock(blk)
        readded = rbid in n0.getrawmempool()
        self._row("J", "tx confirmed then, after invalidateblock, RE-ADDED to the mempool", confirmed and readded)
        n0.reconsiderblock(blk)
        self.sync_blocks()

        print("== K. mempool eviction ==")
        ck = self.take()
        base = n0.getblockcount()
        etx, eid = self.w.build_spend([ck], [Coin(ck.amount - 1000, o, _salt(0x90))], expiry=base + 6)
        eid = eid.hex()
        n0.sendrawtransaction(etx)
        pooled = eid in n0.getrawmempool()
        n0.generatetoowner(oh, 6)
        # generatetoowner blocks carry no mempool txs but must still evict what the tip has expired.
        self._row("K", "coinbase-only blocks (generatetoowner) evict an expired tx",
                  pooled and eid not in n0.getrawmempool())
        n0.generateblock(oh)
        minedblk = set(n0.getblock(n0.getbestblockhash(), 1)["tx"])
        self.sync_blocks()
        self._row("K", "a tx whose expiry_height the tip passes is EVICTED, not mined",
                  pooled and eid not in n0.getrawmempool() and eid not in minedblk)
        cs = self.take()
        sx, sxid = self.w.build_spend([cs], [Coin(cs.amount - 1000, o, _salt(0x91))]); sxid = sxid.hex()
        n0.sendrawtransaction(sx); n0.generateblock(oh); self.sync_blocks()
        again, _ = self.w.build_spend([cs], [Coin(cs.amount - 2000, o, _salt(0x92))])
        self._row("K", "spending an already-spent coin is rejected (input not live)",
                  not n0.testmempoolaccept([again])[0]["allowed"])

        print("== L. block-template selection ==")
        pool3 = []
        for i in range(3):
            h, tid = self.w.build_spend([self.take()], [Coin(coins[1].amount - (1000 + i), o, _salt(0xA0 + i))])
            n0.sendrawtransaction(h); pool3.append(tid.hex())
        n0.generateblock(oh); self.sync_blocks()
        blktx = set(n0.getblock(n0.getbestblockhash(), 1)["tx"])
        self._row("L", "generateblock (auto) includes ALL pooled txs", all(t in blktx for t in pool3) and not n0.getrawmempool())
        a, aid = self.w.build_spend([self.take()], [Coin(coins[1].amount - 1000, o, _salt(0xB0))]); aid = aid.hex()
        b, bid = self.w.build_spend([self.take()], [Coin(coins[1].amount - 1000, o, _salt(0xB1))]); bid = bid.hex()
        n0.sendrawtransaction(a); n0.sendrawtransaction(b)
        n0.generateblock(oh, [aid])
        self.sync_blocks()
        self._row("L", "named generateblock mines ONLY the named tx; the rest stay pooled",
                  aid not in n0.getrawmempool() and bid in n0.getrawmempool())
        n0.generateblock(oh); self.sync_blocks()

        print("== N. base-fee congestion ==")
        def basefee(h):
            return int(n0.getblockheader(h)["basefee"])
        n0.generatetoowner(oh, 2); self.sync_blocks()
        bf_floor = basefee(n0.getbestblockhash())
        ct, ctid = self.w.build_spend([self.take()], [Coin(coins[1].amount - 1000, o, _salt(0xC0))])
        n0.sendrawtransaction(ct)
        n0.generateblock(oh)
        n0.generatetoowner(oh, 1); self.sync_blocks()
        bf_after = basefee(n0.getbestblockhash())
        self._row("N", f"a >target block ratchets baseFee up (floor {bf_floor} -> {bf_after})", bf_after > bf_floor)
        self._row("N", "baseFee is a positive congestion price at the floor", bf_floor >= F_FEE)

        print("== O. deeper reorg ==")
        oa, oaid = self.w.build_spend([self.take()], [Coin(coins[1].amount - 1000, o, _salt(0xD0))]); oaid = oaid.hex()
        n0.sendrawtransaction(oa); n0.generateblock(oh); B1 = n0.getbestblockhash()
        ob, obid = self.w.build_spend([self.take()], [Coin(coins[1].amount - 1000, o, _salt(0xD1))]); obid = obid.hex()
        n0.sendrawtransaction(ob); n0.generateblock(oh); B2 = n0.getbestblockhash()
        n0.invalidateblock(B1)
        self._row("O", "invalidating the parent re-adds BOTH blocks' txs to the mempool",
                  oaid in n0.getrawmempool() and obid in n0.getrawmempool())
        n0.reconsiderblock(B1); self.sync_blocks()

        print("== P. P2P mininode (raw wire) ==")
        peer = n0.add_p2p_connection(P2PInterface())
        pw = self.take()
        ptx, ptid = self.w.build_spend([pw], [Coin(pw.amount - 1000, o, _salt(0xE0))]); ptid = ptid.hex()
        peer.send_without_ping(msg_generic(b"tx", ser_string(bytes.fromhex(ptx))))
        self._row("P", "a raw tx pushed over the P2P wire enters the mempool AND relays to the peer node",
                  self._relayed(ptid))
        before = n0.getbestblockhash()
        n0.generateblock(oh)
        tip = n0.getbestblockhash()
        announced = True
        try:
            peer.wait_for_inv([CInv(MSG_BLOCK, int(tip, 16))], timeout=20)
        except Exception:
            announced = False
        self._row("P", "the node announces its new tip to the mininode (inv MSG_BLOCK)", announced and tip != before)
        n0.disconnect_p2ps()
        self.sync_blocks()

        print("== Q. competing chains (fork choice + reorg re-add) ==")
        parent = n0.getbestblockhash()
        n0.setnetworkactive(False); n1.setnetworkactive(False)
        qa = self.take(); ta, taid = self.w.build_spend([qa], [Coin(qa.amount - 1000, o, _salt(0xF0))]); taid = taid.hex()
        n0.sendrawtransaction(ta); n0.generateblock(oh); n0.generatetoowner(oh, 1)
        qb = self.take(); tb, tbid = self.w.build_spend([qb], [Coin(qb.amount - 1000, o, _salt(0xF1))]); tbid = tbid.hex()
        n1.sendrawtransaction(tb); n1.generateblock(oh); n1.generatetoowner(oh, 2)
        a_tip, b_tip = n0.getbestblockhash(), n1.getbestblockhash()
        self._row("Q", "the isolated nodes built divergent tips (A=2 blocks vs B=3 blocks)",
                  a_tip != b_tip and n0.getblockcount() + 1 == n1.getblockcount())
        n0.setnetworkactive(True); n1.setnetworkactive(True); self.connect_nodes(0, 1)
        end = time.time() + 45
        while time.time() < end and not (n0.getbestblockhash() == n1.getbestblockhash() == b_tip):
            time.sleep(0.3)
        self._row("Q", "the HEAVIER chain B wins fork choice on both nodes", n0.getbestblockhash() == b_tip)
        self._row("Q", "txB (on the winning chain) is confirmed", tbid not in n0.getrawmempool())
        self._row("Q", "txA (on the orphaned chain) is RE-ADDED to node0's mempool after the reorg",
                  taid in n0.getrawmempool())

        print("== R. bridge register / lock ==")
        sg = self.w.signer
        cr = self.take()
        rwire, rtid, cid = bridge_tx.build_register(sg, cr, 5000, o, _salt(0x70))
        self._row("R", "conformant v3 register is accepted", n0.testmempoolaccept([rwire], 0)[0]["allowed"])
        n0.sendrawtransaction(rwire, 0); n0.generateblock(oh); self.sync_blocks()
        self._row("R", "register is mined (chain registered)",
                  rtid in set(n0.getblock(n0.getbestblockhash(), 1)["tx"]))
        dc = self.take()
        lw, _ = bridge_tx.build_lock(sg, dc, cid, 50000, _salt(0x71), _salt(0x72), o, _salt(0x73))
        self._row("R", "v2 lock into a REGISTERED chain is accepted", n0.testmempoolaccept([lw], 0)[0]["allowed"])
        lf, _ = bridge_tx.build_lock(sg, dc, cid, FLOOR - 1, _salt(0x74), _salt(0x75), o, _salt(0x76))
        self._row("R", "lock with a_lock below FLOOR is rejected", not n0.testmempoolaccept([lf], 0)[0]["allowed"])
        bw, _, _ = bridge_tx.build_register(sg, dc, 6000, o, _salt(0x77), bad_envelope=True)
        self._row("R", "register with a non-conformant envelope is rejected",
                  not n0.testmempoolaccept([bw], 0)[0]["allowed"])
        cu = self.take()
        fake = bridge_tx.chain_id(bridge_tx.reg_params(9999))
        uw, utid = bridge_tx.build_lock(sg, cu, fake, 50000, _salt(0x78), _salt(0x79), o, _salt(0x7a))
        n0.sendrawtransaction(uw, 0); n0.generateblock(oh); self.sync_blocks()
        self._row("R", "lock into an UNREGISTERED chain is pruned from the template (not mined)",
                  utid not in set(n0.getblock(n0.getbestblockhash(), 1)["tx"]))
        cd = self.take()
        dw, dtid, cid2 = bridge_tx.build_register(sg, cd, 5000, o, _salt(0x7b))
        n0.sendrawtransaction(dw, 0); n0.generateblock(oh); self.sync_blocks()
        self._row("R", "duplicate-chain_id register is pruned from the template (not re-registered)",
                  cid2 == cid and dtid not in set(n0.getblock(n0.getbestblockhash(), 1)["tx"]))

        groups = {}
        for g, _, ok in self.rows:
            groups.setdefault(g, [0, 0])
            groups[g][0] += 1 if ok else 0
            groups[g][1] += 1
        print("\n== MATRIX ==")
        for g in sorted(groups):
            p, t = groups[g]
            print(f"  group {g}: {p}/{t} {'✓' if p == t else '✗'}")
        total_p = sum(1 for _, _, ok in self.rows if ok)
        print(f"  TOTAL: {total_p}/{len(self.rows)}   tips node0={n0.getblockcount()} node1={n1.getblockcount()}")

        if "--keep" in sys.argv:
            print("\n== --keep: network left running ==")
            print(f"  build/specie-cli -chain=regtest -datadir={n0.datadir} -rpcport={n0.rpcport} getrawmempool")
            print(f"  owner (mine to it): {oh}")
            print("  Ctrl-C to stop.")
            try:
                while True:
                    time.sleep(3600)
            except KeyboardInterrupt:
                pass

        signer.close()
        if self.failures:
            raise AssertionError(f"{self.failures} matrix row(s) failed")


if __name__ == "__main__":
    TxMechanismsLab().main()
