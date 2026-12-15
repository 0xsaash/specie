#!/usr/bin/env python3
"""Live bridge-out harness: registers a destination chain, then locks value into its reserve.

Submits a REGISTER (op-5) and then one or more LOCK (op-3) transactions over rawtx, and checks the
reserve credit through getbridgemembership. A lock moves Specie value out of circulation into the
reserve, backing a wrapped token on the destination chain.
The single-key wallet (seed 0xCA repeated) spends a matured coinbase to fund the operations.
A block holds at most 32 bridge operations (MAX_BRIDGE_PROOFS), after all its ordinary transactions;
REGISTER must precede LOCK, and the lock amount must reach the minimum initial lock (210,000).
Run with the transaction flooder paused so it does not compete for coinbases.

  NODE=127.0.0.1:19591 COOKIE=/path/.cookie A_LOCK=210000 TAG=42 python3 tool_bridge_lock.py

LOCKS sets the number of locks (0 runs until the change is drained).
"""
import os, sys, json, base64, urllib.request, time, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework import wots, bridge_tx
from test_framework.miniwallet import Coin

NODE = os.environ.get("NODE", "127.0.0.1:19591")
COOKIE = open(os.environ.get("COOKIE", "/nodecookie")).read().strip()
SEED = bytes([0xCA] * 48); OWNER = wots.keygen(SEED); OWNER_HEX = OWNER.hex()
MATURITY = int(os.environ.get("MATURITY", "128")); START_H = int(os.environ.get("START_H", "1"))
A_LOCK = int(os.environ.get("A_LOCK", "210000")); TAG = int(os.environ.get("TAG", "42"))
CONFIRM_TIMEOUT = int(os.environ.get("CONFIRM_TIMEOUT", "2400"))
LOCKS = int(os.environ.get("LOCKS", "1"))


def rpc(m, p):
    """Calls a JSON-RPC method on the node and returns its result."""
    body = json.dumps({"jsonrpc": "1.0", "id": "b", "method": m, "params": p}).encode()
    req = urllib.request.Request(f"http://{NODE}/", data=body, method="POST")
    req.add_header("Authorization", "Basic " + base64.b64encode(COOKIE.encode()).decode())
    req.add_header("Content-Type", "text/plain")
    try:
        r = json.load(urllib.request.urlopen(req, timeout=90))
    except urllib.error.HTTPError as he:
        raise RuntimeError(f"HTTP{he.code}:{he.read()[:200]}")
    if r.get("error"):
        raise RuntimeError(str(r["error"])[:200])
    return r["result"]


class Signer:
    owner = OWNER
    def sign(self, dig):
        return wots.sign_seed(SEED, dig)


def salt(n):
    """Returns a 48-byte word holding n in its low 8 bytes."""
    b = bytearray(48); struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF); return bytes(b)


def wait_confirm(tid, label):
    """Waits until the transaction is mined and returns it with its on-chain outputs."""
    t0 = time.time()
    while time.time() - t0 < CONFIRM_TIMEOUT:
        try:
            rt = rpc("getrawtransaction", [tid, True])
        except Exception:
            time.sleep(10); continue
        if rt.get("confirmations", 0) and rt.get("blockhash"):
            print(f"[bridge] {label} CONFIRMED in block {rt['blockhash'][:16]} (h={rt.get('height')})", flush=True)
            return rt
        time.sleep(10)
    raise SystemExit(f"[bridge] {label} did NOT confirm within {CONFIRM_TIMEOUT}s (tid={tid[:16]})")


def change_coin(rt):
    """Returns the owner's change output of a confirmed transaction as a spendable coin."""
    for o in rt.get("vout", []):
        if o.get("owner") == OWNER_HEX:
            return Coin(o["amount"], OWNER, bytes.fromhex(o["salt"]))
    raise SystemExit("[bridge] no OWNER change output in the confirmed tx")


def main():
    nid = {"main": 1, "test": 2, "regtest": 3}[rpc("getblockchaininfo", [])["chain"]]
    sgn = Signer(); tip = rpc("getblockcount", [])
    print(f"[bridge] owner={OWNER_HEX[:16]} net_id={nid} tip={tip} a_lock={A_LOCK} tag={TAG}", flush=True)

    reg_tid = chain_id = None
    for h in range(START_H, tip - MATURITY + 1):
        blk = rpc("getblock", [rpc("getblockhash", [h]), 2])
        for cb in blk.get("coinbase", []):
            if cb.get("owner") != OWNER_HEX:
                continue
            coin = Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"]))
            wire, _loc_tid, chain_id = bridge_tx.build_register(sgn, coin, TAG, OWNER, salt(1), network_id=nid)
            try:
                reg_tid = rpc("sendrawtransaction", [wire, 0])
                print(f"[bridge] REGISTER submitted tid={reg_tid[:16]} chain_id={chain_id.hex()[:24]} "
                      f"(funding coinbase h={h}, amount={coin.amount})", flush=True)
            except Exception as e:
                if "missing-or-spent" in str(e):
                    continue
                raise SystemExit(f"[bridge] REGISTER rejected: {str(e)[:200]}")
            break
        if reg_tid:
            break
    if not reg_tid:
        raise SystemExit("[bridge] no spendable matured OWNER coinbase found to fund the register")

    reg_rt = wait_confirm(reg_tid, "REGISTER")
    seed = change_coin(reg_rt)
    print(f"[bridge] register change coin = {seed.amount} units (seeds the lock loop)", flush=True)

    done = 0
    while LOCKS == 0 or done < LOCKS:
        if seed.amount < A_LOCK + 1_000_000:
            print(f"[bridge] change drained ({seed.amount} < a_lock+fees); stopping after {done} locks", flush=True)
            break
        i = done
        dest = salt(0x20000 + i); nonce = salt(0x70000 + i)
        wire, _ = bridge_tx.build_lock(sgn, seed, chain_id, A_LOCK, dest, nonce, OWNER, salt(0x1000 + i),
                                       network_id=nid)
        try:
            lock_tid = rpc("sendrawtransaction", [wire, 0])
        except Exception as e:
            print(f"[bridge] LOCK #{i + 1} rejected: {str(e)[:200]} — backing off", flush=True)
            time.sleep(30); continue
        lock_rt = wait_confirm(lock_tid, f"LOCK #{i + 1}")
        seed = change_coin(lock_rt)
        done += 1
        if done % 10 == 0 or done == LOCKS:
            try:
                m = rpc("getbridgemembership", [lock_rt["blockhash"]])
                leaves = m.get("leaves", m.get("pairs", []))
                op3 = any(l.get("op_type") == 3 for l in leaves)
                print(f"[bridge] progress: {done} locks confirmed; last block h={m.get('height')} "
                      f"leaves={len(leaves)} op3_lock_leaf={op3} change_left={seed.amount}", flush=True)
            except Exception as e:
                print(f"[bridge] progress: {done} locks; membership note: {str(e)[:120]}", flush=True)

    print(f"[bridge] DONE: {done} lock(s) into chain {chain_id.hex()[:24]} "
          f"(register block {reg_rt['blockhash'][:12]}).", flush=True)


if __name__ == "__main__":
    main()
