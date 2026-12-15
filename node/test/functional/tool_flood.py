#!/usr/bin/env python3
"""Manual load tool: floods a live node with 32-input transactions to fill its mempool.
It scans the chain for coins owned by the fixed test key (seed bytes 0xCA), including matured
coinbases, groups them 32 at a time, signs each group once and submits it with sendrawtransaction.
The goal is a mempool deep enough that a block reaches the 1024-input capacity-class maximum.
The signing network id is taken from getblockchaininfo; an unknown chain aborts.
Env: NODE (host:port), COOKIE (RPC cookie file), SCAN_FROM (first block height to scan).
"""
import os, sys, json, base64, urllib.request, urllib.error, time, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework import wots
from test_framework.miniwallet import Coin, serialize_tx, txid as txdig, WORKED_EXAMPLE_EXPIRY

NODE = os.environ.get("NODE", "127.0.0.1:19591")
COOKIE = open(os.environ.get("COOKIE", "/nodecookie")).read().strip()
SEED = bytes([0xCA]*48); OWNER = wots.keygen(SEED); OWNER_HEX = OWNER.hex()
FEE = 200000; SCAN_FROM = int(os.environ.get("SCAN_FROM", "848"))

def rpc(m, p):
    body = json.dumps({"jsonrpc":"1.0","id":"f","method":m,"params":p}).encode()
    req = urllib.request.Request(f"http://{NODE}/", data=body, method="POST")
    req.add_header("Authorization", "Basic "+base64.b64encode(COOKIE.encode()).decode()); req.add_header("Content-Type","text/plain")
    try: r = json.load(urllib.request.urlopen(req, timeout=90))
    except urllib.error.HTTPError as he: raise RuntimeError(f"HTTP{he.code}:{he.read()[:150]}")
    if r.get("error"): raise RuntimeError(str(r["error"])[:150])
    return r["result"]

_sc = 0
def salt(n): b = bytearray(48); struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF); return bytes(b)

def recover_live():
    """Scans blocks from SCAN_FROM for spendable coins of the test key, including matured coinbases."""
    tip = rpc("getblockcount", []); coins = []
    for h in range(SCAN_FROM, tip+1):
        try: blk = rpc("getblock", [rpc("getblockhash",[h]), 2])
        except Exception: continue
        for t in blk.get("tx", []):
            for o in t.get("vout", []):
                if o.get("owner") == OWNER_HEX:
                    coins.append(Coin(o["amount"], OWNER, bytes.fromhex(o["salt"])))
        if h <= tip-128:
            for cb in blk.get("coinbase", []):
                if cb.get("owner") == OWNER_HEX:
                    coins.append(Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"])))
    return coins

if __name__ == "__main__":
    _chain = rpc("getblockchaininfo", [])["chain"]
    NETWORK_ID = {"main": 1, "test": 2, "regtest": 3}.get(_chain)
    if NETWORK_ID is None:
        raise SystemExit(f"unknown chain {_chain!r}; refusing to sign with a guessed domain")
    print(f"[flood] signing network = {NETWORK_ID} (chain={_chain})", flush=True)
    print(f"[flood] owner={OWNER_HEX[:16]} tip={rpc('getblockcount',[])} — recovering live coins...", flush=True)
    cand = recover_live()
    print(f"[flood] candidate coins recovered: {len(cand)}", flush=True)
    sent = live_in = 0; i = 0
    while i + 32 <= len(cand):
        ins = cand[i:i+32]; i += 32; _sc += 1
        out = [Coin(sum(x.amount for x in ins) - FEE, OWNER, salt(_sc))]
        dig = txdig(ins, out, FEE, WORKED_EXAMPLE_EXPIRY, network_id=NETWORK_ID); sig = wots.sign_seed(SEED, dig)
        raw = serialize_tx(ins, out, [sig]*len(ins), FEE, WORKED_EXAMPLE_EXPIRY).hex()
        try:
            rpc("sendrawtransaction", [raw, 0]); sent += 1; live_in += 32
        except Exception as e:
            if "missing-or-spent" in str(e): continue
            print(f"  send err @batch{i//32}: {str(e)[:110]}", flush=True); time.sleep(1)
        if sent % 8 == 0 and sent:
            mp = rpc("getmempoolinfo", [])
            print(f"[flood] sent={sent} inputs_in_mempool~{live_in} mempool_size={mp.get('size')} bytes={mp.get('bytes')}", flush=True)
    mp = rpc("getmempoolinfo", [])
    print(f"[flood] DONE sent={sent} (~{live_in} inputs); mempool size={mp.get('size')} bytes={mp.get('bytes')} — a block should now carry up to 1024 inputs", flush=True)
