#!/usr/bin/env python3
"""Manual load tool: continuously drives a live node toward maximum block capacity.
A single-key wallet (seed bytes 0xCA) owns the mined coinbases. The node forbids chained spends,
so the loop fans each matured coinbase out into 32 coins, waits for that transaction to confirm,
then floods 32-input transactions spent from the confirmed pool.
Load per block ramps toward 1024 inputs as coinbases mature; crossing 512 ratchets the base fee.
Env: NODE, COOKIE, FEE, MATURITY (coinbase maturity), START_H (first height to harvest).
"""
import os, sys, json, base64, urllib.request, time, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework import wots
from test_framework.miniwallet import Coin, serialize_tx, txid as txdig, WORKED_EXAMPLE_EXPIRY

NODE = os.environ.get("NODE", "127.0.0.1:19591")
COOKIE = open(os.environ.get("COOKIE", "/nodecookie")).read().strip()
SEED = bytes([0xCA]*48); OWNER = wots.keygen(SEED)
FEE = int(os.environ.get("FEE","200000")); MATURITY = int(os.environ.get("MATURITY","128")); START_H = int(os.environ.get("START_H","1"))
NID = 3

def rpc(m, p):
    body = json.dumps({"jsonrpc":"1.0","id":"l","method":m,"params":p}).encode()
    req = urllib.request.Request(f"http://{NODE}/", data=body, method="POST")
    req.add_header("Authorization", "Basic "+base64.b64encode(COOKIE.encode()).decode()); req.add_header("Content-Type","text/plain")
    try:
        r = json.load(urllib.request.urlopen(req, timeout=90))
    except urllib.error.HTTPError as he:
        raise RuntimeError(f"HTTP{he.code}:{he.read()[:200]}")
    if r.get("error"): raise RuntimeError(str(r["error"])[:120])
    return r["result"]

_sc = 0
def salt(n): b = bytearray(48); struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF); return bytes(b)
def sendtx(ins, outs):
    dig = txdig(ins, outs, FEE, WORKED_EXAMPLE_EXPIRY, network_id=NID); sig = wots.sign_seed(SEED, dig)
    return rpc("sendrawtransaction", [serialize_tx(ins, outs, [sig]*len(ins), FEE, WORKED_EXAMPLE_EXPIRY).hex(), 0])

seen_cb = set(); pool = []
pending = {}

def confirm_pending():
    if not pending: return
    for t in list(pending.keys()):
        try:
            rt = rpc("getrawtransaction", [t, True])
        except Exception:
            pending.pop(t, None); continue
        if rt.get("confirmations", 0) and rt.get("blockhash"):
            outs = rt.get("vout") or rt.get("outputs") or []
            for o in outs:
                if o.get("owner") == OWNER.hex():
                    pool.append(Coin(o["amount"], OWNER, bytes.fromhex(o["salt"])))
            pending.pop(t, None)

def harvest():
    global _sc
    tip = rpc("getblockcount", [])
    for h in range(START_H, tip - MATURITY + 1):
        if h in seen_cb: continue
        blk = rpc("getblock", [rpc("getblockhash", [h]), 2])
        for cb in blk.get("coinbase", []):
            if cb.get("owner") == OWNER.hex():
                seen_cb.add(h); c = Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"]))
                per = (c.amount-FEE)//32; outs=[]
                for _ in range(31): _sc+=1; outs.append(Coin(per, OWNER, salt(_sc)))
                _sc+=1; outs.append(Coin(c.amount-FEE-per*31, OWNER, salt(_sc)))
                try: tid = sendtx([c], outs); pending[tid] = outs
                except Exception as e: print("  fan err:", str(e)[:80], flush=True)

if __name__ == "__main__":
    NID = {"main":1,"test":2,"regtest":3}[rpc("getblockchaininfo",[])["chain"]]
    globals()["NID"]=NID
    print(f"[loader] owner={OWNER.hex()[:24]} net_id={NID} maturity={MATURITY} start_h={START_H} fee={FEE} tip={rpc('getblockcount',[])}", flush=True)
    it = 0
    while True:
        it += 1
        try: confirm_pending(); harvest()
        except Exception as e: print("  loop err:", str(e)[:90], flush=True)
        flooded = 0
        while len(pool) >= 32:
            ins = pool[:32]; _sc += 1
            out = [Coin(sum(x.amount for x in ins)-FEE, OWNER, salt(_sc))]
            try:
                tid = sendtx(ins, out); del pool[:32]
                pending[tid] = out; flooded += 32
            except Exception as e:
                print("  flood err:", str(e)[:150], flush=True); break
        try:
            mp = rpc("getmempoolinfo", []); h = rpc("getblockcount", [])
            print(f"[loader #{it}] h={h} pool={len(pool)} pending={len(pending)} flooded_in={flooded} mempool={mp.get('size')}", flush=True)
        except Exception: pass
        time.sleep(25)
