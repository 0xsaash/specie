#!/usr/bin/env python3
"""Manual soak tool: keeps a live node's blocks near the 1024-input capacity cap for hours.
It recovers the test key's (seed bytes 0xCA) unspent coins from the chain, then recycles them with
count-preserving 32-input to 32-output transactions, so about the same number of coins circulate
every block (a 32-to-1 consolidation would shrink the coin set geometrically).
Only confirmed coins are spent because the node forbids chained spends; mined outputs refill the
pool. In-flight transactions are bounded so the mempool cannot grow without limit.
Env: NODE, COOKIE, SCAN_FROM, RUN_SECONDS (total run time), MAX_INFLIGHT, GROW_TARGET (pool size
at which it switches from splitting coins to recycling), RECOVER_EVERY (loops between resyncs),
R_BPS (security-fee rate in basis points), FEE (flat margin added to each fee).
"""
import os, sys, json, base64, urllib.request, urllib.error, time, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework import wots
from test_framework.miniwallet import Coin, serialize_tx, txid as txdig, WORKED_EXAMPLE_EXPIRY

NODE = os.environ.get("NODE", "127.0.0.1:19591")
COOKIE = open(os.environ.get("COOKIE", "/nodecookie")).read().strip()
SEED = bytes([0xCA]*48); OWNER = wots.keygen(SEED); OWNER_HEX = OWNER.hex()
FEE = int(os.environ.get("FEE", "200000")); SCAN_FROM = int(os.environ.get("SCAN_FROM", "848"))
RUN_SECONDS = int(os.environ.get("RUN_SECONDS", "14400"))
MAX_INFLIGHT = int(os.environ.get("MAX_INFLIGHT", "48"))
GROW_TARGET  = int(os.environ.get("GROW_TARGET", "1200"))
RECOVER_EVERY = int(os.environ.get("RECOVER_EVERY", "12"))

def rpc(m, p):
    body = json.dumps({"jsonrpc":"1.0","id":"s","method":m,"params":p}).encode()
    req = urllib.request.Request(f"http://{NODE}/", data=body, method="POST")
    req.add_header("Authorization", "Basic "+base64.b64encode(COOKIE.encode()).decode()); req.add_header("Content-Type","text/plain")
    try: r = json.load(urllib.request.urlopen(req, timeout=90))
    except urllib.error.HTTPError as he: raise RuntimeError(f"HTTP{he.code}:{he.read()[:120]}")
    if r.get("error"): raise RuntimeError(str(r["error"])[:120])
    return r["result"]

_CHAIN2NET = {"main": wots.NET_MAINNET, "test": wots.NET_TESTNET, "regtest": wots.NET_REGTEST}
_chain = rpc("getblockchaininfo", [])["chain"]
if _chain not in _CHAIN2NET:
    raise RuntimeError(f"unknown chain {_chain!r}; refusing to sign with a guessed domain")
NETWORK_ID = _CHAIN2NET[_chain]
print(f"[soak] signing network = {NETWORK_ID} (chain={_chain})", flush=True)

_sc = 0
def salt(n): b = bytearray(48); struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF); return bytes(b)
# The minimum fee is the size-based realized fee plus an ad-valorem security fee of R_BPS basis
# points of the summed inputs, so a flat fee cannot clear a high-value batch. FEE is a flat margin
# on top of the ad-valorem part.
R_BPS = int(os.environ.get("R_BPS", "4"))
def req_fee(sin): return (R_BPS * sin) // 10000 + FEE
def sendtx(ins, outs, fee):
    dig = txdig(ins, outs, fee, WORKED_EXAMPLE_EXPIRY, network_id=NETWORK_ID); sig = wots.sign_seed(SEED, dig)
    return rpc("sendrawtransaction", [serialize_tx(ins, outs, [sig]*len(ins), fee, WORKED_EXAMPLE_EXPIRY).hex(), 0])

def recover():
    """Rebuilds the live coin set of the test key from the chain and mempool, minus spent coins."""
    tip = rpc("getblockcount", []); outs = {}; spent = set()
    for h in range(SCAN_FROM, tip+1):
        try: blk = rpc("getblock", [rpc("getblockhash", [h]), 2])
        except Exception: continue
        for t in blk.get("tx", []):
            for i in t.get("vin", []):
                if i.get("owner") == OWNER_HEX: spent.add((i["amount"], i["salt"]))
            for o in t.get("vout", []):
                if o.get("owner") == OWNER_HEX: outs[(o["amount"], o["salt"])] = o["salt"]
        if h <= tip-128:
            for cb in blk.get("coinbase", []):
                if cb.get("owner") == OWNER_HEX: outs[(cb["amount"], cb["salt"])] = cb["salt"]
    for tid in rpc("getrawmempool", []):
        try: t = rpc("getrawtransaction", [tid, 1])
        except Exception: continue
        for i in t.get("vin", []):
            if i.get("owner") == OWNER_HEX: spent.add((i["amount"], i["salt"]))
    return [Coin(amt, OWNER, bytes.fromhex(s)) for (amt, s) in outs if (amt, s) not in spent]

pool = []; pending = {}
def confirm():
    if not pending: return
    for t in list(pending.keys()):
        try: rt = rpc("getrawtransaction", [t, 1])
        except Exception: pending.pop(t, None); continue
        if rt.get("confirmations", 0) and rt.get("blockhash"):
            for o in rt.get("vout", []):
                if o.get("owner") == OWNER_HEX: pool.append(Coin(o["amount"], OWNER, bytes.fromhex(o["salt"])))
            pending.pop(t, None)

if __name__ == "__main__":
    t0 = time.time()
    print(f"[soak] owner={OWNER_HEX[:16]} tip={rpc('getblockcount',[])} run={RUN_SECONDS}s — recovering...", flush=True)
    pool.extend(recover())
    print(f"[soak] recovered {len(pool)} live coins", flush=True)
    it = 0; peak = 0
    def split32(c, fee):
        global _sc
        per = (c.amount - fee) // 32; o = []
        for _ in range(31): _sc += 1; o.append(Coin(per, OWNER, salt(_sc)))
        _sc += 1; o.append(Coin(c.amount - fee - per*31, OWNER, salt(_sc)))
        return o
    while time.time() - t0 < RUN_SECONDS:
        it += 1
        try:
            if it > 1 and it % RECOVER_EVERY == 1:
                live = recover(); pool[:] = live; pending.clear()
                print(f"  [resync #{it}] live set from chain = {len(pool)} coins", flush=True)
            confirm()
            if len(pool) < 32 and not pending:
                pool.extend(recover())
            staged = 0; mode = "recycle" if len(pool) >= GROW_TARGET else "grow"
            if mode == "grow":
                while pool and len(pending) < MAX_INFLIGHT:
                    c = pool[-1]
                    fee = req_fee(c.amount)
                    if c.amount < fee + 64: pool.pop(); continue
                    fo = split32(c, fee)
                    try: tid = sendtx([c], fo, fee); pool.pop(); pending[tid] = fo; staged += 1
                    except Exception as e:
                        if "bad-signature" in str(e): raise SystemExit(f"soak signed for the wrong domain: {e}")
                        if any(s in str(e) for s in ("missing-or-spent", "txn-mempool-conflict")): pool.pop(); continue
                        print(f"  fan err: {str(e)[:100]}", flush=True); break
            else:
                while len(pool) >= 32 and len(pending) < MAX_INFLIGHT:
                    ins = pool[:32]
                    sin = sum(x.amount for x in ins); fee = req_fee(sin); tot = sin - fee
                    if tot < 32: del pool[:32]; continue
                    per = tot // 32; outs = []
                    for _ in range(31): _sc += 1; outs.append(Coin(per, OWNER, salt(_sc)))
                    _sc += 1; outs.append(Coin(tot - per*31, OWNER, salt(_sc)))
                    try:
                        tid = sendtx(ins, outs, fee); del pool[:32]; pending[tid] = outs; staged += 32
                    except Exception as e:
                        if "bad-signature" in str(e): raise SystemExit(f"soak signed for the wrong domain: {e}")
                        if any(s in str(e) for s in ("missing-or-spent", "txn-mempool-conflict")): del pool[:32]; continue
                        print(f"  send err sum_in={sin} tot={tot} per={per} fee={fee}: {str(e)[:260]}", flush=True); break
            mp = rpc("getmempoolinfo", []); h = rpc("getblockcount", [])
            try:
                tb = rpc("getblock", [rpc("getblockhash", [h]), 2])
                tin = sum(len(t.get("vin", [])) for t in tb.get("tx", []))
                peak = max(peak, tin)
            except Exception: tin = -1
            print(f"[soak #{it} +{int(time.time()-t0)}s {mode}] h={h} tip_in={tin} peak={peak} pool={len(pool)} inflight={len(pending)} staged={staged} mp={mp.get('size')} bytes={mp.get('bytes')}", flush=True)
        except Exception as e:
            print(f"  loop err: {str(e)[:100]}", flush=True)
        time.sleep(20)
    print(f"[soak] DONE after {int(time.time()-t0)}s, {it} loops, peak_block_inputs={peak}", flush=True)
