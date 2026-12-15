#!/usr/bin/env python3
"""Live bridge-in harness: drives one op-4 release on a real chain end to end.

A release carries a batch proof and never comes through the mempool, so it is staged with the
stagerelease RPC and mined into a block by the node, which verifies it at connect time. The proof
is a production-parameter burn proof from the release-accept bundle (by default the repository's
node/test/fixtures/release_accept.json, baked at production FRI). The bundle's chain id commits to
its five registration parameter words, so the harness registers exactly those (op-5), funds the
reserve with a lock (op-3) of at least the release's gross amount, then stages the release and
waits for its op-4 leaf on the active chain. Rows carry the gross amount, which is what
stagerelease takes and what leaves the reserve.

  NODE=127.0.0.1:19591 COOKIE=/path/.cookie A_LOCK=210000 python3 tool_bridge_release.py

BUNDLE overrides the bundle path. ROW selects the row (default foldable; it must expect code 0 and
carry a single release). SKIP_FUND=1 skips register and lock.
"""
import os, sys, json, base64, urllib.request, time, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework import wots, bridge_tx
from test_framework.miniwallet import Coin

NODE = os.environ.get("NODE", "127.0.0.1:19591")
COOKIE = open(os.environ.get("COOKIE", "/nodecookie")).read().strip()
SEED = bytes([0xCA] * 48); OWNER = wots.keygen(SEED); OWNER_HEX = OWNER.hex()
MATURITY = int(os.environ.get("MATURITY", "128")); START_H = int(os.environ.get("START_H", "1"))
A_LOCK = int(os.environ.get("A_LOCK", "210000"))
CONFIRM_TIMEOUT = int(os.environ.get("CONFIRM_TIMEOUT", "2400"))
BUNDLE = os.environ.get("BUNDLE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "fixtures",
                                                 "release_accept.json"))
ROW = os.environ.get("ROW", "foldable")


def rpc(m, p):
    """Calls a JSON-RPC method on the node and returns its result."""
    body = json.dumps({"jsonrpc": "1.0", "id": "b", "method": m, "params": p}).encode()
    req = urllib.request.Request(f"http://{NODE}/", data=body, method="POST")
    req.add_header("Authorization", "Basic " + base64.b64encode(COOKIE.encode()).decode())
    req.add_header("Content-Type", "text/plain")
    try:
        r = json.load(urllib.request.urlopen(req, timeout=120))
    except urllib.error.HTTPError as he:
        raise RuntimeError(f"HTTP{he.code}:{he.read()[:200]}")
    if r.get("error"):
        raise RuntimeError(str(r["error"])[:300])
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
            print(f"[release] {label} CONFIRMED in block {rt['blockhash'][:16]} (h={rt.get('height')})", flush=True)
            return rt
        time.sleep(10)
    raise SystemExit(f"[release] {label} did NOT confirm within {CONFIRM_TIMEOUT}s (tid={tid[:16]})")


def change_coin(rt):
    """Returns the owner's change output of a confirmed transaction as a spendable coin."""
    for o in rt.get("vout", []):
        if o.get("owner") == OWNER_HEX:
            return Coin(o["amount"], OWNER, bytes.fromhex(o["salt"]))
    raise SystemExit("[release] no OWNER change output in the confirmed tx")


def load_bundle():
    """Loads the release bundle and returns it with the accepting row selected by ROW."""
    if not BUNDLE:
        raise SystemExit("[release] set BUNDLE=/path/to/release_accept.json (production FRI)")
    j = json.load(open(BUNDLE))
    if not j.get("prod_fri"):
        raise SystemExit("[release] bundle is NOT prod_fri — a dev-FRI proof will NOT verify on a prod node")
    row = next((v for v in j["vectors"] if v["name"] == ROW), None)
    if row is None:
        raise SystemExit(f"[release] no '{ROW}' row in bundle")
    if row.get("expected_code") != 0:
        raise SystemExit(f"[release] row '{ROW}' expected_code={row.get('expected_code')} (want 0 = foldable/accept)")
    if row.get("b_cnt", 1) != 1:
        raise SystemExit(f"[release] row '{ROW}' carries b_cnt={row['b_cnt']} releases; stagerelease stages exactly one")
    return j, row


def main():
    nid = {"main": 1, "test": 2, "regtest": 3}[rpc("getblockchaininfo", [])["chain"]]
    j, row = load_bundle()
    f_fee = int(j.get("f_fee", 0))
    pw = bytes.fromhex(row["param_words"])
    rp = bridge_tx.reg_params_from_words(pw)
    cid_local = bridge_tx.chain_id(rp)
    cid_bundle = bytes.fromhex(row["chain_id"])
    gross = int(row["gross"])
    print(f"[release] owner={OWNER_HEX[:16]} net_id={nid} row={ROW} gross={gross} f_fee={f_fee} "
          f"a_lock={A_LOCK}", flush=True)

    if cid_local != cid_bundle:
        raise SystemExit(f"[release] chain_id mismatch: decomposed params fold to {cid_local.hex()[:24]} "
                         f"but the bundle proof binds {cid_bundle.hex()[:24]} — refusing to proceed")
    if A_LOCK < gross:
        raise SystemExit(f"[release] a_lock {A_LOCK} < gross {gross}; the reserve could not cover the release")
    print(f"[release] chain_id reproduced: {cid_bundle.hex()[:24]} (op-5 params self-certify the proof's chain)", flush=True)

    sgn = Signer(); tip = rpc("getblockcount", [])

    if os.environ.get("SKIP_FUND") == "1":
        print("[release] SKIP_FUND=1: chain already registered + funded on-chain; going straight to release", flush=True)
        return release_phase(row, cid_bundle)

    reg_tid = None
    for h in range(START_H, tip - MATURITY + 1):
        blk = rpc("getblock", [rpc("getblockhash", [h]), 2])
        for cb in blk.get("coinbase", []):
            if cb.get("owner") != OWNER_HEX:
                continue
            coin = Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"]))
            wire, _tid, cid = bridge_tx.build_register_full(sgn, coin, rp, OWNER, salt(1), network_id=nid)
            if cid != cid_bundle:
                raise SystemExit("[release] build_register_full produced a different chain_id — abort")
            try:
                reg_tid = rpc("sendrawtransaction", [wire, 0])
                print(f"[release] REGISTER submitted tid={reg_tid[:16]} chain_id={cid.hex()[:24]} "
                      f"(funding coinbase h={h})", flush=True)
            except Exception as e:
                if "missing-or-spent" in str(e):
                    continue
                raise SystemExit(f"[release] REGISTER rejected: {str(e)[:200]}")
            break
        if reg_tid:
            break
    if not reg_tid:
        raise SystemExit("[release] no spendable matured OWNER coinbase found to fund the register")
    reg_rt = wait_confirm(reg_tid, "REGISTER")
    seed = change_coin(reg_rt)

    wire, _ = bridge_tx.build_lock(sgn, seed, cid_bundle, A_LOCK, salt(0x20001), salt(0x70001),
                                   OWNER, salt(0x1001), network_id=nid)
    lock_tid = rpc("sendrawtransaction", [wire, 0])
    print(f"[release] LOCK submitted tid={lock_tid[:16]} a_lock={A_LOCK} -> reserve", flush=True)
    lock_rt = wait_confirm(lock_tid, "LOCK")
    release_phase(row, cid_bundle)


def release_phase(row, cid_bundle):
    """Stages the release and waits for the op-4 leaf to appear on the active chain."""
    params = [
        OWNER_HEX,
        row["chain_id"],
        int(row["gross"]),
        row["dest"],
        row["nf"],
        row["proof_bytes"],
        row["vk_bytes"],
        row["param_words"],
        0,
    ]
    print(f"[release] staging RELEASE: gross={row['gross']} dest={row['dest'][:16]} nf={row['nf'][:16]} "
          f"proof={len(row['proof_bytes'])//2}B vk={len(row['vk_bytes'])//2}B", flush=True)
    st = rpc("stagerelease", params)
    if not st.get("staged"):
        raise SystemExit(f"[release] stage refused: {st!r}")
    print(f"[release] staged — waiting for this node to mine the release into a block (op_type=4 leaf)", flush=True)

    RELEASE_TIMEOUT = int(os.environ.get("RELEASE_TIMEOUT", "5400"))
    start_h = rpc("getblockcount", [])
    t0 = time.time(); blk_hash = None; scanned = start_h
    while time.time() - t0 < RELEASE_TIMEOUT:
        tip = rpc("getblockcount", [])
        while scanned < tip:
            scanned += 1
            bh = rpc("getblockhash", [scanned])
            try:
                m = rpc("getbridgemembership", [bh])
            except Exception:
                continue
            if any(l.get("op_type") == 4 for l in m.get("leaves", [])):
                blk_hash = bh
                print(f"[release] op-4 RELEASE leaf found in block {bh[:16]} (h={scanned})", flush=True)
                break
        if blk_hash:
            break
        time.sleep(20)
    if not blk_hash:
        raise SystemExit(f"[release] no op-4 release block mined within {RELEASE_TIMEOUT}s "
                         f"(this node may not have won a round, or the release was rejected at connect — check node logs)")

    m = rpc("getbridgemembership", [blk_hash])
    leaves = m.get("leaves", [])
    op4 = [l for l in leaves if l.get("op_type") == 4]
    h = m.get("height")
    on_chain = (rpc("getblockhash", [h]) == blk_hash)
    print(f"[release] membership(h={h}): leaves={len(leaves)} op4_release_leaf={bool(op4)} on_active_chain={on_chain}", flush=True)
    if not op4 or not on_chain:
        raise SystemExit("[release] release leaf not confirmed on the active chain — bridge-IN NOT recorded")
    print(f"[release] DONE: bridge-IN complete. released {row['gross']} gross to {row['dest'][:16]} "
          f"from chain {cid_bundle.hex()[:24]} (release block {blk_hash[:12]}, h={h}).", flush=True)


if __name__ == "__main__":
    main()
