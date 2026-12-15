#!/usr/bin/env python3
"""Differential check that a variant chain fixture shares a byte-identical prefix with the
baseline.

A variant of the 131-block chain (different tip transaction, extra outputs, extra blocks) must
not differ from the baseline before the point where it is meant to. Otherwise facts proved about
the shared part would describe two different chains. The candidate must share its first N blocks
with the baseline (headers, bodies, coinbase commitments) and block N must be the first that
differs.

usage: check_chain_fixture_prefix.py --baseline B.json --candidate C.json --diverges-at N
       check_chain_fixture_prefix.py --selftest
N = len(baseline) means a pure extension. Exit 0 = ok, 1 = violation, 2 = usage or smoke
fixture.
"""
import argparse
import json
import sys


def load(path):
    return json.load(open(path))


def check(base, cand, n):
    """Returns (violations, info) comparing candidate to baseline with divergence index n."""
    bad, info = [], []
    for name, f in (("baseline", base), ("candidate", cand)):
        if f.get("smoke") is not False:
            return [f"the {name} is not a real fixture (smoke != false): its work is FAKE"], []
    bh, ch = base["headers"], cand["headers"]
    bb, cb = base["bodies"], cand["bodies"]
    bc, cc = base["cb_commits"], cand["cb_commits"]
    if not (0 <= n <= len(bh)):
        return [f"--diverges-at {n} is outside 0..{len(bh)} (the baseline has {len(bh)} blocks)"], []
    if len(ch) < n:
        bad.append(f"the candidate has {len(ch)} blocks, fewer than the {n} it must share with the baseline")
        return bad, info
    for i, h in enumerate(ch):
        if h.get("height") != i:
            bad.append(f"candidate header {i} claims height {h.get('height')}")
            break
    for i in range(1, len(ch)):
        if ch[i].get("hash_prev") != ch[i - 1].get("id"):
            bad.append(f"candidate header {i} is not linked: its hash_prev is not header {i - 1}'s id")
            break
    if cand.get("tip_height") != len(ch) - 1:
        bad.append(f"candidate tip_height {cand.get('tip_height')} is not its last index {len(ch) - 1}")
    if len(cb) != len(bb) and n < len(bb):
        pass
    if len(cb) != len(ch):
        bad.append(f"the candidate has {len(ch)} headers but {len(cb)} bodies")
    for i in range(n):
        if ch[i] != bh[i]:
            diff = sorted(k for k in set(ch[i]) | set(bh[i]) if ch[i].get(k) != bh[i].get(k))
            bad.append(f"the shared prefix is NOT shared: header {i} differs from the baseline in {diff}")
            break
    for i in range(min(n, len(cb))):
        if cb[i] != bb[i]:
            bad.append(f"the shared prefix is NOT shared: body {i} differs from the baseline")
            break
    for i in range(min(max(n - 1, 0), len(cc), len(bc))):
        if cc[i] != bc[i]:
            bad.append(f"the shared prefix is NOT shared: the coinbase commitment of height {i + 1} differs from the baseline")
            break
    if n < len(bh):
        if len(ch) <= n:
            bad.append(f"the candidate has no block {n}, where it is declared to diverge")
        elif ch[n] == bh[n] and (len(cb) <= n or cb[n] == bb[n]):
            bad.append(f"the candidate does NOT diverge at {n}: block {n} is identical to the baseline's")
        else:
            diff = sorted(k for k in set(ch[n]) | set(bh[n]) if ch[n].get(k) != bh[n].get(k))
            info.append(f"block {n} differs in header fields {diff}; body "
                        f"{'differs' if len(cb) > n and cb[n] != bb[n] else 'identical'}")
    else:
        if len(ch) == len(bh):
            info.append("the candidate is the baseline: a pure extension of zero blocks")
        else:
            info.append(f"a pure EXTENSION: the whole baseline is shared, and the candidate adds {len(ch) - len(bh)} block(s)")
    return bad, info


def selftest():
    import copy

    def mk(n, tag="x"):
        hs = []
        for i in range(n):
            hs.append({"height": i, "id": f"id{i}{tag if i >= 3 else ''}", "hash_prev": "00" if i == 0 else None,
                       "n_nonce": i, "ring_root": f"r{i}"})
        for i in range(1, n):
            hs[i]["hash_prev"] = hs[i - 1]["id"]
        return {"smoke": False, "tip_height": n - 1, "headers": hs, "bodies": [f"body{i}" for i in range(n)],
                "cb_commits": [[i] for i in range(1, n)]}

    base = mk(6, "x")
    bad_count = 0

    def expect(name, cand, n, want, b=base):
        nonlocal bad_count
        v, _ = check(b, cand, n)
        if want is None:
            if v:
                print(f"selftest FAIL {name}: expected clean, got {v}")
                bad_count += 1
        elif not any(want in s for s in v):
            print(f"selftest FAIL {name}: wanted a violation containing '{want}', got {v}")
            bad_count += 1
        else:
            print(f"  ok   {name}")

    def relink(c):
        for i in range(1, len(c["headers"])):
            c["headers"][i]["hash_prev"] = c["headers"][i - 1]["id"]
        return c

    c = copy.deepcopy(base); c["headers"][5]["n_nonce"] = 99; c["headers"][5]["id"] = "new5"; c["bodies"][5] = "newbody"
    expect("a variant that diverges exactly at 5 is clean", c, 5, None)
    expect("a divergence declared too EARLY is caught", c, 3, "does NOT diverge at 3")
    expect("a divergence declared too LATE is caught", c, 6, "NOT shared")
    p = copy.deepcopy(c); p["headers"][2]["ring_root"] = "tampered"
    expect("a header field changed INSIDE the prefix is caught", p, 5, "header 2 differs")
    p = copy.deepcopy(c); p["bodies"][1] = "tampered"
    expect("a body changed inside the prefix is caught", p, 5, "body 1 differs")
    p = copy.deepcopy(c); p["cb_commits"][2] = [777]
    expect("a coinbase commitment changed inside the prefix is caught", p, 5, "coinbase commitment of height 3")
    p = copy.deepcopy(c); p["headers"][5]["hash_prev"] = "bogus"
    expect("a broken link is caught", p, 5, "is not linked")
    p = copy.deepcopy(c); p["headers"][4]["height"] = 9
    expect("a wrong height is caught", p, 5, "claims height")
    p = copy.deepcopy(c); p["tip_height"] = 3
    expect("a wrong tip_height is caught", p, 5, "tip_height")
    p = copy.deepcopy(c); p["bodies"].pop()
    expect("a missing body is caught", p, 5, "bodies")
    p = copy.deepcopy(c); p["smoke"] = True
    expect("a smoke candidate is refused", p, 5, "smoke")
    sb = copy.deepcopy(base); sb["smoke"] = True
    expect("a smoke baseline is refused", c, 5, "smoke", b=sb)
    expect("a candidate shorter than the shared prefix is caught", mk(3), 5, "fewer than")
    e = relink(copy.deepcopy(base))
    e["headers"] += [{"height": 6, "id": "id6", "hash_prev": base["headers"][5]["id"], "n_nonce": 6, "ring_root": "r6"}]
    e["bodies"] += ["body6"]; e["cb_commits"] += [[6]]; e["tip_height"] = 6
    expect("a pure extension is clean", e, 6, None)
    expect("an extension declared as a divergence inside the baseline is caught", e, 5, "does NOT diverge at 5")
    expect("a declaration beyond the baseline is refused", c, 9, "outside")
    expect("the baseline is a clean zero-block extension of itself", copy.deepcopy(base), len(base["headers"]), None)
    v, i = check(base, c, 5)
    if not any("block 5 differs in header fields" in s for s in i):
        print("selftest FAIL: the reviewer is not told which fields differ at the divergence"); bad_count += 1
    if bad_count:
        print(f"check_chain_fixture_prefix.py --selftest: {bad_count} case(s) FAILED")
        return 1
    print("check_chain_fixture_prefix.py --selftest: ok")
    return 0


def main():
    if sys.argv[1:] == ["--selftest"]:
        return selftest()
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--diverges-at", type=int, required=True)
    a = ap.parse_args()
    bad, info = check(load(a.baseline), load(a.candidate), a.diverges_at)
    for s in info:
        print("  ..   " + s)
    if not bad:
        print(f"==== chain fixture prefix: OK — the first {a.diverges_at} blocks are shared byte for byte ====")
        return 0
    for s in bad:
        print("  FAIL " + s)
    smoke = any("smoke" in s for s in bad)
    print(f"==== chain fixture prefix: {len(bad)} violation(s) ====")
    return 2 if smoke else 1


if __name__ == "__main__":
    sys.exit(main())
