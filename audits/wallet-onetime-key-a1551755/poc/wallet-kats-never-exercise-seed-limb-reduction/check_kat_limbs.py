#!/usr/bin/env python3
"""Static check: do the pinned wallet KAT BIP39 seeds exercise fld()'s mod-p reduction?

Usage: python3 -I check_kat_limbs.py <path/to/conformance/wallet_kats.json>

Walks every "bip39_seed_hex" in wallet_kats.json, splits each 64-byte seed into 16 LE32 limbs and
reports how many limbs are >= p (where `mod p` changes the value) and how many are >= 2p (where a
single conditional subtraction would still differ from `mod p`). It then compares three plausible
ingestion variants on the pinned seeds versus random seeds. This is a model of fld(), not the
shipped C++; it shows only what the vectors can and cannot distinguish.
"""
import json, os, sys

P = 0x7F000001

def limbs(b):
    return [int.from_bytes(b[4 * i:4 * i + 4], "little") for i in range(len(b) // 4)]

def fld_mod(x):  return x % P                       # spec Def. fieldser, C++ and Rust today
def fld_csub(x): return x - P if x >= P else x       # single conditional subtract
def fld_mask(x): return x & 0x7FFFFFFF               # 31-bit mask

def seeds(o, out):
    if isinstance(o, dict):
        for k, v in o.items():
            if k == "bip39_seed_hex" and isinstance(v, str):
                out.append(bytes.fromhex(v))
            else:
                seeds(v, out)
    elif isinstance(o, list):
        for v in o:
            seeds(v, out)
    return out

def main():
    kats = json.load(open(sys.argv[1]))
    pinned = seeds(kats, [])
    print(f"pinned bip39 seeds: {len(pinned)} (distinct: {len(set(pinned))})")
    for s in sorted(set(pinned)):
        ls = limbs(s)
        print(f"  seed {s.hex()[:16]}...: limbs>=p: {sum(x >= P for x in ls)}/16, limbs>=2p: {sum(x >= 2 * P for x in ls)}/16")
        for name, f in (("csub", fld_csub), ("mask", fld_mask)):
            same = all(f(x) == fld_mod(x) for x in ls)
            print(f"    variant {name} indistinguishable from mod p on this seed: {same}")
    n, diff_csub, diff_mask = 100000, 0, 0
    for _ in range(n):
        ls = limbs(os.urandom(64))
        diff_csub += any(fld_csub(x) != fld_mod(x) for x in ls)
        diff_mask += any(fld_mask(x) != fld_mod(x) for x in ls)
    print(f"random seeds where variant differs from mod p: csub {diff_csub / n:.4f}, mask {diff_mask / n:.4f}")

if __name__ == "__main__":
    main()
