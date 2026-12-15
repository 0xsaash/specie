#!/usr/bin/env python3
"""Diff the Lean harness's field dump against production's decoded transaction fields.

The transaction digest `dig` deliberately ignores several fields: each input's and output's slot,
the last output's amount (it contributes `h2(owner, salt)`; the change amount floats), and a v3's
`params` (only the derived `chain_id` is folded). An error in any of those leaves the digest and
the vector passing, so the digest is a weak oracle. This script compares the fields directly,
field by field, against `tx_wire::deserialize`'s output, including `fee_max` and `expiry_height`.
Signatures are out of scope: the Lean transactions are built at `Sig := Unit`, so they are erased.
The Lean side emits the lines by walking the `Tx` values it built, so the compared structure is
the one the digest was computed over.

Usage:  check_fields.py <lean-run-log> [tx_fields.json]
"""
import json
import pathlib
import re
import sys


def limbs(text):
    return [int(x) for x in text.strip().lstrip("[").rstrip("]").split(",") if x.strip() != ""]


def main():
    if len(sys.argv) < 2:
        print("usage: check_fields.py <lean-run-log> [tx_fields.json]", file=sys.stderr)
        return 2
    log = pathlib.Path(sys.argv[1]).read_text()
    here = pathlib.Path(__file__).resolve().parent
    fields = json.loads(pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else here / "tx_fields.json").read_text())
    prod = {v["name"]: v for v in fields["vectors"]}

    seen = {}
    for line in log.splitlines():
        if not line.startswith("FIELD "):
            continue
        body = line[len("FIELD "):]
        m = re.match(r"tx (\S+) version (\d+) n_in (\d+) n_out (\d+) feeMax (-?\d+) expiry (-?\d+)$", body)
        if m:
            seen.setdefault(m.group(1), {"inputs": {}, "outputs": {}})
            seen[m.group(1)]["hdr"] = (int(m.group(2)), int(m.group(3)), int(m.group(4)))
            seen[m.group(1)]["fee_max"] = int(m.group(5))
            seen[m.group(1)]["expiry_height"] = int(m.group(6))
            continue
        m = re.match(r"(in|out) (\S+) (\d+) amount (-?\d+) slot (-?\d+) owner (\[[^\]]*\]) salt (\[[^\]]*\])$", body)
        if m:
            kind, nm, k = m.group(1), m.group(2), int(m.group(3))
            seen.setdefault(nm, {"inputs": {}, "outputs": {}})
            seen[nm]["inputs" if kind == "in" else "outputs"][k] = {
                "amount": int(m.group(4)), "idx": int(m.group(5)),
                "owner": limbs(m.group(6)), "salt": limbs(m.group(7))}
            continue
        m = re.match(r"lock (\S+) aLock (-?\d+) mintSelector (-?\d+) chainId (\[[^\]]*\]) dest (\[[^\]]*\]) "
                     r"nonce (\[[^\]]*\]) mintCommitment (\[[^\]]*\])$", body)
        if m:
            seen.setdefault(m.group(1), {"inputs": {}, "outputs": {}})
            seen[m.group(1)]["lock"] = {
                "a_lock": int(m.group(2)), "mint_selector": int(m.group(3)), "chain_id": limbs(m.group(4)),
                "dest": limbs(m.group(5)), "nonce": limbs(m.group(6)),
                "mint_commitment": limbs(m.group(7))}
            continue
        m = re.match(r"reg (\S+) chainId (\[[^\]]*\]) pw (.+)$", body)
        if m:
            pw = [limbs(x) for x in re.findall(r"\[[^\]]*\]", m.group(3))]
            seen.setdefault(m.group(1), {"inputs": {}, "outputs": {}})
            seen[m.group(1)]["reg"] = {"chain_id": limbs(m.group(2)), "param_words": pw}
            continue
        print("UNPARSED FIELD line: " + body[:120], file=sys.stderr)
        return 2

    bad = 0
    checked = 0

    def cmp(label, got, want):
        nonlocal bad, checked
        checked += 1
        if got != want:
            bad += 1
            print("  FAIL {}\n       lean {}\n       prod {}".format(label, got, want))

    if set(seen) != set(prod):
        print("  FAIL vector set: lean {} vs production {}".format(sorted(seen), sorted(prod)))
        return 1

    for name in sorted(prod):
        p, l = prod[name], seen[name]
        cmp(name + " header (version, n_in, n_out)",
            list(l["hdr"]), [p["version"], len(p["inputs"]), len(p["outputs"])])
        cmp(name + " fee_max", l["fee_max"], p["fee_max"])
        cmp(name + " expiry_height", l["expiry_height"], p["expiry_height"])
        for k, pi in enumerate(p["inputs"]):
            li = l["inputs"].get(k)
            if li is None:
                bad += 1; print("  FAIL {} input {} missing from the Lean dump".format(name, k)); continue
            cmp("{} in{} amount".format(name, k), li["amount"], pi["amount"])
            cmp("{} in{} slot".format(name, k), li["idx"], pi["idx"])
            cmp("{} in{} owner".format(name, k), li["owner"], pi["owner"])
            cmp("{} in{} salt".format(name, k), li["salt"], pi["salt"])
        for k, po in enumerate(p["outputs"]):
            lo = l["outputs"].get(k)
            if lo is None:
                bad += 1; print("  FAIL {} output {} missing from the Lean dump".format(name, k)); continue
            cmp("{} out{} amount".format(name, k), lo["amount"], po["amount"])
            cmp("{} out{} slot".format(name, k), lo["idx"], po["idx"])
            cmp("{} out{} owner".format(name, k), lo["owner"], po["owner"])
            cmp("{} out{} salt".format(name, k), lo["salt"], po["salt"])
        if p["lock"] is not None:
            ll, pl = l.get("lock"), p["lock"]
            if ll is None:
                bad += 1; print("  FAIL {} lock fields missing from the Lean dump".format(name))
            else:
                for f in ("a_lock", "mint_selector", "chain_id", "dest", "nonce", "mint_commitment"):
                    cmp("{} lock.{}".format(name, f), ll[f], pl[f])
        elif "lock" in l:
            bad += 1; print("  FAIL {} has lock fields in Lean but not in production".format(name))
        if p["reg"] is not None:
            lr, pr = l.get("reg"), p["reg"]
            if lr is None:
                bad += 1; print("  FAIL {} reg fields missing from the Lean dump".format(name))
            else:
                cmp("{} reg.chain_id".format(name), lr["chain_id"], pr["chain_id"])
                cmp("{} reg.param_words".format(name), lr["param_words"], pr["param_words"])
        elif "reg" in l:
            bad += 1; print("  FAIL {} has reg fields in Lean but not in production".format(name))

    print()
    if bad == 0:
        print("==== decoded fields: {} comparisons, ALL AGREE with production decoding "
              "(includes fee_max/expiry, and the slots, the last output's amount and the v3 params "
              "that dig does not read; signatures are erased and out of scope) ====".format(checked))
        return 0
    print("==== decoded fields: {} of {} comparisons FAILED ====".format(bad, checked))
    return 1


if __name__ == "__main__":
    sys.exit(main())
