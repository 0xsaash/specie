#!/usr/bin/env python3
"""Classify every owed gate by the route that would discharge it, and pin the counts.

The gate ledger says how many gates are still owed, not what kind of work each needs. This reads
the ledger's residual lists, the extracted gate bodies and ColBuilder's column definitions, assigns
each owed gate exactly one route, and compares the per-route counts against PINNED. It is a lint: a
drift in any class fails, so a change that moves gates between routes has to update the pins.

A class describes a gate's shape, not a promise that the route closes. `reachable-today` is the only
class that claims a working route and should be empty.
The column reader walks declarations: ColBuilder writes a pointwise column on one line and a
recurrence over several, so a one-line regex would miss every latch column.

Usage: owed_classify.py [--update-pins] [--explain]
"""
import argparse
import collections
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")

PINNED = {
}
PINNED_TOTAL = 0


def read(p):
    if not os.path.isabs(p):
        p = os.path.join(D, p)
    with open(p, encoding="utf-8") as f:
        return f.read()


COMPLETENESS_DISCHARGED = ("residual_opdigest_gates", "residual_bridge_opdigest_gates", "residual_auth_seam", "residual_state_rail_mux", "residual_slastout", "residual_op_structure", "residual_block_load", "residual_acb_bind_gates", "residual_amount_gates", "residual_cap_gates", "residual_head_counts", "residual_expiry", "residual_emission_cmp", "residual_sec_div", "residual_batch_msg_gates", "residual_emission_gates", "residual_cons_gates", "residual_fee_ceiling", "residual_fee_ceiling_unlifted", "residual_floor_cmp", "residual_floor_gates", "residual_lock_floor_cmp", "residual_lock_floor_gates", "residual_acb_cmp", "residual_bridge_welds")


def owed_by_field(carried=False):
    """Map each residual_* ledger list to its gate names, parsed by walking declarations."""
    cur, body, per = None, [], {}
    for l in read("Machines/GateLedger.lean").splitlines(keepends=True):
        m = re.match(r"^def (residual_\w+) : List Gate :=", l)
        if m:
            if cur:
                per[cur] = re.findall(r"Specie\.[A-Za-z0-9_.]+", "".join(body))
            cur, body = m.group(1), []
            continue
        if cur is not None:
            if re.match(r"^(def|theorem|/--|structure|end|@)", l):
                per[cur] = re.findall(r"Specie\.[A-Za-z0-9_.]+", "".join(body))
                cur, body = None, []
            else:
                body.append(l)
    if cur:
        per[cur] = re.findall(r"Specie\.[A-Za-z0-9_.]+", "".join(body))
    if carried:
        for f in COMPLETENESS_DISCHARGED:
            per.pop(f, None)
        txt = read("Machines/GateLedger.lean")
        for m in re.finditer(r"def completeness_extra_(\w+) : List Gate :=\s*\[(.*?)\]", txt, re.S):
            gone = set(re.findall(r"Specie\.[A-Za-z0-9_.]+", m.group(2)))
            key = "residual_" + m.group(1)
            if key in per:
                per[key] = [g for g in per[key] if g not in gone]
    return per


GATE_SIG = re.compile(r"^def ([A-Za-z_][A-Za-z0-9_']*) "
                      r"\(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$", re.M)


def gate_bodies(air=None):
    out = {}
    for dp, _, fns in os.walk(D):
        for fn in sorted(fns):
            if not fn.endswith(".lean"):
                continue
            s = read(os.path.join(dp, fn))
            if air is not None:
                owner = re.match(r"-- AUTO-GENERATED from (\w+)::eval\b", s)
                if owner is None and re.search(r"^def (?:o?gc)\d+ \(l n lp np pub_ : Row\)", s, re.M):
                    raise ValueError(f"{fn}: positional gates have no AIR provenance")
                if owner is None or owner[1] != air:
                    continue
            marks = [(m.start(), m.group(1)) for m in re.finditer(r"^namespace (\S+)", s, re.M)]
            for m in GATE_SIG.finditer(s):
                ns = ""
                for pos, name in marks:
                    if pos < m.start():
                        ns = name
                    else:
                        break
                if ns:
                    out["%s.%s" % (ns, m.group(1))] = m.group(2).strip()
    return out


ALIAS = re.compile(r"^def ([A-Za-z_][A-Za-z0-9_]*) : Gate := (\S+)$", re.M)


def aliases():
    out = {}
    for dp, _, fns in os.walk(D):
        for fn in sorted(fns):
            if not fn.endswith(".lean"):
                continue
            s = read(os.path.join(dp, fn))
            marks = [(m.start(), m.group(1)) for m in re.finditer(r"^namespace (\S+)", s, re.M)]
            for m in ALIAS.finditer(s):
                ns = ""
                for pos, name in marks:
                    if pos < m.start():
                        ns = name
                    else:
                        break
                if ns:
                    out["%s.%s" % (ns, m.group(1))] = m.group(2)
    return out


def col_defs():
    start = re.compile(r"^def c(\d+) \(free pp : Nat → Row\) \(pub : Row\)")
    stop = re.compile(r"^(def|theorem|end|/--|structure|@|set_option|namespace|import)")
    out, cur, buf = {}, None, []
    for l in read("Machines/ColBuilder.lean").splitlines():
        m = start.match(l)
        if m:
            if cur is not None:
                out[cur] = "\n".join(buf)
            cur, buf = int(m.group(1)), [l]
            continue
        if cur is not None:
            if stop.match(l):
                out[cur] = "\n".join(buf)
                cur, buf = None, []
            else:
                buf.append(l)
    if cur is not None:
        out[cur] = "\n".join(buf)
    return out


def disj_pairs():
    m = re.search(r"^def ppDisjPairs : List \(Nat × Nat\) := \[(.*?)\]$", read("Machines/ColBuilder.lean"), re.M)
    assert m, "ppDisjPairs not found in Machines/ColBuilder.lean"
    return {(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", m.group(1))}


PP_RESIDUE = {0: 0, 1: 1, 40: 2, 33: 2, 41: 3, 42: 4, 35: 18}
PP_GE = {2: 2}

GATE_DIFF = re.compile(r"^\((.*) \* \(\(l (\d+)\) - \(l (\d+)\)\)\)$")
GATE_WELD = re.compile(r"^\(LAST \* \(\(l (\d+)\) - \(pub_ (\d+)\)\)\)$")
GATE_LASTEQ = re.compile(r"^\(LAST \* \(\(l (\d+)\) - \(l (\d+)\)\)\)$")
GATE_TRANS_HOLD = re.compile(r"^\(TRANS \* \(\(\(1\) - \((?:lp|l|np) \d+\)\) \* "
                             r"\(\(n (\d+)\) - \(l (\d+)\)\)\)\)$")
GATE_STEP = re.compile(r"^\((.*) \* \(\(n (\d+)\) - \(l (\d+)\)\)\)$")
CDEF_FP = re.compile(r"^fun r => \(\(\(free r (\d+)\)\) \* \(\(pp r (\d+)\)\)\) \* "
                     r"\(\(c(\d+) free pp pub r\)\)$")
DDEF_PP = re.compile(r"^fun r => \(\(\(pp r (\d+)\)\)\) \* \((.*)\)$")


def kind_of_col(cd, c):
    d = cd.get(c)
    if d is None:
        return "free"
    if "| r+1 =>" in d or "| r + 1 =>" in d:
        return "rec"
    return "pt"


def pointwise_body(cd, c):
    d = cd.get(c)
    if d is None or "| r+1 =>" in d or "| r + 1 =>" in d:
        return ""
    return d.split(":= ", 1)[1].strip() if ":= " in d else ""


def disjoint(x, y, pairs):
    if (x, y) in pairs or (y, x) in pairs:
        return True
    if x in PP_RESIDUE and y in PP_RESIDUE:
        return PP_RESIDUE[x] != PP_RESIDUE[y]
    if x in PP_GE and y in PP_RESIDUE:
        return PP_RESIDUE[y] < PP_GE[x]
    if y in PP_GE and x in PP_RESIDUE:
        return PP_RESIDUE[x] < PP_GE[y]
    return False


WELD_WHOLE = re.compile(r"^\((?:.* \* )?\(\(l (\d+)\) - \(pub_ (\d+)\)\)\)$")
WELD_WHOLE_R = re.compile(r"^\((?:.* \* )?\(\(pub_ (\d+)\) - \(l (\d+)\)\)\)$")
DIFF_NEXT = re.compile(r"\(n (\d+)\) - \(l (\d+)\)")
DIFF_NEXT_R = re.compile(r"\(l (\d+)\) - \(n (\d+)\)")
DIFF_COL = re.compile(r"\(l (\d+)\) - \(l (\d+)\)")
DIFF_CONST = re.compile(r"\(l (\d+)\) - \((\d+)\)")
BIT_W1 = re.compile(r"\(\(l \d+\) \* \(1\)\)")
BIT_W2 = re.compile(r"\(\(l \d+\) \* \(2\)\)")
BOOL_SELF = re.compile(r"^\(\(l (\d+)\) \* \(\(1\) - \(l (\d+)\)\)\)$")


def _col_route(cd, pairs, C, Dc):
    k = kind_of_col(cd, C)
    if k == "free":
        return "free-assignment-condition"
    if k == "rec":
        return "latch-equals-column"
    cm = CDEF_FP.match(pointwise_body(cd, C))
    if cm:
        _E, A2, inner = (int(x) for x in cm.groups())
        if inner != Dc:
            return "definition-chain"
        dm = DDEF_PP.match(pointwise_body(cd, Dc))
        if dm and disjoint(A2, int(dm.group(1)), pairs):
            return "reachable-today"
        return "guard-not-disjoint"
    return "same-row-diff-pointwise-cC"


def classify(body, cd, pairs):
    if not body:
        return "no-extracted-body"

    if "pub_" in body:
        m = WELD_WHOLE.match(body) or WELD_WHOLE_R.match(body)
        if m:
            c = int(m.group(1) if m.re is WELD_WHOLE else m.group(2))
            k = kind_of_col(cd, c)
            if k == "rec":
                return "weld-latch-reaches-pub"
            if k == "free":
                return "weld-free-column"
            return "weld-pointwise-column"
        return "pub-in-a-compound-expression"

    if re.search(r"\(n \d+\)", body):
        m = DIFF_NEXT.search(body) or DIFF_NEXT_R.search(body)
        if not m:
            return "transition-compound"
        nxt = int(m.group(1) if m.re is DIFF_NEXT else m.group(2))
        guard = body[:m.start()]
        negated = "(1) - " in guard
        if kind_of_col(cd, nxt) == "rec":
            return "hold-when-not-selected" if negated else "step-relation-latch"
        return "hold-when-not-selected" if negated else "step-relation"

    m = DIFF_COL.search(body)
    if m:
        return _col_route(cd, pairs, int(m.group(1)), int(m.group(2)))

    m = DIFF_CONST.search(body)
    if m:
        c, k = int(m.group(1)), int(m.group(2))
        twice = len(re.findall(r"\(l %d\)" % c, body)) > 1
        if twice and k == 1:
            return "booleanity-guarded"
        return "pin-to-constant-%s" % kind_of_col(cd, c)

    if BIT_W1.search(body) and BIT_W2.search(body):
        return "bit-decomposition"

    m = BOOL_SELF.match(body)
    if m and m.group(1) == m.group(2):
        return "booleanity"
    if re.fullmatch(r"\(\((?:lp|l|np) \d+\) \* \((?:lp|l|np) \d+\)\)", body):
        return "selector-exclusivity"
    if re.search(r"\(1\) - \(l \d+\)", body) or re.search(r"\(l \d+\) \* \(\(1\) - ", body):
        return "mux-identity"
    cols = {int(x) for x in re.findall(r"\(l (\d+)\)", body)}
    if cols and all(kind_of_col(cd, c) == "pt" for c in cols):
        return "identity-among-defined-columns"
    if cols and all(kind_of_col(cd, c) == "free" for c in cols):
        return "identity-among-free-columns"
    return "mixed-column-identity"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--update-pins", action="store_true",
                    help="rewrite PINNED in this file from the current corpus")
    ap.add_argument("--explain", action="store_true",
                    help="print a sample gate body per route, to check each route's description")
    a = ap.parse_args()

    per, bodies, cd, pairs = owed_by_field(carried=True), gate_bodies(), col_defs(), disj_pairs()
    al = aliases()
    owed = sorted({g for v in per.values() for g in v})
    field_of = {g: k for k, v in per.items() for g in v}

    resolved = [al.get(g, g) for g in owed]
    if len(set(resolved)) != len(owed):
        dup = sorted({d for d in resolved if resolved.count(d) > 1})
        print("OWED COUNT DOUBLE-COUNTS %d gate(s) reachable under two names: %s"
              % (len(dup), ", ".join(dup[:6])))
        return 1

    routes = collections.Counter()
    members = collections.defaultdict(list)
    for g in owed:
        name = re.sub(r"^Specie\.Extracted\.", "", g)
        r = classify(bodies.get(al.get(g, g), ""), cd, pairs)
        routes[r] += 1
        members[r].append((field_of[g], name))

    print("%d owed gates over %d fields, classified into %d routes\n"
          % (len(owed), sum(1 for v in per.values() if v), len(routes)))
    for r, n in routes.most_common():
        fields = collections.Counter(f for f, _ in members[r])
        print("  %4d  %-28s  %s" % (n, r, ", ".join("%s x%d" % (f.replace("residual_", ""), k)
                                                    for f, k in fields.most_common(4))))

    if a.explain:
        print()
        for r, n in routes.most_common():
            fields = collections.Counter(f for f, _ in members[r])
            print("=== %s  (%d over %d field(s))" % (r, n, len(fields)))
            print("    %s" % ", ".join("%s x%d" % (f.replace("residual_", ""), k)
                                       for f, k in fields.most_common()))
            for f, name in members[r][:2]:
                g = next(x for x in owed if re.sub(r"^Specie\.Extracted\.", "", x) == name)
                b = bodies.get(al.get(g, g), "")
                tgt = al.get(g)
                print("    %-30s %s" % (name, ("[alias of %s] " % tgt) if tgt else ""))
                print("      %s" % (b if len(b) <= 150 else b[:147] + "..."))
            print()
        return 0

    if a.update_pins:
        src = open(__file__, encoding="utf-8").read()
        new = "PINNED = {\n" + "".join('    "%s": %d,\n' % (k, v) for k, v in sorted(routes.items()))
        new += "}\nPINNED_TOTAL = %d" % len(owed)
        src = re.sub(r"^PINNED = \{\}\nPINNED_TOTAL = None$|^PINNED = \{.*?\}\nPINNED_TOTAL = \d+$",
                     new, src, count=1, flags=re.S | re.M)
        open(__file__, "w", encoding="utf-8").write(src)
        print("\npins updated: %d routes, total %d" % (len(routes), len(owed)))
        return 0

    if PINNED_TOTAL is None:
        print("\nNO PINS -- run with --update-pins once, then commit this file")
        return 1

    bad = []
    for r in sorted(set(PINNED) | set(routes)):
        want, got = PINNED.get(r, 0), routes.get(r, 0)
        if want != got:
            bad.append("  %-28s pinned %4d, found %4d" % (r, want, got))
    if PINNED_TOTAL != len(owed):
        bad.append("  %-28s pinned %4d, found %4d" % ("TOTAL", PINNED_TOTAL, len(owed)))
    if routes.get("reachable-today"):
        bad.append("  %-28s %d gate(s) match a route that already works -- regenerate FurtherSat"
                   % ("reachable-today", routes["reachable-today"]))
    if bad:
        print("\nOWED CLASSIFICATION DRIFTED:")
        print("\n".join(bad))
        print("\nIf the change is intended, rerun with --update-pins and say in the commit what moved.")
        return 1
    print("\nOK: every route matches its pin, and no owed gate is reachable by an existing route.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
