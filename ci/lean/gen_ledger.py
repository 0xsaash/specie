#!/usr/bin/env python3
"""Generator for formal/Specie/Machines/GateLedger.lean: every `SatAllModP` field of `ModPremises`,
assembled.

Each of the 47 gate-list fields is `forall g in list, SatModP t g`, so it is proved entry by entry:
each gate is either a theorem from a module that discharged it, or an entry of a residual
hypothesis naming what is still owed for that field.
This does not prove the residual; it makes the residual explicit, small and per-field, so it
reaches the top-level statement instead of being hidden in the premise bundle.
Argument lists are read from each discharged theorem's own signature, because the modules take
different bundles (AnchorsZero, BitsBool, GuardsBool+PubWelds, Built+HoldGuards, Built+Env).
"""
import os
import re
import glob
import sys
import collections

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/GateLedger.lean")

DIGEST_SPLIT = ["opdigest_gates", "bridge_opdigest_gates", "auth_seam", "state_rail_mux", "slastout", "op_structure", "block_load", "acb_bind_gates", "amount_gates", "cap_gates", "head_counts", "expiry", "emission_cmp", "sec_div", "batch_msg_gates", "emission_gates", "cons_gates", "fee_ceiling", "fee_ceiling_unlifted", "floor_cmp", "floor_gates", "lock_floor_cmp", "lock_floor_gates", "acb_cmp", "bridge_welds", "release_gross_gates", "release_fee_range_gates", "release_pricing_gates", "bridge_suffix_gates"]
PARTIAL_SPLIT = {
    "state_rail": ["Specie.Extracted.StateRail.ogc%d" % k for k in [180, 183] + list(range(48, 60)) + list(range(168, 180)) + list(range(240, 252))],
    "fee_deriv_gates": ["Specie.Extracted.FeeDeriv.ogc%d" % k for k in range(7)],
    "auth_path_gates": ["Specie.Extracted.AuthPath.ogc%d" % k for k in [26, 39, 40, 41, 42, 43]],
}
MODULE_NS = {
    "AnchorSat": "Specie.Machines.AnchorSat",
    "BitSat": "Specie.Machines.BitSat",
    "PubWeldSat": "Specie.Machines.PubWeldSat",
    "HoldSat": "Specie.Machines.HoldSat",
    "FurtherSat": "Specie.Machines.FurtherSat",
    "SelDataSat": "Specie.Machines.SelDataSat",
    "PlaceSat": "Specie.Machines.PlaceSat",
    "TxGateSat": "Specie.Machines.TxGateSat",
    "TxLatchSat": "Specie.Machines.TxLatchSat",
    "ZeroSat": "Specie.Machines.ZeroSat",
    "LoadSat": "Specie.Machines.LoadSat",
    "ShapeSat": "Specie.Machines.ShapeSat",
    "IdentSat": "Specie.Machines.IdentSat",
}
ARGMAP = [
    ("AnchorsZero", "A"),
    ("BitsBool", "Bi"),
    ("GuardsBool", "GB"),
    ("PubWelds", "W"),
    ("BuiltF fr t", "Bu"),
    ("HoldGuards", "HG"),
    ("SelRec fr t", "SR"),
    ("Env fr t.pp", "E"),
    ("WrapQuiet", "WQ"),
]


def discharged_theorems():
    """Map each gate id to its Lean namespace, theorem name and bundle arguments."""
    out = {}
    for f in sorted(glob.glob(os.path.join(D, "**", "*.lean"), recursive=True)):
        base = os.path.basename(f)[:-5]
        if base.startswith("DefBridge") and base != "DefBridgeProbe":
            ns = "Specie.Machines.DefBridge"
        elif base in MODULE_NS:
            ns = MODULE_NS[base]
        else:
            continue
        lines = open(f).read().splitlines()
        for i, l in enumerate(lines):
            m = re.match(r"^theorem (sat_[A-Za-z0-9_]+) (.*)$", l)
            if not m:
                continue
            name, rest = m.group(1), m.group(2)
            blob = rest
            j = i + 1
            while ":=" not in blob and "SatModP" not in blob and j < i + 5 and j < len(lines):
                blob += " " + lines[j].strip(); j += 1
            if "SatModP" not in blob:
                blob += " " + " ".join(lines[i + 1:i + 3])
            gm = re.search(r"SatModP t (Specie\.Extracted\.[A-Za-z0-9_]+\.o?gc\d+)", blob)
            if not gm:
                continue
            sig = blob.split("SatModP")[0]
            args = [v for key, v in ARGMAP if key in sig]
            out.setdefault(gm.group(1), (ns, name, args))
    return out


def file_namespace():
    """Map each Lean file to the namespace in which its bare gate names live."""
    out = {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        for l in open(f).read().splitlines():
            m = re.match(r"^namespace (Specie\.[A-Za-z0-9_.]+)$", l)
            if m:
                out.setdefault(os.path.basename(f), m.group(1))
                break
    return out


def list_defs():
    file_defs, ns_file = {}, {}
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        lines = open(f).read().splitlines(); dd = {}
        for i, l in enumerate(lines):
            if l.startswith("namespace "):
                ns_file.setdefault(l.split()[1], os.path.basename(f))
            m = re.match(r"^def ([A-Za-z_][A-Za-z_0-9'_]*)\s*:\s*List Gate\s*:=\s*(.*)$", l)
            if m:
                body = m.group(2); j = i + 1
                while body.count("[") > body.count("]") and j < len(lines):
                    body += " " + lines[j].strip(); j += 1
                dd[m.group(1)] = body.strip()
        if dd:
            file_defs[os.path.basename(f)] = dd
    return file_defs, ns_file


def expand(file_defs, fname, body, seen=0):
    """Expand a gate-list definition into ordered gate ids and the defs used."""
    gates, used = [], []
    if seen > 8:
        return gates, used
    parts, d, cur, i = [], 0, "", 0
    while i < len(body):
        ch = body[i]
        if ch in "[(": d += 1
        elif ch in "])": d -= 1
        if d == 0 and body[i:i + 2] == "++":
            parts.append(cur); cur = ""; i += 2; continue
        cur += ch; i += 1
    parts.append(cur)
    for p in parts:
        p = p.strip()
        if p.startswith("["):
            for tok in p[1:-1].split(","):
                tok = tok.strip()
                if not tok:
                    continue
                if "." not in tok:
                    tok = FILE_NS.get(fname, "") + "." + tok if FILE_NS.get(fname) else tok
                gates.append(tok)
        elif re.match(r"^[A-Za-z_][A-Za-z_0-9'_]*$", p):
            used.append(p)
            sub, su = expand(file_defs, fname, file_defs[fname][p], seen + 1)
            gates += sub; used += su
    return gates, used


def modpremises_fields(file_defs, ns_file):
    src = open(os.path.join(D, "Machines/AuthorizationModP.lean")).read().splitlines()
    n = next(i for i, l in enumerate(src) if l.startswith("structure ModPremises"))
    k, out = n + 1, []
    while k < len(src):
        l = src[k]
        if l.startswith(("structure ", "def ", "theorem ", "end ")): break
        m = re.match(r"^  ([A-Za-z_][A-Za-z_0-9]*) : (.*)$", l)
        if m:
            name, rest = m.group(1), m.group(2); j = k + 1
            while (j < len(src) and src[j].startswith(" ")
                   and not re.match(r"^  [A-Za-z_][A-Za-z_0-9]* :", src[j])
                   and not src[j].strip().startswith("/--")):
                rest += " " + src[j].strip(); j += 1
            rest = rest.strip()
            if rest.startswith("SatAllModP"):
                arg = re.match(r"^SatAllModP t (.+)$", rest).group(1).strip()
                if arg.startswith("["):
                    gates, used = expand(file_defs, "AuthorizationModP.lean", arg)
                    out.append((name, arg, gates, [], "AuthorizationModP.lean"))
                else:
                    ns, _, dn = arg.rpartition(".")
                    fn = ns_file.get(ns) or ns_file.get("Specie." + ns) or "AuthorizationModP.lean"
                    if dn not in file_defs.get(fn, {}):
                        continue
                    gates, used = expand(file_defs, fn, file_defs[fn][dn])
                    if "." in arg:
                        pre = arg.rsplit(".", 1)[0] + "."
                        qarg = arg
                    else:
                        pre = (FILE_NS.get(fn, "") + ".") if FILE_NS.get(fn) else ""
                        qarg = pre + arg
                    seen_u, uu = set(), []
                    for u in [dn] + used:
                        if u not in seen_u:
                            seen_u.add(u); uu.append(pre + u)
                    out.append((name, qarg, gates, uu, fn))
            k = j; continue
        k += 1
    return out


HEADER = '''-- THE GATE LEDGER: every `SatAllModP` field of `ModPremises`, assembled.  GENERATED by
-- ci/lean/gen_ledger.py -- do not edit.
--
-- Each field is `forall g in list, SatModP t g`, so it is proved entry by entry: each gate is either a
-- theorem from a module that discharged it, or an entry of that field's residual hypothesis. The point is
-- the residual -- explicit, per-field, and reaching the top-level statement instead of being spread across
-- the premise bundle. A declared obligation that reaches the verdict.
--
-- THIS DOES NOT PROVE THE RESIDUAL. `Residuals` is a hypothesis. What it buys is that the remaining gate
-- work is now a closed list rather than an open question, and that the %%DISCHARGED%% discharged gates are actually
-- consumed rather than merely existing beside the premise bundle.
import Specie.Machines.AnchorSat
import Specie.Machines.BitSat
import Specie.Machines.PubWeldSat
import Specie.Machines.HoldSat
import Specie.Machines.FurtherSat
import Specie.Machines.SelDataSat
import Specie.Machines.PlaceSat
import Specie.Machines.TxGateSat
import Specie.Machines.TxLatchSat
import Specie.Machines.ZeroSat
import Specie.Machines.LoadSat
import Specie.Machines.ShapeSat
import Specie.Machines.IdentSat
import Specie.Machines.DefBridge
%%CHUNKS%%%%LIFTS%%
set_option linter.unusedVariables false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

namespace Specie.Machines.GateLedger

open Specie.Trace Specie.Lift

variable {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row}

/-- the construction's obligations, as the discharged modules state them. Parameterised on the FREE
    ASSIGNMENT, because that is the form `Specie.Machines.ConstructProbe.traceOfFree` satisfies by `rfl`. -/
structure Discharged (fr : Nat → Specie.Machines.ColBuilder.Row) (t : Trace) : Prop where
  anchors : Specie.Machines.AnchorSat.AnchorsZero t
  bits : Specie.Machines.BitSat.BitsBool t
  guards : Specie.Machines.PubWeldSat.GuardsBool t
  welds : Specie.Machines.PubWeldSat.PubWelds t
  built : Specie.Machines.DefBridge.BuiltF fr t
  env : Specie.Machines.ColBuilder.Env fr t.pp
  wrapQuiet : Specie.Machines.DefBridge.WrapQuiet t
  holdGuards : Specie.Machines.HoldSat.HoldGuards t
  selRec : Specie.Machines.SelDataSat.SelRec fr t

'''


FILE_NS = {}


def gate_aliases():
    """Map each alias gate to the extracted gate it is defined as."""
    out = {}
    pat = re.compile(r"^def ([A-Za-z_][A-Za-z_0-9'_]*) : Gate := (Specie\.Extracted\.[A-Za-z0-9_]+\.o?gc\d+)\s*$")
    for f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
        ns = None
        for l in open(f).read().splitlines():
            if l.startswith("namespace "):
                ns = l.split()[1]
            m = pat.match(l)
            if m and ns:
                out[ns + "." + m.group(1)] = m.group(2)
    return out


def main():
    global FILE_NS
    FILE_NS = file_namespace()
    disc0 = discharged_theorems()
    alias = gate_aliases()

    class _Disc(dict):
        def __contains__(self, g): return dict.__contains__(self, alias.get(g, g))
        def __getitem__(self, g): return dict.__getitem__(self, alias.get(g, g))
    disc = _Disc(disc0)
    file_defs, ns_file = list_defs()
    fields = modpremises_fields(file_defs, ns_file)
    assert fields, "no SatAllModP fields parsed"

    def _mod(name, _cache={}):
        if not _cache:
            for _f in glob.glob(os.path.join(D, "**", "*.lean"), recursive=True):
                _cache.setdefault(os.path.basename(_f), os.path.relpath(_f, D)[:-5].replace(os.sep, '.'))
        base = os.path.basename(name)
        mod = _cache.get(base)
        assert mod, ("no module found for %r under %s -- a missing import is a module that will not "
                     "compile, so this fails rather than emit a name that does not resolve" % (base, D))
        return mod
    chunk_imports = sorted(set(
        "import Specie.%s\n" % _mod(f)
        for f in glob.glob(os.path.join(D, "**", "DefBridge[0-9]*.lean"), recursive=True)))
    lift_imports = sorted(set("import Specie.%s\n" % _mod(fn)
                              for _, _, _, _, fn in fields))

    n_disc = sum(1 for name, arg, gates, used, fn in fields for g in gates if g in disc)
    o = [HEADER.replace("%%CHUNKS%%", "".join(chunk_imports))
               .replace("%%LIFTS%%", "".join(lift_imports))
               .replace("%%DISCHARGED%%", str(n_disc))]

    residual = {}
    for name, arg, gates, used, fn in fields:
        residual[name] = [g for g in gates if g not in disc]

    o.append("/-- **WHAT IS STILL OWED**, one list per field. %d gates in all. -/\n"
             % sum(len(v) for v in residual.values()))
    for name, arg, gates, used, fn in fields:
        o.append("def residual_%s : List Gate :=\n  [%s]\n"
                 % (name, ", ".join(residual[name])))
    o.append("\nstructure Residuals (t : Trace) : Prop where\n")
    for name, _, _, _, _ in fields:
        o.append("  %s : SatAllModP t residual_%s\n" % (name, name))
    o.append("\n")

    split = [n for n in DIGEST_SPLIT if n in {f[0] for f in fields}]
    keep = [f[0] for f in fields if f[0] not in split]
    part = {n: [g for g in gs if g in set(residual[n])] for n, gs in PARTIAL_SPLIT.items() if n in residual}
    for n, gs in PARTIAL_SPLIT.items():
        missing = [g for g in gs if g not in residual.get(n, [])]
        assert not missing, "PARTIAL_SPLIT names gates that are not owed in %s: %s" % (n, missing[:3])
    o.append("/-- the gates of `state_rail` the completeness direction discharges on the constructed trace (`RailRow1`, `CbWeld`, `RailGates`) -/\n")
    for n, gs in part.items():
        o.append("def completeness_extra_%s : List Gate :=\n  [%s]\n" % (n, ", ".join(gs)))
        rest_g = [g for g in residual[n] if g not in gs]
        o.append("def residual_%s_C : List Gate :=\n  [%s]\n\n" % (n, ", ".join(rest_g)))
    o.append("/-- the residual the completeness direction still carries: `Residuals` without %s, and `state_rail` without its %d discharged gates -/\n"
             % (", ".join(split), sum(len(v) for v in part.values())))
    o.append("structure ResidualsC (t : Trace) : Prop where\n")
    for name in keep:
        if name in part:
            o.append("  %s : SatAllModP t residual_%s_C\n" % (name, name))
        else:
            o.append("  %s : SatAllModP t residual_%s\n" % (name, name))
    o.append("\n")
    o.append("theorem Residuals.ofC {t : Trace} (R : ResidualsC t)\n")
    for name in split:
        o.append("    (h_%s : SatAllModP t residual_%s)\n" % (name, name))
    for name in part:
        o.append("    (h_%s : SatAllModP t completeness_extra_%s)\n" % (name, name))
    o.append("    : Residuals t :=\n  { ")
    fl = []
    for n, _, _, _, _ in fields:
        if n in split: fl.append("%s := h_%s" % (n, n))
        elif n in part:
            gs = part[n]
            ids = " | ".join(["rfl"] * len(residual[n]))
            terms = []
            for g in residual[n]:
                if g in gs: terms.append("h_%s _ (by simp [completeness_extra_%s])" % (n, n))
                else: terms.append("R.%s _ (by simp [residual_%s_C])" % (n, n))
            fl.append("%s := by\n      intro g hg\n      simp only [residual_%s, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg\n      rcases hg with %s\n      exacts [%s]" % (n, n, ids, ", ".join(terms)))
        else: fl.append("%s := R.%s" % (n, n))
    o.append(",\n    ".join(fl))
    o.append(" }\n\n")

    for name, arg, gates, used, fn in fields:
        unfolds = ", ".join(used) if used else ""
        o.append("theorem satAll_%s (D : Discharged fr t) (R : Residuals t) :\n"
                 "    SatAllModP t %s := by\n" % (name, arg))
        o.append("  intro g hg\n")
        simp_list = ([arg] + used) if not arg.startswith("[") else []
        o.append("  simp only [%sList.mem_append, List.mem_cons, List.not_mem_nil, or_false,\n"
                 "             or_assoc] at hg\n"
                 % ("".join("%s, " % u for u in simp_list)))
        o.append("  rcases hg with %s\n" % " | ".join(["rfl"] * len(gates)))
        terms = []
        for g in gates:
            if g in disc:
                ns, thm, args = disc[g]
                argstr = "".join(" D.%s" % {"A": "anchors", "Bi": "bits", "GB": "guards", "W": "welds",
                                            "Bu": "built", "E": "env", "WQ": "wrapQuiet",
                                            "HG": "holdGuards", "SR": "selRec"}[a] for a in args)
                terms.append("%s.%s%s" % (ns, thm, argstr))
            else:
                terms.append("R.%s _ (by simp [residual_%s])" % (name, name))
        o.append("  exacts [%s]\n" % ", ".join(terms))

    o.append("\nend Specie.Machines.GateLedger\n")
    text = "".join(o)
    open(OUT, "w").write(text)
    ndisc = sum(1 for _, _, gs, _, _ in fields for g in gs if g in disc)
    nres = sum(len(v) for v in residual.values())
    print("wrote %s: %d fields, %d gate entries discharged, %d residual (%d lines)"
          % (OUT, len(fields), ndisc, nres, text.count("\n")))


if __name__ == "__main__":
    main()
