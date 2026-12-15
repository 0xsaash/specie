#!/usr/bin/env python3
"""Emit formal/Specie/Machines/BundlesFromProofs.lean: the `Owed` gate bundles, proved from the corpus.

`Owed` carries four fields that are structures of per-gate obligations: `DerivGates`, `MatGates`,
`AccGates` and `SecAccGates`. This generator discharges as many of their fields as it can from
proofs that already exist, and collects the rest in a smaller `*Rest` structure per bundle.

Each field is filled by one of three providers, tried in this order:
  * `Specie.Machines.DefBridge.sat_<R>_<g> D.built D.env`: the builder's own lemma is that gate.
  * `Specie.Machines.AnchorSat.sat_<R>_<g> D.anchors`: a gate of shape `FIRST * (l C)`, proved
    from row-0 zeros.
  * `Specie.Machines.GateLedger.satAll_<X> D R`: the gate is in a lift list. For a residual gate
    this only passes an assumption through, so it is counted as a collapsed duplicate, not a proof.
Providers are looked up by scanning the emitted theorems and their argument shapes, never
predicted. A field with no provider stays a hypothesis, so a vanished provider fails the build.
"""
import glob
import os
import re

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/BundlesFromProofs.lean")

BUNDLES = [("DerivGates", "Machines/DerivedRanges.lean", "Specie.Machines.DerivedRanges", "derivGates"),
           ("MatGates", "Machines/MaturationGates.lean", "Specie.Machines.MaturationGates", "matGates"),
           ("AccGates", "Machines/AccumulatorRanges.lean", "Specie.Machines.AccumulatorRanges", "accGates"),
           ("SecAccGates", "Machines/AccumulatorRanges.lean", "Specie.Machines.AccumulatorRanges", "secAccGates")]


def direct_providers():
    """Map each extracted gate to a call text that proves it from DefBridge or AnchorSat."""
    out = {}
    for f in sorted(glob.glob(os.path.join(D, "**", "DefBridge*.lean"), recursive=True)):
        for m in re.finditer(r"^theorem (sat_[A-Za-z0-9_]+) (\(.*?\)) :\n\s*SatModP t "
                             r"(Specie\.Extracted\.[A-Za-z0-9_.]+) :=", open(f).read(), re.M | re.S):
            call = "Specie.Machines.DefBridge.%s D.built D.env" % m.group(1)
            if "WrapQuiet" in m.group(2):
                call += " D.wrapQuiet"
            out.setdefault(m.group(3), call)
    af = os.path.join(D, "Machines/AnchorSat.lean")
    if os.path.exists(af):
        for m in re.finditer(r"^theorem (sat_[A-Za-z0-9_]+) \(h : AnchorsZero t\) :\n?\s*SatModP t "
                             r"(Specie\.Extracted\.[A-Za-z0-9_.]+) :=", open(af).read(), re.M):
            out.setdefault(m.group(2), "Specie.Machines.AnchorSat.%s D.anchors" % m.group(1))
    assert out, "no direct provider found -- DefBridge/AnchorSat theorem shape moved"
    return out


def _mod_path(mod):
    """Resolve a Lean module name to its source file path, or None if absent."""
    rel = mod.split(".", 1)[1].replace(".", "/") + ".lean" if mod.startswith("Specie.") else mod + ".lean"
    path = os.path.join(D, rel)
    if os.path.exists(path):
        return path
    import glob as _g
    hits = _g.glob(os.path.join(D, "**", mod.split(".")[-1] + ".lean"), recursive=True)
    return hits[0] if hits else None


def ledger_providers():
    """Map each extracted gate to the GateLedger theorem and simp set for its lift list."""
    led = open(os.path.join(D, "Machines/GateLedger.lean")).read()
    lm = {m.group(2): m.group(1) for m in re.finditer(
        r"^theorem (satAll_[A-Za-z0-9_]+) \(D : Discharged fr t\) \(R : Residuals t\) :\n"
        r"\s*SatAllModP t (Specie\.[A-Za-z0-9_.]+)\.gates\b", led, re.M)}
    out = {}
    for mod, thm in lm.items():
        f = _mod_path(mod)
        if f is None:
            continue
        body = open(f).read()
        chunks = sorted(set(re.findall(r"^def (gates\d+) :", body, re.M)))
        simpset = ["%s.gates" % mod] + ["%s.%s" % (mod, c) for c in chunks]
        for g in re.finditer(r"^def gates\d* : List Gate := (\[[^\]]*\]|gates\d+(?:\s*\+\+\s*gates\d+)*)",
                             body, re.M):
            for ext in re.findall(r"(Specie\.Extracted\.[A-Za-z0-9_.']+)", g.group(1)):
                out.setdefault(ext, (thm, simpset))
    return out


def file_opens(fn):
    """Return the `open` lines of a source file so copied field types resolve as written."""
    out = []
    for l in open(os.path.join(D, fn)).read().splitlines():
        if l.startswith("open "):
            out.append(l)
        elif l.startswith(("structure ", "theorem ", "def ")) and out:
            break
    return out


def bundle_fields(name, fn, ns):
    """List each field of a bundle structure with its type and gate names."""
    src = open(os.path.join(D, fn)).read()
    gdef = dict(re.findall(r"^def ([A-Za-z0-9_']+) : Gate := (Specie\.Extracted\.[A-Za-z0-9_.']+)",
                           src, re.M))
    m = re.search(r"^structure %s \(t : Trace\).*?where\n(.*?)(?=^\S)" % name, src, re.M | re.S)
    assert m, "could not locate `structure %s` in %s" % (name, fn)
    out = []
    for fld, ty in re.findall(r"^  ([A-Za-z0-9_']+)\s*:\s*(\S.*?)\s*$", m.group(1), re.M):
        if fld.startswith("--"):
            continue
        mm = re.fullmatch(r"SatModP t ([A-Za-z0-9_'.]+)", ty)
        ext = gname = None
        if mm:
            nm = mm.group(1)
            ext = nm if nm.startswith("Specie.Extracted.") else gdef.get(nm)
            gname = nm if "." in nm else "%s.%s" % (ns, nm)
        out.append((fld, ty, ext, gname))
    assert out, "parsed no fields of %s" % name
    return out


HEADER = '''-- **THE `Owed` GATE BUNDLES, FROM PROOFS ALREADY IN THE CORPUS.**  GENERATED by
-- ci/lean/gen_bundles_from_proofs.py -- do not edit.
--%%DOC%%
import Specie.Machines.GateLedger
import Specie.Machines.AnchorSat
import Specie.Machines.DerivedRanges
import Specie.Machines.MaturationGates
import Specie.Machines.AccumulatorRanges

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.BundlesFromProofs

open Specie.Trace Specie.Lift Specie.Machines.GateLedger

variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

'''


def main():
    """Generate the bundle file and print per-bundle counts of proved, collapsed and assumed fields."""
    prov, ledp = direct_providers(), ledger_providers()
    counts, blocks = [], []
    for name, fn, ns, thm in BUNDLES:
        flds = bundle_fields(name, fn, ns)
        proved = [x for x in flds if x[2] and x[2] in prov]
        viaL = [x for x in flds if x[2] and x[2] not in prov and x[2] in ledp]
        rest = [x for x in flds if not (x[2] and (x[2] in prov or x[2] in ledp))]
        counts.append("--  %-12s %3d field(s): %3d PROVED, %3d duplicate-collapsed, %3d still assumed"
                      % (name, len(flds), len(proved), len(viaL), len(rest)))
        o = ["section %s_\n" % name, "open %s\n" % ns]
        o += [l + "\n" for l in file_opens(fn)]
        o.append("/-- what `%s` still assumes: %d of its %d fields. -/\n" % (name, len(rest), len(flds)))
        o.append("structure %sRest (t : Trace) : Prop where\n" % name)
        if rest:
            for f, ty, _, _ in rest:
                o.append("  %s : %s\n" % (f, ty))
        else:
            o.append("  -- nothing: every field is proved\n")
        o.append("\n")
        o.append("/-- **`%s`**: %d field(s) PROVED, %d collapsed via the ledger, %d still assumed. -/\n"
                 % (name, len(proved), len(viaL), len(rest)))
        o.append("theorem %s_of (D : Discharged fr t)%s (Rst : %sRest t)\n"
                 % (thm, " (R : Residuals t)" if viaL else "", name))
        o.append("    : %s.%s t where\n" % (ns, name))
        for f, ty, ext, gn in flds:
            if ext and ext in prov:
                o.append("  %s := %s\n" % (f, prov[ext]))
            elif ext and ext in ledp:
                athm, simpset = ledp[ext]
                o.append("  %s := Specie.Machines.GateLedger.%s D R _ (by simp [%s, %s])\n"
                         % (f, athm, ", ".join(simpset), gn or ext))
            else:
                o.append("  %s := Rst.%s\n" % (f, f))
        o.append("end %s_\n" % name)
        blocks.append("".join(o))

    doc = "\n".join("--" + l for l in __doc__.strip().splitlines()[2:])
    text = HEADER.replace("%%DOC%%", "\n" + doc + "\n--\n" + "\n".join(counts) + "\n--")
    text += "\n".join(blocks) + "\nend Specie.Machines.BundlesFromProofs\n"
    open(OUT, "w").write(text)
    print("wrote %s (%d lines)" % (OUT, text.count("\n")))
    for c in counts:
        print("  " + c[4:])


if __name__ == "__main__":
    main()
