#!/usr/bin/env python3
"""Generator for formal/Specie/Machines/WitnessComplete.lean: completeness with a computed assignment.

`Specie.Machines.OwedOf.completeness_of_free` concludes `∃ t, ModPremises t` for an arbitrary free
assignment `fr`, with conditions attached. This instantiates it at
`fr := Specie.Machines.WitnessOf.frOf w wired`, which supplies every column the builder reads:
228 from `PermComplete` and 135 from a named record `w`. Three of its conditions are discharged
from `WitnessCond`: `free01` from `Bits w` (65 named values), `hpart` and `hrel` from `OpFacts w`.
The statement therefore quantifies over a 33-block record, not over an assignment. Field types are
transcribed from `Owed` by the generator, so they cannot drift.

Two forms, emitted by one function so their hypotheses agree: `completeness_of_witness` leaves the
public row arbitrary; `completeness_of_block` fixes it to `Specie.Gen.PubOfBlock.pubOf V`.
Still assumed: `hbits`, `hb`, `hm3443`, `PubWelds`, the residual gates, 15 non-gate `Owed` fields.
"""
import os
import re
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hold_guard_threads as hgt
assert hgt.names() == ["hgd1", "hgd2"], hgt.names()
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/WitnessComplete.lean")

FR = "(Specie.Machines.WitnessOf.frOf w wired)"
TRACE = "(traceOfFree T %s (Specie.Machines.LayoutJoint.ppAll segs h n) pub)" % FR
DISCHARGED = {"layout", "bools", "hEZ", "hPZ", "canon"}


def owed_fields():
    """Parse the field names and types of `structure Owed` from ModPremisesOf.lean."""
    s = open(os.path.join(D, "Machines/ModPremisesOf.lean")).read()
    m = re.search(r"^structure Owed \(t : Trace\) \(segs h : Nat\).*?: Prop where\n(.*?)(?=^\S)",
                  s, re.M | re.S)
    assert m, "could not locate `structure Owed`"
    out = []
    for line in m.group(1).splitlines():
        mm = re.match(r"^  ([A-Za-z_][A-Za-z_0-9']*)\s*:\s*(.+?)\s*$", line)
        if mm:
            out.append((mm.group(1), mm.group(2)))
    assert out, "parsed no Owed fields"
    return out


def subst(ty):
    ty = re.sub(r"\bt\.", TRACE + ".", ty)
    return re.sub(r"(?<![A-Za-z0-9_.'])t(?![A-Za-z0-9_.'])", TRACE, ty)


fields = owed_fields()
keep = [(n, t) for n, t in fields if n not in DISCHARGED]

o = []
for line in __doc__.strip().splitlines():
    o.append(("-- " + line if line.strip() else "--") + "\n")
o.append("import Specie.Machines.OwedOf\nimport Specie.Machines.WitnessCond\nimport Specie.Gen.PubOfBlock\n"
         "import Specie.Gen.WitnessBool\n\n")
o.append("set_option linter.unusedVariables false\n")
o.append("set_option maxHeartbeats 4000000\n\n")
o.append("namespace Specie.Machines.WitnessComplete\n\n")
o.append("open Specie.AirCol\n")
o.append("open Specie.Trace Specie.Layout Specie.Machines.LiftCore Specie.Machines.LockAuth\n")
o.append("open Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe\n")
o.append("open Specie.Machines.WitnessInput Specie.Machines.WitnessCond\n\n")

def emit(name, pub, binders, canon_binder, canon_arg, doc, at=False,
         wit="w", wit_binders=None, bits_arg="bits", ops_arg="ops"):
    """Return the Lean source of one completeness theorem for the given public-row expression."""
    fr = "(Specie.Machines.WitnessOf.frOf %s wired)" % wit
    trace = "(traceOfFree T %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s)" % (fr, pub)

    def sub(ty):
        ty = re.sub(r"\bt\.", trace + ".", ty)
        return re.sub(r"(?<![A-Za-z0-9_.'])t(?![A-Za-z0-9_.'])", trace, ty)

    out = [doc]
    out.append("theorem %s (T segs h n : Nat)\n%s%s"
               "    (hT : Specie.Machines.WrapOf.LinkClear T n)\n"
               % (name,
                  wit_binders if wit_binders is not None else
                  "    (w : Wit) (wired : Nat → Nat → Specie.Poseidon2.St)\n"
                  "    (bits : Bits w) (ops : OpFacts w)\n",
                  binders))
    out.append("    (hbits : ∀ r c, c ∈ Specie.Machines.BitSat.bitCols → c ≠ 5422 →\n"
               "      Specie.Machines.ColBuilder.col c %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 0 ∨\n"
               "      Specie.Machines.ColBuilder.col c %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 1)\n" % (fr, pub, fr, pub))
    out.append("    (hm3443 : ∀ r, Specie.Machines.ColBuilder.c3443 %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 0 ∨\n"
               "      Specie.Machines.ColBuilder.c3443 %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 1)\n"
               % (fr, pub, fr, pub))
    out.append(hgt.binders(trace, [
        "    -- the two hold guards `HoldGuardsOf` declares. This theorem's `w` is ARBITRARY, so the",
        "    -- one-hot and SCB2 facts that discharge them are not available here; a caller holding a",
        "    -- `SelData` supplies them from `Specie.Machines.BridgeSelOneHot`."], why=False))
    out.append("    (hb : ∀ c, c ∈ boolColsList → ∀ r,\n"
               "      Specie.Machines.ColBuilder.col c %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 0 ∨\n"
               "      Specie.Machines.ColBuilder.col c %s (Specie.Machines.LayoutJoint.ppAll segs h n) %s r = 1)\n"
               % (fr, pub, fr, pub))
    out.append("    (welds : Specie.Machines.PubWeldSat.PubWelds %s)\n" % trace)
    out.append("    (SR : Specie.Machines.SelDataSat.SelRec %s %s)\n" % (fr, trace))
    out.append("    (R : Specie.Machines.GateLedger.Residuals %s)\n" % trace)
    out.append("    (canon_main : ∀ r c, 0 ≤ %s.main r c ∧ %s.main r c < 2130706433)\n" % (trace, trace))
    out.append(canon_binder(trace))
    for nm, t in keep:
        out.append("    (%s : %s)\n" % (nm, sub(t)))
    if at:
        out.append("    :\n    Specie.AuthModP.ModPremises %s segs h\n"
                   "      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=\n" % trace)
    else:
        out.append("    :\n    ∃ t : Trace, Specie.AuthModP.ModPremises t segs h\n"
                   "      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=\n")
    out.append("  Specie.Machines.OwedOf.completeness_of_free%s T segs h n %s %s hT\n"
               "    (free01_of %s wired %s) hbits hm3443 hgd1 hgd2\n"
               "    (hpart_of %s wired %s) (hrel_of %s wired %s) hb welds SR R canon_main %s\n"
               "    %s\n" % ("_at" if at else "", fr, pub, wit, bits_arg,
                              wit, ops_arg, wit, ops_arg, canon_arg,
                              " ".join(nm for nm, _ in keep)))
    out.append("\n")
    return "".join(out)


o.append(emit(
    "completeness_of_witness", "pub",
    "    (pub : Specie.Machines.ColBuilder.Row)\n",
    lambda tr: "    (canon_pub : ∀ i, 0 ≤ %s.pub_ i ∧ %s.pub_ i < 2130706433)\n" % (tr, tr),
    "canon_pub",
    "/-- **COMPLETENESS OVER A NAMED RECORD.** The free assignment is computed, not quantified:\n"
    "    228 columns from `PermComplete` and 135 from `w`. `free01`, `hpart` and `hrel` are\n"
    "    discharged from `Bits w` and `OpFacts w`. The public row is still ARBITRARY here -- the\n"
    "    block-level form below is the one that says which block the trace is about. -/\n"))

PUB = "(Specie.Gen.PubOfBlock.pubOf V)"
o.append(emit(
    "completeness_of_block", PUB,
    "    {Sig : Type} (H : Specie.Protocol.Prim)\n"
    "    (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)\n"
    "    (A : Specie.Gen.PubOfBlock.PubAux) (V : Specie.Gen.PubOfBlock.PubVals)\n"
    "    (hV : V = Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)\n",
    lambda _tr: "    (pcanon : Specie.Gen.PubOfBlock.PubCanon V)\n",
    "(fun i => Specie.Gen.PubOfBlock.canon_of V pcanon i)",
    "/-- **COMPLETENESS FOR THE PUBLIC INPUTS OF A BLOCK.** Identical to the above but for the public\n"
    "    row: it is `pubOf V` where `hV` pins `V` to `pubValsOf H parent hdr b A`, so the trace this\n"
    "    produces has THIS block's public half rather than one a construction was free to choose.\n"
    "    `canon_pub` is discharged from `PubCanon V` -- the same condition, checkable against the\n"
    "    block's values instead of slot by slot.\n"
    "\n"
    "    `hV` SPECIALISES the statement; it is not used in the derivation. Dropping it would give the\n"
    "    strictly more general claim about any canonical `V`, and the block would appear nowhere -- which\n"
    "    is the point: what `hV` buys is a subject, not a step.\n"
    "\n"
    "    It discharges no weld. Every welded column is builder-DEFINED or a permutation output and none\n"
    "    is a witness input, so `welds` stays owed; what it gains is a subject. -/\n", at=True))
o.append(emit(
    "completeness_of_block_sel", PUB,
    "    {Sig : Type} (H : Specie.Protocol.Prim)\n"
    "    (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)\n"
    "    (A : Specie.Gen.PubOfBlock.PubAux) (V : Specie.Gen.PubOfBlock.PubVals)\n"
    "    (hV : V = Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)\n",
    lambda _tr: "    (pcanon : Specie.Gen.PubOfBlock.PubCanon V)\n",
    "(fun i => Specie.Gen.PubOfBlock.canon_of V pcanon i)",
    "/-- **COMPLETENESS OVER A PREDICATE RECORD AND A BLOCK.** `completeness_of_block` with its last two\n"
    "    record assumptions removed: `bits` (65 booleanity conditions) and `ops` (the op partition and\n"
    "    `SRELW * (1 - INS) = 0`) are discharged from `Specie.Gen.WitnessBool.bits_of` and\n"
    "    `Specie.Gen.WitnessBool.opFacts_of_selData`, so what the caller supplies is a record of PREDICATES plus the\n"
    "    statement that its six op predicates read the row's op type.\n"
    "\n"
    "    The remaining hypotheses are the ones that are genuinely about the trace rather than about the\n"
    "    shape of the witness: the residual gates, the welds, canonicity, and the `Owed` bundles. -/\n",
    at=True,
    wit='(Specie.Gen.WitnessBool.witOf s)',
    wit_binders="    (s : Specie.Gen.WitnessBool.SelData) (ot : Specie.Machines.WitnessOps.OpAt)\n"
                "    (hop : Specie.Gen.WitnessBool.opPreds ot s)\n"
                "    (wired : Nat → Nat → Specie.Poseidon2.St)\n",
    bits_arg="(Specie.Gen.WitnessBool.bits_of s)",
    ops_arg="(Specie.Gen.WitnessBool.opFacts_of_selData ot s hop)"))

o.append("\nend Specie.Machines.WitnessComplete\n")

text = "".join(o)
open(OUT, "w").write(text)
print("wrote %s: %d Owed hypotheses carried, free01/hpart/hrel discharged from the record (%d lines)"
      % (OUT, len(keep), text.count("\n")))
