#!/usr/bin/env python3
"""Emit the construction direction of the perm block, as three Lean modules.

The corpus carries RawPermBlock -> GenPermBlock -> PermBlock (`GenPermRaw.raw_to_gen`,
`GenPermConnect.gen_to_perm`). Completeness needs the converse: `PermComplete` builds cells
satisfying the spec-shaped `PermBlock`, and the four perm fields of `ModPremises` ask for
`RawPermBlock`. Each forward proof unfolds a list of definitions and closes with
`linear_combination`, so the equations are ring-equal; each converse field is the forward proof
with the two sides' unfold lists swapped, read out of the forward proofs.
Each field is a named lemma and the two legs live in separate modules, so proof terms are freed
after elaboration instead of all 215 being held in one structure instance.
  Block/PermToGen.lean, Block/GenToRaw.lean, Block/PermRawComplete.lean (the composition)
"""
import re
import os

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")

SIMP_CFG = "simp (config := { ground := false }) only ["
N_FIELDS = 215

PRELUDE = """set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

namespace Specie.Block.PermRawComplete

open Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm Specie.Gen.GenPermConnect Specie.Gen.GenPermRaw

variable {c : Nat → K} {off : Nat} {x : St}
"""


def struct_fields(fname, sname):
    src = open(os.path.join(D, fname)).read().splitlines()
    n = next(i for i, l in enumerate(src) if l.startswith("structure " + sname))
    out = {}
    for k in range(n + 1, len(src)):
        if src[k].startswith(("structure ", "def ", "theorem ", "end ")):
            break
        m = re.match(r"^  e(\d+) : (.+)$", src[k])
        if m:
            out[int(m.group(1))] = m.group(2).strip()
    return out


def parse_raw_to_gen():
    src = open(os.path.join(D, "Gen/GenPermRaw.lean")).read().splitlines()
    start = next(i for i, l in enumerate(src) if l.startswith("theorem raw_to_gen"))
    out, cur = {}, None
    for l in src[start + 1:]:
        if l.startswith(("theorem ", "def ", "structure ", "end ")):
            break
        m = re.match(r"^  e(\d+) := by$", l)
        if m:
            cur = int(m.group(1)); out[cur] = {"at_e": [], "lc": None}
        elif cur is not None:
            s = l.strip()
            if s.startswith("simp only [") and s.endswith("] at e"):
                out[cur]["at_e"].append(s[len("simp only ["):-len("] at e")])
            elif s.startswith("linear_combination"):
                out[cur]["lc"] = s[len("linear_combination "):]
    for n, v in out.items():
        assert len(v["at_e"]) == 1 and v["lc"] == "e", ("raw_to_gen shape at e%d" % n, v)
    return {n: v["at_e"][0] for n, v in out.items()}


def spec_instance(name):
    m = re.match(r"^beg0_(\d+)$", name)
    if m: return "h.beg0 %s (by omega)" % m.group(1)
    m = re.match(r"^begS(\d)_(\d+)$", name)
    if m: return "h.begS %d %s (by omega) (by omega)" % (int(m.group(1)) - 1, m.group(2))
    m = re.match(r"^part_(\d+)$", name)
    if m: return "h.part %s (by omega)" % m.group(1)
    m = re.match(r"^end0_(\d+)$", name)
    if m: return "h.end0 %s (by omega)" % m.group(1)
    m = re.match(r"^endS(\d)_(\d+)$", name)
    if m: return "h.endS %d %s (by omega) (by omega)" % (int(m.group(1)) - 1, m.group(2))
    raise AssertionError("unknown bridging lemma %r" % name)


def parse_bridges():
    import glob
    src = []
    for f in sorted(glob.glob(os.path.join(D, "**", "GenPermConnect*.lean"), recursive=True)):
        src += open(f).read().splitlines()
    lem = re.compile(r"^theorem (beg0_\d+|begS\d_\d+|part_\d+|end0_\d+|endS\d_\d+) "
                     r"\(h : GenPermBlock c off x\) :$")
    out, i = {}, 0
    while i < len(src):
        m = lem.match(src[i])
        if not m:
            i += 1; continue
        name = m.group(1)
        stmt = src[i + 1].strip()
        assert stmt.endswith(" := by"), (name, stmt[-20:])
        stmt = stmt[:-len(" := by")]
        at_e, goal, lc, genN = [], [], None, None
        j = i + 2
        while j < len(src) and not src[j].startswith(("theorem ", "def ", "structure ", "end ")):
            s = src[j].strip().replace(SIMP_CFG, "simp only [")
            mm = re.match(r"^have e := h\.e(\d+)$", s)
            if mm:
                genN = int(mm.group(1))
            elif s.startswith("simp only [") and s.endswith("] at e"):
                at_e.append(s[len("simp only ["):-len("] at e")])
            elif s.startswith("simp only [") and s.endswith("]"):
                goal.append(s[len("simp only ["):-1])
            elif s.startswith("linear_combination"):
                lc = s[len("linear_combination "):]
            j += 1
        assert genN is not None and lc == "-e", (name, genN, lc)
        assert len(goal) == 1 and 1 <= len(at_e) <= 2, (name, len(at_e), len(goal))
        assert genN not in out, "two bridging lemmas consume e%d" % genN
        out[genN] = (stmt, spec_instance(name), at_e, goal[0], name)
        i = j
    return out


N_CHUNKS = 12

H1_ASM = '''-- THE SPEC BLOCK IMPLIES THE AIR'S EXPLICIT POLYNOMIAL FORM -- assembled.  GENERATED by
-- ci/lean/gen_perm_raw_complete.py -- do not edit.
--
-- The 215 field proofs live in `PermToGen0..4`, one module per chunk, because they are the heaviest proofs
-- here: all of them in one module reached 44 GB resident and kept climbing. This only collects them.
'''

H1 = '''-- THE SPEC BLOCK IMPLIES THE AIR'S EXPLICIT POLYNOMIAL FORM -- chunk %d, fields e%d..e%d.
-- GENERATED by ci/lean/gen_perm_raw_complete.py -- do not edit.
--
-- The converse of `Specie.Gen.GenPermConnect.gen_to_perm`. Each field is the forward bridging lemma's proof with its
-- two unfold lists swapped: the forward proof normalized the GEN equation with one list and the SPEC goal
-- with the other, and closed by `linear_combination -e`; here the spec instance is the hypothesis and the
-- gen equation the goal, so the lists change places and the sign is unchanged.
--
-- The field proofs are NAMED LEMMAS rather than fields of one structure instance. A single instance with 215
-- proofs keeps all of them alive through elaboration -- the first attempt reached 44 GB resident -- while
-- named lemmas let each be discarded once checked.
import Specie.Gen.GenPermConnect
'''

H2 = '''-- THE EXPLICIT POLYNOMIAL FORM IMPLIES THE AIR'S EXPORTED EQUATIONS.  GENERATED by
-- ci/lean/gen_perm_raw_complete.py -- do not edit.
--
-- The converse of `Specie.Gen.GenPermRaw.raw_to_gen`. The forward proof took the raw equation, unfolded its r-DAG with
-- a named list, and closed against the gen equation; here the gen equation is the hypothesis and the raw one
-- the goal, so the SAME list is unfolded in the goal instead.
import Specie.Gen.GenPermConnect
'''

H3 = '''-- THE PERM BLOCK, CONSTRUCTED.  GENERATED by ci/lean/gen_perm_raw_complete.py -- do not edit.
--
-- `PermComplete` builds the 215 cells and proves the spec-shaped `PermBlock` of them. `PermToGen` and
-- `GenToRaw` turn that into the exported `RawPermBlock` the four perm fields of `ModPremises` ask for, so a
-- constructed trace can supply them.
--
-- WHAT THIS DOES NOT DO: re-derive Poseidon2 or check the AIR's wiring. The faithfulness evidence stays
-- where it was -- `formal/extracted/poseidon2_perm_equations.txt` and the generated forward legs. This only
-- turns those equations around.
import Specie.Block.PermToGen
import Specie.Block.GenToRaw
import Specie.Machines.PermComplete
'''


def main():
    leg2 = parse_raw_to_gen()
    leg1 = parse_bridges()
    gen_stmt = struct_fields("Gen/GenPerm.lean", "GenPermBlock")
    raw_stmt = struct_fields("Gen/GenPermRaw.lean", "RawPermBlock")
    for nm, d in (("raw_to_gen", leg2), ("bridges", leg1),
                  ("GenPermBlock", gen_stmt), ("RawPermBlock", raw_stmt)):
        assert sorted(d) == list(range(N_FIELDS)), "%s is not e0..e%d" % (nm, N_FIELDS - 1)

    written = {}
    per = (N_FIELDS + N_CHUNKS - 1) // N_CHUNKS
    for ci in range(N_CHUNKS):
        lo, hi = ci * per, min((ci + 1) * per, N_FIELDS)
        o = [H1 % (ci, lo, hi - 1), PRELUDE, "\n"]
        for n in range(lo, hi):
            stmt, inst, at_e, goal, name = leg1[n]
            o.append("/-- mirrors `Specie.Gen.GenPermConnect.%s` -/\n" % name)
            o.append("theorem ptg_e%d (h : PermBlock c off x) :\n    %s := by\n" % (n, gen_stmt[n]))
            o.append("  have e : %s := %s\n" % (stmt, inst))
            o.append("  %s%s] at e\n" % (SIMP_CFG, goal))
            for lst in at_e:
                o.append("  %s%s]\n" % (SIMP_CFG, lst))
            o.append("  linear_combination -e\n")
        o.append("\nend Specie.Block.PermRawComplete\n")
        txt = "".join(o)
        written["Block/PermToGen%d.lean" % ci] = txt
        open(os.path.join(D, "Block/PermToGen%d.lean" % ci), "w").write(txt)

    o = [H1_ASM] + ["import Specie.Block.PermToGen%d\n" % ci for ci in range(N_CHUNKS)]
    o += ["\n", PRELUDE, "\n"]
    o.append("/-- **THE SPEC-SHAPED BLOCK IMPLIES THE EXPLICIT POLYNOMIAL FORM.** -/\n")
    o.append("theorem perm_to_gen (h : PermBlock c off x) : GenPermBlock c off x where\n")
    for n in range(N_FIELDS):
        o.append("  e%d := ptg_e%d h\n" % (n, n))
    o.append("\nend Specie.Block.PermRawComplete\n")
    t1 = "".join(o)
    open(os.path.join(D, "Block/PermToGen.lean"), "w").write(t1)

    o = [H2, PRELUDE, "\n"]
    for n in range(N_FIELDS):
        o.append("theorem gtr_e%d (h : GenPermBlock c off x) :\n    %s := by\n"
                 % (n, raw_stmt[n]))
        o.append("  have e := h.e%d\n" % n)
        o.append("  simp only [%s]\n" % leg2[n])
        o.append("  linear_combination e\n")
    o.append("\n/-- **THE EXPLICIT FORM IMPLIES THE EXPORTED EQUATIONS.** -/\n")
    o.append("theorem gen_to_raw (h : GenPermBlock c off x) : Specie.Gen.GenPermRaw.RawPermBlock c off x where\n")
    for n in range(N_FIELDS):
        o.append("  e%d := gtr_e%d h\n" % (n, n))
    o.append("\nend Specie.Block.PermRawComplete\n")
    t2 = "".join(o)
    open(os.path.join(D, "Block/GenToRaw.lean"), "w").write(t2)

    t3 = H3 + PRELUDE + '''
/-- **THE SPEC BLOCK IMPLIES THE EXPORTED EQUATIONS** -- the whole converse chain. -/
theorem perm_to_raw (h : PermBlock c off x) : Specie.Gen.GenPermRaw.RawPermBlock c off x :=
  gen_to_raw (perm_to_gen h)

/-- **THE CONSTRUCTED CELLS SATISFY THE EXPORTED EQUATIONS.** `Specie.Machines.PermComplete.cellsOf` was built against the
    spec; this is the same cells answering the form `ModPremises` asks for. -/
theorem rawPermBlock_cellsOf (x : St) (off : Nat) :
    Specie.Gen.GenPermRaw.RawPermBlock (Specie.Machines.PermComplete.cellsOf x off) off x :=
  perm_to_raw (Specie.Machines.PermComplete.permBlock_cellsOf x off)

/-- **NON-VACUITY.** Every theorem taking a `RawPermBlock` quantifies over a non-empty set. -/
theorem rawPermBlock_satisfiable (x : St) (off : Nat) :
    ∃ c, Specie.Gen.GenPermRaw.RawPermBlock c off x :=
  ⟨Specie.Machines.PermComplete.cellsOf x off, rawPermBlock_cellsOf x off⟩

end Specie.Block.PermRawComplete
'''
    open(os.path.join(D, "Block/PermRawComplete.lean"), "w").write(t3)

    print("wrote %d PermToGen chunks + Block/PermToGen.lean (%d lines), Block/GenToRaw.lean (%d lines), "
          "Block/PermRawComplete.lean (%d lines)"
          % (N_CHUNKS, t1.count("\n"), t2.count("\n"), t3.count("\n")))


if __name__ == "__main__":
    main()
