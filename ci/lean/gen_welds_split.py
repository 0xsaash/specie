"""Emit Block/WeldsSplit.lean from Machines/PubWeldSat.lean.
Splits PubWelds into the 24 welds still carried (PubWeldsRest) and the 28 welds proved on the
construction (the TxSums and StateRail welds). Paths are relative: run from formal/Specie.
Usage: gen_welds_split.py (no arguments).
"""
import re, os
# Paths are resolved from SPECIE_ROOT, as in gen_welds_msg_split.py, so the generator works from any
# directory and can run in the gate.
D = os.path.join(os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))), "formal/Specie")
src=open(os.path.join(D, "Machines/PubWeldSat.lean")).read()
a=src.index("structure PubWelds"); b=src.index("theorem sat_BatchMsg_ogc62")
lines=[l for l in src[a:b].split("\n") if re.match(r"  [A-Za-z]+_ogc\d+ :",l)]
names=[re.match(r"  ([A-Za-z]+_ogc\d+) :",l).group(1) for l in lines]
proved=lambda n: n.startswith("TxSums_") or n.startswith("StateRail_")
rest=[l for l in lines if not proved(re.match(r"  ([A-Za-z]+_ogc\d+) :",l).group(1))]
def src_of(n):
    m=re.match(r"([A-Za-z]+)_ogc(\d+)",n); g,k=m.group(1),int(m.group(2))
    if g=="TxSums": return "h%d"%k
    if k<=263: return "(hold %d (by norm_num))"%(k-252)
    return "(hnew %d (by norm_num))"%(k-264)
fields=[]
for n in names:
    fields.append("  %s := %s"%(n,("R."+n) if not proved(n) else src_of(n)))
out='''-- `PubWelds` SPLIT: the 24 welds still carried (`PubWeldsRest`) and the 28 welds proved on the construction (`TxSumsWeld`, `StateWeld`).
import Specie.Machines.PubWeldSat

namespace Specie.Machines.PubWeldSat

open Specie.Trace

structure PubWeldsRest (t : Trace) : Prop where
'''+"\n".join(rest)+'''

/-- the full weld obligation from the carried rest and the proved `TxSums` / `StateRail` welds -/
theorem pubWelds_of_rest (t : Trace) (R : PubWeldsRest t)
    (h24 : ∀ r, t.pp r 8 = 1 → t.main r 527 = t.pub_ 38) (h25 : ∀ r, t.pp r 8 = 1 → t.main r 528 = t.pub_ 39)
    (h26 : ∀ r, t.pp r 8 = 1 → t.main r 529 = t.pub_ 40) (h27 : ∀ r, t.pp r 8 = 1 → t.main r 530 = t.pub_ 41)
    (hold : ∀ l, l < 12 → ∀ r, t.pp r 7 = 1 → t.main r (515 + l) = t.pub_ l)
    (hnew : ∀ l, l < 12 → ∀ r, t.pp r 8 = 1 → t.main r (478 + l) = t.pub_ (12 + l)) : PubWelds t where
'''+"\n".join(fields)+'''

end Specie.Machines.PubWeldSat
'''
open(os.path.join(D, "Block/WeldsSplit.lean"),"w").write(out)
print(len(rest))
