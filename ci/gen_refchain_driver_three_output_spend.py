#!/usr/bin/env python3
"""Generate the Lean driver ci/lean/refchain_tip_driver_three_output_spend.lean.

Scenario: block 130 is a spend with three outputs instead of two. The baseline driver is the heredoc
in ci/lean/validate_refchain_tip.sh; since only block 130 changes, the generated driver keeps what
reads the tip (tipMain, tipMainB, main130V, main93 and the completeness block with its REJECTS
controls, renamed onto the scenario modules) and drops the unchanged-prefix evidence (main129,
main129b, main129V).
Rename policy: header 130 and the tip come from the scenario modules; every other chain wrapper and
prefix helper stays the baseline's own term, so `descFrom hdrOf 129` is one function everywhere.
Every cut asserts that its anchors occur exactly once.
Usage: gen_refchain_driver_three_output_spend.py [repo_root]
"""
import pathlib, re, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
sh = (R / "ci/lean/validate_refchain_tip.sh").read_text()
START = "cat > \"$W/driver.lean\" <<'EOF_DRIVER'\n"
i = sh.index(START) + len(START)
j = sh.index("\nEOF_DRIVER\n", i)
assert sh.count(START) == 1 and sh.count("\nEOF_DRIVER\n") == 1
d = sh[i:j] + "\n"


def cut(s, start, end, label, keep_end=True, note=None):
    assert s.count(start) == 1, (label, "start", s.count(start))
    a = s.index(start)
    b = s.index(end, a)
    assert s.count(end[:40]) >= 1
    repl = ("" if note is None else note)
    return s[:a] + repl + (s[b:] if keep_end else s[b + len(end):])


d = cut(d, "namespace Specie.RefChainBlock129\n", "namespace Specie.RefChainUniform\n", "block129 namespace",
        note="-- height 129's evidence (main129, main129b, main129V) is the baseline lane's; the bytes are identical.\n\n")
d = cut(d, "def main129V : IO Unit := do\n", "def main130V : IO Unit := do\n", "main129V")

def ren(s, old, new, n, label):
    assert s.count(old) == n, (label, old, "expected", n, "found", s.count(old))
    return s.replace(old, new)


d = ren(d, "Specie.RefChainCompleteTip.completeFacts130", "Specie.RefChainCompleteTipThreeOutputSpend.completeFacts130F2", 7, "completeFacts130")
d = ren(d, "Specie.RefChainCompleteTip.completeness_130_at", "Specie.RefChainCompleteTipThreeOutputSpend.completeness_130F2_at", 1, "completeness_130_at")
d = ren(d, "Specie.RefChainUniform.ringAt130_eq_tipRingB", "Specie.RefChainCompleteTipThreeOutputSpend.ringAt130F2_eq_tipRingB", 1, "ringAt130")
d = ren(d, 'IO.eprintln "  ****  completeness_130 APPLIED"', 'IO.eprintln "  ****  completeness_130F2 APPLIED"', 1, "applied line")

m0 = d.index("def main : IO Unit := do\n")
d = d[:m0] + ("def main : IO Unit := do\n  Specie.RefChainTip.tipMain\n  Specie.RefChainTip.tipMainB\n"
              "  Specie.RefChainUniform.main130V\n  Specie.RefChainUniform.main93\n")

d = re.sub(r"Specie\.RefChainChain\.(rawAt|hdrOf) 130\b", r"Specie.RefChainThreeOutputSpend.\1 130", d)
d = re.sub(r"\bSpecie\.RefChainChain130\b", "Specie.RefChain130ThreeOutputSpend", d)
d = re.sub(r"\bSpecie\.RefChainTip\b", "Specie.RefChainTipThreeOutputSpend", d)

inst = (R / "formal/instances")
base_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniform.lean").read_text(), re.M))
f2_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniformThreeOutputSpend.lean").read_text(), re.M))
driver_local = set(re.findall(r"^def +([A-Za-z0-9_']+)", d, re.M))
shared = sorted(base_defs - f2_defs - driver_local)
a = d.index("namespace Specie.RefChainUniform\n")
b = d.index("end Specie.RefChainUniform\n", a)
seg = d[a:b]
for name in shared:
    seg = re.sub(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])", "Specie.RefChainUniform." + name, seg)
seg = seg.replace("namespace Specie.RefChainUniform\n", "namespace Specie.RefChainUniformThreeOutputSpend\n", 1)
d = d[:a] + seg + d[b:].replace("end Specie.RefChainUniform\n", "end Specie.RefChainUniformThreeOutputSpend\n", 1)
d = d.replace("Specie.RefChainUniform.main130V", "Specie.RefChainUniformThreeOutputSpend.main130V").replace("Specie.RefChainUniform.main93", "Specie.RefChainUniformThreeOutputSpend.main93")
d = d.replace("Specie.RefChainTip.tipMain", "Specie.RefChainTipThreeOutputSpend.tipMain")

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from gen_refchain_three_output_spend import three
d, hits = three(d)
print("driver three-output rewrites:", hits)
assert hits["binder"] >= 10 and hits["list"] >= 3 and hits["slots"] >= 10 and hits["commitA"] >= 10, hits


def one(s, old, new, label):
    assert s.count(old) == 1, (label, old[:60], s.count(old))
    return s.replace(old, new)


d = one(d, "the table IS the four leaves", "the table IS the five leaves", "opTable label")
d = one(d, "the MD fold over the four ops", "the MD fold over the five ops", "exec label")
d = one(d, "(three occupied slots)", "(four occupied slots)", "state label")
assert d.count("the tx does not have exactly two outputs") == 3
d = d.replace("the tx does not have exactly two outputs", "the tx does not have exactly three outputs")

out = R / "ci/lean/refchain_tip_driver_three_output_spend.lean"
out.write_text("-- GENERATED by ci/gen_refchain_driver_three_output_spend.py from the driver in ci/lean/validate_refchain_tip.sh. Do not edit.\n" + d)
print("wrote", out, len(d.splitlines()), "lines;", len(shared), "baseline helpers qualified")
