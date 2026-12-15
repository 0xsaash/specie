#!/usr/bin/env python3
"""Generate ci/lean/refchain_tip_driver_two_coinbase_outputs.lean, the Lean driver for the
two-coinbase-outputs variant of the reference chain, from the baseline driver by anchored edits.

The baseline driver is the heredoc in ci/lean/validate_refchain_tip.sh. This variant changes only
block 130, so the generated driver keeps the evidence that reads the tip (tipMain, tipMainB), the
ValidBlock structure at 130 (main130V, including its completeness block) and the sweep from
genesis to the tip (main93). It drops the height-129 evidence (main129, main129b, main129V), which
is byte-identical to the baseline's and already evidenced there.
Renames: header 130 and the tip come from the variant modules; every other chain wrapper and prefix
helper stays the baseline's own term. Every cut asserts its anchors occur exactly once.
Argument: optional repository root (default: the repository containing this script).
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


d = ren(d, "Specie.RefChainCompleteTip.completeFacts130", "Specie.RefChainCompleteTipTwoCoinbaseOutputs.completeFacts130F1", 7, "completeFacts130")
d = ren(d, "Specie.RefChainCompleteTip.completeness_130_at", "Specie.RefChainCompleteTipTwoCoinbaseOutputs.completeness_130F1_at", 1, "completeness_130_at")
d = ren(d, "Specie.RefChainUniform.ringAt130_eq_tipRingB", "Specie.RefChainCompleteTipTwoCoinbaseOutputs.ringAt130F1_eq_tipRingB", 1, "ringAt130")
d = ren(d, 'IO.eprintln "  ****  completeness_130 APPLIED"', 'IO.eprintln "  ****  completeness_130F1 APPLIED"', 1, "applied line")

m0 = d.index("def main : IO Unit := do\n")
d = d[:m0] + ("def main : IO Unit := do\n  Specie.RefChainTip.tipMain\n  Specie.RefChainTip.tipMainB\n"
              "  Specie.RefChainUniform.main130V\n  Specie.RefChainUniform.main93\n")

d = re.sub(r"Specie\.RefChainChain\.(rawAt|hdrOf) 130\b", r"Specie.RefChainTwoCoinbaseOutputs.\1 130", d)
d = re.sub(r"\bSpecie\.RefChainChain130\b", "Specie.RefChain130TwoCoinbaseOutputs", d)
d = re.sub(r"\bSpecie\.RefChainTip\b", "Specie.RefChainTipTwoCoinbaseOutputs", d)

inst = (R / "formal/instances")
base_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniform.lean").read_text(), re.M))
f1_defs = set(re.findall(r"^(?:noncomputable )?(?:private )?(?:theorem|def|abbrev|lemma) +([A-Za-z0-9_']+)", (inst / "RefChainUniformTwoCoinbaseOutputs.lean").read_text(), re.M))
driver_local = set(re.findall(r"^def +([A-Za-z0-9_']+)", d, re.M))
shared = sorted(base_defs - f1_defs - driver_local)
a = d.index("namespace Specie.RefChainUniform\n")
b = d.index("end Specie.RefChainUniform\n", a)
seg = d[a:b]
for name in shared:
    seg = re.sub(r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'])", "Specie.RefChainUniform." + name, seg)
seg = seg.replace("namespace Specie.RefChainUniform\n", "namespace Specie.RefChainUniformTwoCoinbaseOutputs\n", 1)
d = d[:a] + seg + d[b:].replace("end Specie.RefChainUniform\n", "end Specie.RefChainUniformTwoCoinbaseOutputs\n", 1)
d = d.replace("Specie.RefChainUniform.main130V", "Specie.RefChainUniformTwoCoinbaseOutputs.main130V").replace("Specie.RefChainUniform.main93", "Specie.RefChainUniformTwoCoinbaseOutputs.main93")
d = d.replace("Specie.RefChainTip.tipMain", "Specie.RefChainTipTwoCoinbaseOutputs.tipMain")

def one(s, old, new, label):
    assert s.count(old) == 1, (label, old[:60], s.count(old))
    return s.replace(old, new)


d = one(d, "if hone1 : d.coinbase.length = 1 then", "if hone1 : d.coinbase.length = 2 then", "coinbase count")
d = one(d, 'step "cb_leaves (the single coinbase commitment is non-ZERO)"', 'step "cb_leaves (BOTH coinbase commitments are non-ZERO)"', "cb_leaves label")
d = one(d, "have _ := tip_cb_leaves d hone1 hcl", "have _ := tip_cb_leaves d hone1 hcl.1 hcl.2", "cb_leaves call")
d = one(d, 'FAIL  the coinbase commitment IS the zero word', 'FAIL  a coinbase commitment IS the zero word', "cb_leaves fail text")

out = R / "ci/lean/refchain_tip_driver_two_coinbase_outputs.lean"
out.write_text("-- GENERATED by ci/gen_refchain_driver_two_coinbase_outputs.py from the driver in ci/lean/validate_refchain_tip.sh. Do not edit.\n" + d)
print("wrote", out, len(d.splitlines()), "lines;", len(shared), "baseline helpers qualified")
