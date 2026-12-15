"""Generate the regtest validation lane script from the mainnet one.

Reads `ci/lean/validate_refchain_tip.sh` and writes `ci/lean/validate_refchain_regtest_tip.sh`:
the same fail-closed lane for the depth-3 regtest chain (tip at height 10) instead of the
depth-7 chain, by rewriting the header, source list, module names, heights and ring depth.
Each rewrite asserts how many matches it expects, so a change in the source lane fails loudly.

Anchors are code (env vars, DATA=, SOURCES paths, module names, heights, ring depth), not
comment prose. Numeric wall-clock figures are not copied: the generated lane points at
`timings.tsv`, which the lane writes on every run.

Usage: clone_refchain_regtest_lane.py [SRC [DST]]  (defaults: the repo lane scripts)
"""
import os
import re
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "ci/lean/validate_refchain_tip.sh")
DST = sys.argv[2] if len(sys.argv) > 2 else str(ROOT / "ci/lean/validate_refchain_regtest_tip.sh")
t = open(SRC).read()


def rep(name, old, new, expect=None):
    """Replace `old` with `new` in the script text, asserting the expected match count."""
    global t
    n = t.count(old)
    if expect is not None:
        assert n == expect, f"{name}: expected {expect}, found {n} of {old[:70]!r}"
    if expect != 0:
        assert n >= 1, f"{name}: found ZERO of {old[:70]!r}"
    t = t.replace(old, new)
    print(f"{name}: {n}")


assert t.startswith("#!/usr/bin/env bash\n"), "shebang"
hdr_end = t.index("set -uo pipefail")
new_hdr = """# Fail-closed validation lane for the regtest tip of the reference chain.
# Checks the `ValidBlock` instance at height 10 of the depth-3 chain (8 ring slots, maturity
# at h+8) over a fixture mined at ring depth 3. It is the regtest twin of
# `validate_refchain_tip.sh`, generated from it by `ci/lean/clone_refchain_regtest_lane.py`.
# It claims the same field discharges, ValidBlock structures, Chained steps, composed run,
# completeness instantiation, and corruption controls as the mainnet lane, at regtest scale.
# It does not claim the production op order, work at genesis, or wire-format inversion.
# Cost is per theorem, not per header. Each long step records its wall-clock seconds in
# `timings.tsv`; do not copy figures from the mainnet lane into this header.
"""
t = t[: len("#!/usr/bin/env bash\n")] + new_hdr + t[hdr_end:]
print("header: replaced through set -uo pipefail")

rep("env-prefix", "REFCHAIN_TIP_", "REFCHAIN_REGTEST_TIP_")

rep(
    "data-path",
    'DATA="${REFCHAIN_REGTEST_TIP_DATA:-formal/instances/RefChainChain130.lean}"',
    'DATA="${REFCHAIN_REGTEST_TIP_DATA:-formal/instances/RefChainRegtestChain.lean}"',
    1,
)

for a, b, e in [
    ("formal/instances/RefChainCompleteTip.lean", "formal/instances/RefChainRegtestCompleteTip.lean", 4),
    ("formal/instances/RefChainChain.lean", "formal/instances/RefChainRegtestHistory.lean", 2),
    ("formal/instances/RefChainBlock129.lean", "formal/instances/RefChainRegtestBlock9.lean", 2),
    ("formal/instances/RefChainUniform.lean", "formal/instances/RefChainRegtestUniform.lean", 2),
    ("formal/instances/RefChainJoin.lean", "formal/instances/RefChainRegtestJoin.lean", 3),
    ("formal/instances/RefChainTip.lean", "formal/instances/RefChainRegtestTip.lean", 2),
]:
    rep("path " + a.split("/")[-1], a, b, e)

rep("fixture-name", "chain130_vectors.json", "chain_regtest_vectors.json")

rep(
    "covered-lane",
    "ci/lean/validate_refchain_tip.sh ci/lean/source_manifest.sh",
    "ci/lean/validate_refchain_regtest_tip.sh ci/lean/clone_refchain_regtest_lane.py ci/lean/source_manifest.sh",
    1,
)
rep("lane-msg", "validate_refchain_tip.sh:", "validate_refchain_regtest_tip.sh:", 3)

for a, b in [
    ("Specie.RefChainChain130.", "Specie.RefChainRegtestChain."),
    ("Specie.RefChainChain.", "Specie.RefChainRegtestHistory."),
    ("Specie.RefChainBlock129.", "Specie.RefChainRegtestBlock9."),
    ("Specie.RefChainUniform.", "Specie.RefChainRegtestUniform."),
    ("Specie.RefChainCompleteTip.", "Specie.RefChainRegtestCompleteTip."),
    ("Specie.RefChainTip.", "Specie.RefChainRegtestTip."),
]:
    rep("prefix " + a, a, b)

for a, b in [
    ("namespace Specie.RefChainTip", "namespace Specie.RefChainRegtestTip"),
    ("namespace Specie.RefChainBlock129", "namespace Specie.RefChainRegtestBlock9"),
    ("namespace Specie.RefChainUniform", "namespace Specie.RefChainRegtestUniform"),
    ("end Specie.RefChainTip\n", "end Specie.RefChainRegtestTip\n"),
    ("end Specie.RefChainBlock129\n", "end Specie.RefChainRegtestBlock9\n"),
    ("end Specie.RefChainUniform\n", "end Specie.RefChainRegtestUniform\n"),
]:
    rep("ns " + a, a, b)

t2, n = re.subn(r"(?<![A-Za-z0-9_])h129(?![0-9A-Za-z_])", "h9", t)
print("h129:", n)
t = t2

# The paper's height-130 application (history-tip130.lean, check-height130.py --extend-driver,
# the three `paper:` sweep needles, the splice of those fragments, and the paper AUDITED
# paths) is mainnet-only: the fragment names Specie.RefChainTip, valid_block_130, height = 130
# and slotOf 7. COVERED still stamps the four paper files so a change there dirties the
# regtest manifest; the application itself is not injected.
for mainnet_only, n in [
    (
        'python3 -I ci/lean/refchain_tip/check-height130.py --extend-driver "$W/driver.lean" || die "height-130 application could not be installed"\n',
        1,
    ),
    ('  "paper: local history theorem applied at height 130"\n', 1),
    ('  "paper: joint block constraints, layouts and public bindings supplied at height 130"\n', 1),
    ('  "paper: native checks, ring materialization and five nonzero conditions supplied at height 130"\n', 1),
    ('  strip ci/lean/refchain_tip/history-local.lean | sed \'/^#print axioms /d\' >> "$out"\n', 1),
    ('  strip ci/lean/refchain_tip/fixture-checks.lean | sed \'/^#print axioms /d\' >> "$out"\n', 1),
    ("AUDITED+=(ci/lean/refchain_tip/history-local.lean ci/lean/refchain_tip/fixture-checks.lean)\n", 1),
]:
    rep("mainnet-only paper application", mainnet_only, "", n)

# Bare heights/depths in the driver and shell. Identifier suffixes (completeness_130,
# valid_block_130, history-tip130, check-height130.py, gen_chain130.py) stay: the
# lookbehind skips a letter, digit, underscore or dot.
out = []
for line in t.splitlines(True):
    for old, new in [("131", "11"), ("130", "10"), ("129", "9"), ("128", "8"), ("127", "7")]:
        line, _ = re.subn(r"(?<![0-9A-Za-z_.])" + old + r"(?![0-9A-Za-z_])", new, line)
    out.append(line)
t = "".join(out)
print("num 131/130/129/128/127: rewritten")

rep("drv-ringpopm-depth", "Specie.RingModel.ringPopM 7 ", "Specie.RingModel.ringPopM 3 ", 9)
rep("drv-slotof-depth", "Specie.RingModel.slotOf 7 h9}", "Specie.RingModel.slotOf 3 h9}", 1)
rep("drv-zroot", "zRoot 7)", "zRoot 3)", 1)
rep("depth-prose", "depth-7", "depth-3")

rep(
    "ringslots-lines",
    """  IO.eprintln s!"  info  ring slots exported = {Specie.RefChainRegtestChain.ringSlots.length}"
  IO.eprintln s!"  info  occupied slots      = {(Specie.RefChainRegtestChain.ringSlots.filter (fun s => !s.isEmpty)).length}"
""",
    """  -- (the regtest chain module exports no per-height ringSlots list; the occupancy fact the
  --  mainnet lane prints here is checked by the uniform theorems instead)
""",
    1,
)

rep(
    "regen-data",
    """cp "$DATA" "$W/data.before"
CHAIN130_OUT="$W/data.regen" python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 \\
  || die "gen_chain130.py failed on the committed fixture"
cmp -s "$W/data.before" "$W/data.regen" \\
  || die "$DATA is NOT what gen_chain130.py produces from chain_regtest_vectors.json\"""",
    """cp "$DATA" "$W/data.before"
CHAIN130_VECTORS="$R/formal/kat/chain_regtest_vectors.json" CHAIN130_NS="Specie.RefChainRegtestChain" \\
  CHAIN130_OUT="$W/data.regen" python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 \\
  || die "gen_chain130.py failed on the committed regtest fixture"
cmp -s "$W/data.before" "$W/data.regen" \\
  || die "$DATA is NOT what gen_chain130.py produces from chain_regtest_vectors.json\"""",
    1,
)

rep(
    "regen-join",
    """JOIN=formal/instances/RefChainRegtestJoin.lean
cp "$JOIN" "$W/join.before"
RefChainJOIN_OUT="$W/join.regen" python3 -I ci/lean/gen_refchain_join.py >/dev/null 2>&1 \\
  || die "gen_refchain_join.py failed (its slice of chained_to_tip's signature did not parse)"
cmp -s "$W/join.before" "$W/join.regen" \\
  || die "$JOIN is NOT what gen_refchain_join.py produces from RefChainUniform.lean's signature\"""",
    """JOIN=formal/instances/RefChainRegtestJoin.lean
cp "$JOIN" "$W/join.before"
RefChainJOIN_SRC=formal/instances/RefChainRegtestUniform.lean \\
  RefChainJOIN_HDR='Specie.RefChainRegtestHistory.hdrOf 10' RefChainJOIN_EXIT=10 \\
  RefChainJOIN_TIP=Specie.RefChainRegtestTip \\
  RefChainJOIN_OUT="$W/join.regen" python3 -I ci/lean/gen_refchain_join.py >/dev/null 2>&1 \\
  || die "gen_refchain_join.py failed (its slice of chained_to_tip's signature did not parse)"
cmp -s "$W/join.before" "$W/join.regen" \\
  || die "$JOIN is NOT what gen_refchain_join.py produces from RefChainRegtestUniform.lean's signature\"""",
    1,
)

rep(
    "control-gen",
    """        CHAIN130_VECTORS="$W/$name.json" CHAIN130_OUT="$W/$name.lean" \\
          python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 || rc=4""",
    """        CHAIN130_VECTORS="$W/$name.json" CHAIN130_NS="Specie.RefChainRegtestChain" \\
          CHAIN130_OUT="$W/$name.lean" \\
          python3 -I formal/kat/gen_chain130.py >/dev/null 2>&1 || rc=4""",
    1,
)

rep(
    "sweep-cost-comment",
    "`runOkB Tgt 0 8` costs 31 minutes and `lake env lean",
    "`runOkB Tgt 0 8` is timed in timings.tsv and `lake env lean",
    1,
)
rep(
    "sweep-prose",
    'IO.eprintln "  ---- the composed run: genesis to the TIP (~31 min) ----"',
    'IO.eprintln "  ---- the composed run: genesis to the TIP (wall in timings.tsv) ----"',
    1,
)

rep(
    "verdict-green",
    '''  say "VERDICT: GREEN — 37 fields discharged here, 3 external, 40 at 9, 2 ValidBlock STRUCTURES,"
  say "    2 Chained steps, $RUNLINE, 4 controls fired"''',
    '''  say "VERDICT: GREEN — REGTEST (depth 3, tip at height 10): 37 fields discharged here, 3 external,"
  say "    40 at 9, 2 ValidBlock STRUCTURES, 2 Chained steps, $RUNLINE, 4 controls fired"''',
    1,
)
rep(
    "verdict-incomplete",
    '''  say "VERDICT: INCOMPLETE — 37 fields discharged here, 3 external, 40 at 9, 2 ValidBlock"''',
    '''  say "VERDICT: INCOMPLETE — REGTEST (depth 3, tip at height 10): 37 fields discharged here, 3 external, 40 at 9, 2 ValidBlock"''',
    1,
)

_old_note = """say '  NOTE: chain and prev read HEADER IDENTIFIERS, so a fixture change invalidates them even when it'
say "        touches no field this lane checks. The executionRoot fix moved header 9's id and header"
say "        10's hashPrev, so prev could NOT be carried forward and was re-run. covered reads heights"
say '        only and is unaffected. Re-run the chain lane on ANY fixture change.'"""
_new_note = """say '  NOTE: chain and prev read HEADER IDENTIFIERS, so a fixture change invalidates them even when it'
say '        touches no field this lane checks; covered reads heights only. Re-run the chain lane on ANY'
say '        fixture change.'"""
rep("external-note", _old_note, _new_note, 1)

rep(
    "control-ctip-msg",
    "the needle did not match RefChainCompleteTip.lean",
    "the needle did not match RefChainRegtestCompleteTip.lean",
    1,
)

assert "costs 31 minutes" not in t, "copied mainnet timing survived"
assert "~31 min" not in t, "copied mainnet timing survived"
assert "RefChainChain130.lean" not in t, "mainnet DATA path survived"
assert "formal/instances/RefChainTip.lean" not in t, "mainnet tip path survived"
assert "docs/verification/" not in t, "stale docs/verification path survived"
assert "--extend-driver" not in t, "mainnet paper extender survived"
assert "paper: local history theorem" not in t, "mainnet paper needle survived"
assert "ci/lean/refchain_tip/check-height130.py" in t, "COVERED dropped the height-130 files"
assert "ci/lean/refchain_tip/history-local.lean" in t, "COVERED dropped history-local"
assert "ci/lean/refchain_tip/history-tip130.lean" in t, "COVERED dropped history-tip130"

open(DST, "w").write(t)
os.chmod(DST, os.stat(DST).st_mode | 0o111)
print("WROTE", DST, len(t), "chars")
