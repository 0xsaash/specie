#!/usr/bin/env python3
"""Mutation matrix for the header welds of the production classed fold step.

Targets build_cyclic_ivc_canonicity_classed in prover/fold/specie-fold/src/canonicity.rs. Each row
neutralizes one weld (connect(x, y) becomes connect(x, x), or sub(a, b) becomes sub(a, a)) and the
guard in tests/fold_step_weld_negatives.rs must then fail: with the weld gone, a validly mined
forged header proves and verifies. The guard drives prove_step directly so no native precheck
masks the weld. Audit tool, not in the gate: each mutant re-bakes the dev-FRI fold (minutes).
Run: python3 ci/mutants_fold_step.py [name-filter]; shared harness in ci/mutants_lib.py.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import ROOT, RunDir, HarnessError, baseline, cargo_test, finalize, guard_fail_verdict, main_guard, mutation_diff, require_clean, select_rows
import subprocess

FOLD = os.path.join(ROOT, "prover/fold/specie-fold")
SRC = os.path.join(FOLD, "src/canonicity.rs")
GUARD = ("fold_step_weld_negatives", "fold_step_weld_negatives_dev_fri")
# Mutations apply only after this builder: the direct lane earlier in the file
# has byte-identical welds that must stay intact.
ANCHOR = "pub fn build_cyclic_ivc_canonicity_classed("

def self_connect(x):
    """Returns the Rust statement that connects a target to itself, removing the weld."""
    return f"builder.connect({x}, {x});"

MUTANTS = [
    ("CONTROL stateRoot (header stateRoot == new_root)",
     [("builder.connect(pow_words[PW_OFF_STATEROOT + i], new_root[i]);", self_connect("pow_words[PW_OFF_STATEROOT + i]"))],
     *GUARD, "KILLED (harness self-check) — a validly-mined header with a flipped stateRoot proves without the weld", ANCHOR),
    ("ringRoot (header ringRoot == ring wrap q_new)",
     [("builder.connect(pow_words[PW_OFF_RINGROOT + i], ring_q_new[i]);", self_connect("pow_words[PW_OFF_RINGROOT + i]"))],
     *GUARD, "KILLED — the SOLE binding of the header ringRoot to the proven ring transition", ANCHOR),
    ("executionRoot (header executionRoot == block op-digest)",
     [("builder.connect(pow_words[PW_OFF_EXECROOT + i], op_digest[i]);", self_connect("pow_words[PW_OFF_EXECROOT + i]"))],
     *GUARD, "KILLED — the SOLE in-circuit binding of the header executionRoot (the native EXIT guard does not run on prove_step)", ANCHOR),
    ("baseFee (header baseFee == selected-class PI_FEE)",
     [("builder.connect(pow_words[PW_OFF_BASEFEE + i], acc);", "builder.connect(acc, acc);")],
     *GUARD, "KILLED — the SOLE binding of the header baseFee to the block's PI_FEE (the parent base-fee rule lives in the block AIR; this weld is what ties the header to it)", ANCHOR),
    ("hashPrev entering weld (id_in − header hashPrev == 0)",
     [("let delta = builder.sub(id_in, pow_words[PW_OFF_HASHPREV + g]);", "let delta = builder.sub(id_in, id_in);")],
     *GUARD, "KILLED — the SOLE in-circuit chaining of a block to its parent's identifier (the ABI/fold precheck does not run on prove_step)", ANCHOR),
    ("height limbs (block PI_HEIGHT == canonical bits of new_height)",
     [("crate::gadgets::c_bind_height_limbs(&mut builder, &hcanon_bits, h_lo, h_hi);",
       "crate::gadgets::c_bind_height_limbs_field_only_for_test(&mut builder, new_height, h_lo, h_hi);")],
     "height_limb_alias_lane", "height_limb_alias_rejected_at_the_lane_dev_fri",
     "KILLED — with the FIELD reconstruction in place of the canonical-bit binding, the h + p limb alias PROVES "
     "(the alias is field-equivalent to the real height, so only a bit binding can reject it)", ANCHOR),
    ("bridgeRoot (header bridgeRoot == c_bridge_fold_weld output)",
     [("builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], bridge_root[i]);", self_connect("pow_words[PW_OFF_BRIDGEROOT + i]"))],
     *GUARD, "KILLED — the SOLE binding of the header bridgeRoot to the folded registry/nullifier roots + op digest", ANCHOR),
    ("ring leaf_new (this block's coinbase → ring leaf)",
     [("builder.connect(ring_leaf_new[i], leaf_new_fold[i]);", self_connect("leaf_new_fold[i]"))],
     *GUARD, "KILLED — the SOLE binding of the ring wrap's inserted leaf to the block's coinbase commitment(s); without it a ring wrap for ANY leaf folds", ANCHOR),
    ("rulesVersion low limb (pow_words[PW_OFF_RULESVERSION] == RULES_VERSION & 0xFFFF)",
     [("c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION], RULES_VERSION & 0xFFFF);", "let _ = (pow_words[PW_OFF_RULESVERSION], RULES_VERSION & 0xFFFF);")],
     *GUARD, "KILLED — a validly mined header naming rulesVersion 1 proves without the low-limb pin", ANCHOR),
    ("rulesVersion high limb (pow_words[PW_OFF_RULESVERSION + 1] == RULES_VERSION >> 16)",
     [("c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION + 1], RULES_VERSION >> 16);", "let _ = (pow_words[PW_OFF_RULESVERSION + 1], RULES_VERSION >> 16);")],
     *GUARD, "KILLED — a header with the high limb set (2 + 2^16) proves without the high-limb pin (the re-label a low-only pin admits)", ANCHOR),
    ("ring slot == new_height mod 2^depth",
     [("builder.connect(ring_slot, slot_expected);", "builder.connect(slot_expected, slot_expected);")],
     *GUARD, "KILLED — a ring wrap of the honest coinbase at another height's slot proves without the weld (early maturation)", ANCHOR),
    ("entering root == agg.r_latest (header-root continuity)",
     [("let delta = builder.sub(r_in, old_root[i]);", "let delta = builder.sub(r_in, r_in);")],
     *GUARD, "KILLED — a block-2 wrap entering a diverged tree folds onto agg(1) without the weld", ANCHOR),
    ("matured leaf == popped ring slot leaf_old",
     [("builder.connect(ring_leaf_old[i], leaf_old_fold[i]);", self_connect("leaf_old_fold[i]"))],
     "bridge_regtest_maturation_fold", "regtest_chain_folds_statelessly_and_matures_at_block_9_dev_fri",
     "KILLED — the ISOLATING forged-preimage negative (a matured coin the ring did not pop; ring wrap and header honest) proves without the weld", ANCHOR),
    ("formatVersion low limb (pow_words[PW_OFF_NVERSION] == FORMAT_VERSION & 0xFFFF)",
     [("c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF);", "let _ = (pow_words[PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF);")],
     *GUARD, "KILLED — a validly mined header naming formatVersion 2 proves without the low-limb pin", ANCHOR),
    ("formatVersion high limb (pow_words[PW_OFF_NVERSION + 1] == FORMAT_VERSION >> 16)",
     [("c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION + 1], FORMAT_VERSION >> 16);", "let _ = (pow_words[PW_OFF_NVERSION + 1], FORMAT_VERSION >> 16);")],
     *GUARD, "KILLED — a header with the high limb set proves without the high-limb pin", ANCHOR),
    ("preprocessed commitment pin (sel_witnessed == sel_canonical, the selected class's canonical table)",
     [("builder.connect(sel_witnessed, sel_canonical);", "let _ = (sel_witnessed, sel_canonical);")],
     "preprocessed_pin_negative", "rogue_preprocessed_table_is_a_witness_conflict",
     "KILLED — a block over a rogue preprocessed table folds without the pin (the recursion then trusts a witnessed selector table)", ANCHOR),
]

def restore():
    """Reverts the mutated source with git checkout."""
    subprocess.run(["git", "checkout", "--", SRC], cwd=ROOT, check=True)

def apply(pairs, anchor):
    """Applies each replacement after the anchor; false if the anchor or a find string is absent."""
    s = open(SRC).read()
    start = s.find(anchor)
    if start < 0:
        return False
    for find, repl in pairs:
        j = s.find(find, start)
        if j < 0:
            return False
        s = s[:j] + repl + s[j + len(find):]
    open(SRC, "w").write(s)
    return True

def main():
    selected = select_rows(MUTANTS, sys.argv)
    require_clean([SRC])
    rd = RunDir("fold_step")
    restore()
    for tf, fn in sorted({(e[2], e[3]) for e in selected}):
        baseline(f"guard {tf}::{fn}", lambda log, tf=tf, fn=fn: cargo_test(FOLD, tf, fn, log), rd)
    rows = []
    for name, pairs, tf, fn, exp, anchor in selected:
        slug = rd.slug(name)
        row = {"name": name, "expected": exp, "logs": [], "diff": None}
        if not apply(pairs, anchor):
            restore()
            row.update(verdict="APPLY-ERR", detail="a find string (or the classed anchor) is absent from canonicity.rs"); rows.append(row)
            print(f"  {name:60} -> APPLY-ERR", flush=True); continue
        row["diff"] = rd.write(f"{slug}.diff", mutation_diff(SRC))
        guard = cargo_test(FOLD, tf, fn, os.path.join(rd.path, f"{slug}.guard.log"))
        row["logs"].append(guard.log)
        restore()
        if guard.status == "PASS":
            v, d = "SURVIVED", guard.detail
        elif guard.status == "FAIL":
            v, d = guard_fail_verdict(guard, broken_marker="control: the honest", broken_detail="the honest header no longer folds")
        else:
            v, d = guard.status, guard.detail
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {name:60} -> {v}", flush=True)
    return finalize("fold_step", rows, rd, "FOLD-STEP HEADER-WELD MUTATION MATRIX", expected_rows=[e[0] for e in MUTANTS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
