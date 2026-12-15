#!/usr/bin/env python3
"""Mutation testing for the in-circuit STARK verifier (wrap.rs::verify_membership_block_proof_with_pi).

Audit tool, not part of the gate. Each row changes one part of the verifier and runs every test in
tests/wrap_verifier_negatives.rs and tests/wrap_r8_binding_gate.rs against it. Each test asserts an
honest control and then a named rejection of one perturbed witness, so a test that fails under a
mutant is a forged input the mutant accepted. A row is:
  KILLED    its designated guard (or, for *, any negative) accepted its forged input;
  SURVIVED  every negative still rejected, so no test isolates that connection.
  covered:honest-control  the mutant breaks completeness: the honest wrap fails to prove.

SURVIVED describes the negatives, not the connection: a connection can be necessary for soundness
yet survive because each single-value perturbation is also caught downstream. The per-row log
records every test that flipped, not only the designated one.

Run: python3 ci/mutants_fold_wrap.py [name-filter]   (release build; each row rebuilds the crate)
"""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import (ROOT, KILL_EVIDENCE, RunDir, HarnessError, finalize, main_guard, mutation_diff,
                         require_clean, select_rows)

FOLD = os.path.join(ROOT, "prover/fold/specie-fold")
SRC = os.path.join(FOLD, "src/wrap.rs")
TEST_FILES = ("wrap_verifier_negatives", "wrap_r8_binding_gate")
CONTROL_TEST = "honest_membership_wrap_proves_and_verifies"
ANCHOR = "pub fn verify_membership_block_proof_with_pi("

def edit(find):
    return (find, neutral(find))

def swap(find, repl):
    return (find, repl)

def neutral(find):
    """Builds the neutralised form of a connect or assert_zero line that keeps its operands in use."""
    m = re.fullmatch(r"builder\.(connect(?:_extension|_subext)?(?:::<[A-Za-z0-9_]+>)?)\((.+), (.+)\);", find)
    if m:
        return f"builder.{m.group(1)}({m.group(2)}, {m.group(2)});"
    m = re.fullmatch(r"builder\.assert_zero\((.+)\);", find)
    if m:
        return f"let _ = {m.group(1)};"
    raise ValueError(f"no neutral form for {find!r}")

MUTANTS = [
    ("CONTROL query index == Fiat-Shamir output", [edit("builder.connect(idx_acc, idx_wit);")], "forged_query_index_is_rejected",
     "KILLED (harness self-check) — the witnessed index enters the circuit only through this connection"),
    ("grinding (low pow bits == 0)", [edit("builder.assert_zero(b.target);")], "unground_pow_witness_is_rejected",
     "KILLED — a proof ground at zero bits is consistent everywhere else. (A perturbed witness on an honest "
     "proof is NOT a guard for this row: it is absorbed before the query indices are sampled, so the "
     "query-index connection rejects it with this check removed.)"),
    ("FRI commit-phase Merkle root == witnessed commitment", [edit("builder.connect(node[i], cp_commit_ts[li][i]);")],
     "forged_fri_sibling_is_rejected",
     "KILLED — a forged sibling changes only the climb this connection terminates"),
    ("trace input-opening Merkle root == trace commitment", [edit("builder.connect(node[i], trace_commit_t[i]);")],
     "trace_row_alpha_kernel_is_rejected",
     "KILLED — a row moved along the pcs_alpha kernel leaves the reduced opening unchanged. (The single-cell "
     "forged input opening is not a guard for this row: it also enters the reduced opening.)"),
    ("preprocessed input-opening Merkle root == preprocessed commitment", [edit("builder.connect(pnode[i], preproc_commit_t[i]);")],
     "preprocessed_row_alpha_kernel_is_rejected",
     "KILLED — on WideSelAir (eight preprocessed columns) a row moved along the pcs_alpha kernel leaves the reduced "
     "opening unchanged. The membership AIR's one-cell preprocessed row has no nonzero kernel."),
    ("quotient input-opening Merkle root == quotient commitment", [edit("builder.connect(qnode[i], quot_commit_t[i]);")],
     "quotient_row_alpha_kernel_is_rejected",
     "KILLED — a quotient row moved along the pcs_alpha kernel leaves the reduced opening and the OOD equation unchanged"),
    ("FRI fold chain output == final polynomial", [edit("builder.connect_subext::<D_INNER>(folded_eval_t, final_poly_t);")],
     "forged_final_polynomial_is_rejected",
     "KILLED — a proof whose committed final polynomial its folds do not reach, with every other value consistent "
     "with its transcript (the p3-fri `test-forge` seam). An honest-proof perturbation does not isolate this connection."),
    ("AIR OOD: folded constraints * inv_zeroifier == quotient(zeta)", [edit("builder.connect_subext::<D_INNER>(lhs, quotient_t);")],
     "openings_that_miss_the_enforced_constraints_are_rejected",
     "KILLED — openings that miss the enforced constraints are genuine for FRI, so only the OOD equation rejects them. "
     "The forged opened value also fails the FRI reduced opening, so it does not isolate this connection."),
    ("fold drops the first constraint", [swap("for c in constraints {", "for c in constraints.iter().skip(1) {")], "*",
     "covered:honest-control — the folded value no longer matches the honest quotient at zeta"),
    ("fold drops the last constraint", [swap("for c in constraints {", "for c in constraints[..constraints.len() - 1].iter() {")], "*",
     "covered:honest-control — the folded value no longer matches the honest quotient at zeta"),
    ("fold drops the alpha weighting", [swap("let scaled = builder.mul_subext::<D_INNER>(acc, alpha_t);", "let scaled = acc;")], "*",
     "covered:honest-control — an unweighted sum is not the folded value the quotient was built from"),
    ("first-row selector reads the last-row selector", [swap("is_first_row: is_first_t,", "is_first_row: is_last_t,")], "*",
     "covered:honest-control — the leaf constraint is evaluated under the wrong selector"),
    ("transition selector forced to one", [swap("is_transition: is_transition_t,", "is_transition: one_ext,")], "*",
     "covered:honest-control — the transition constraints are evaluated without their selector"),
    ("next-row openings read the local row", [swap("let main_next: Vec<SubextTarget<D_INNER>> = trace_next_t.clone();",
                                                      "let main_next: Vec<SubextTarget<D_INNER>> = trace_local_t.clone();")], "r8_reads_the_reduced_openings_targets",
     "KILLED — the binding gate refuses reading the local row as its next row (it also breaks the honest control: "
     "the transition constraints compare a row with itself)"),
    ("public values zeroed", [swap("builder.convert_to_subext::<D_INNER>(pt)", "{ let ze = builder.zero(); builder.convert_to_subext::<D_INNER>(ze) }")], "*",
     "covered:honest-control — the leaf and root constraints compare against zero"),
    ("reads an unbound copy of the local openings", [swap("let main_local: Vec<SubextTarget<D_INNER>> = trace_local_t.clone();",
        "let main_local: Vec<SubextTarget<D_INNER>> = ov.trace_local.iter().map(|&e| wit_subext(builder, pw, e)).collect();")],
     "r8_reads_the_reduced_openings_targets",
     "KILLED — by the source binding gate. No PROVING test can see it: the copy holds the honest openings, so the "
     "honest proof passes, and every forged opening is still rejected through the reduced opening (measured "
     "SURVIVED at 6dde28d2 before the gate existed)."),
]

TEST_LINE = re.compile(r"^test (\w+) \.\.\. (ok|FAILED|ignored)$", re.M)
SUMMARY = re.compile(r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed", re.M)

def run_file(log_path):
    # --no-fail-fast: cargo stops at the first failing test binary, and a mutant is EXPECTED to fail one
    cmd = ["cargo", "test", "--release", "--no-fail-fast"] + [a for f in TEST_FILES for a in ("--test", f)]
    p = subprocess.run(cmd, cwd=FOLD, capture_output=True, text=True)
    out = p.stdout + p.stderr
    with open(log_path, "w") as f:
        f.write(f"$ {' '.join(cmd)}\n[exit {p.returncode}]\n{out}")
    if re.search(r"^error(\[E\d+\])?: ", out, re.M) and "could not compile" in out:
        return {}, "BUILDFAIL"
    if len(SUMMARY.findall(out)) != len(TEST_FILES):
        return {}, "INFRA"
    blocks = dict(re.findall(r"^---- (\w+) stdout ----\n(.*?)(?=^---- \w+ stdout ----|^failures:\s*$)", out, re.M | re.S))
    res = {}
    for name, st in TEST_LINE.findall(out):
        if st == "ok":
            res[name] = "ok"
        elif st == "FAILED":
            b = blocks.get(name, "")
            if "control: the honest" in b:
                res[name] = "CONTROL-FAILED-CONFLICT" if "WitnessConflict" in b else "CONTROL-FAILED"
            else:
                res[name] = "KILLED" if KILL_EVIDENCE in b else "FAILED"
        else:
            res[name] = "ignored"
    return res, "RAN"

def restore():
    subprocess.run(["git", "checkout", "--", SRC], cwd=ROOT, check=True)

def apply(find, repl):
    s = open(SRC).read()
    a = s.find(ANCHOR)
    b = s.find("\npub fn ", a + len(ANCHOR))
    if a < 0 or s.count(find, a, b) != 1:
        return False
    j = s.index(find, a, b)
    open(SRC, "w").write(s[:j] + repl + s[j + len(find):])
    return True

def main():
    selected = select_rows(MUTANTS, sys.argv)
    require_clean([SRC])
    rd = RunDir("fold_wrap")
    restore()
    base, st = run_file(os.path.join(rd.path, "00_baseline.log"))
    print(f"  baseline -> {st} {base}", flush=True)
    if st != "RAN" or not base or any(v != "ok" for v in base.values()) or CONTROL_TEST not in base:
        raise HarnessError(f"the negatives file does not pass on the unmutated tree ({st}, {base})")
    rows = []
    for name, pairs, guard, exp in selected:
        (find, repl), = pairs
        slug = rd.slug(name)
        row = {"name": name, "expected": exp, "logs": [], "diff": None, "guard": guard}
        if not apply(find, repl):
            restore()
            row.update(verdict="APPLY-ERR", detail="the find string is absent from (or repeated in) the verifier"); rows.append(row)
            print(f"  {name:60} -> APPLY-ERR", flush=True); continue
        row["diff"] = rd.write(f"{slug}.diff", mutation_diff(SRC))
        log = os.path.join(rd.path, f"{slug}.log")
        res, st = run_file(log)
        row["logs"].append(log)
        restore()
        kills = sorted(t for t, v in res.items() if v == "KILLED")
        errs = sorted(t for t, v in res.items() if v in ("FAILED", "CONTROL-FAILED", "CONTROL-FAILED-CONFLICT"))
        row["killed_by"] = kills
        ctl = sorted(t for t, v in res.items() if v == "CONTROL-FAILED-CONFLICT")
        if st != "RAN":
            v, d = st, "no verdict"
        elif any(res[t] == "FAILED" for t in errs) or any(res[t] == "CONTROL-FAILED" for t in errs):
            v, d = "GUARD-ERR", f"failed without kill evidence or attributable control failure: {errs}"
        elif (guard == "*" and kills) or guard in kills:
            v, d = "KILLED", f"killed by {kills}" + (f"; also breaks the honest control in {len(ctl)} test(s)" if ctl else "")
        elif res.get(CONTROL_TEST) == "CONTROL-FAILED-CONFLICT" and set(errs) == set(ctl):
            v, d = "covered:honest-control", f"the honest wrap is rejected by a witness conflict in {len(ctl)} test(s)"
        elif errs:
            v, d = "BROKEN-COMPLETENESS", f"control failures without the honest test's witness conflict: {errs}"
        else:
            v, d = "SURVIVED", f"every negative still rejects (other kills: {kills or 'none'})"
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {name:60} -> {v}  {d}", flush=True)
    return finalize("fold_wrap", rows, rd, "WRAP-VERIFIER CONNECTION MUTATION MATRIX", expected_rows=[e[0] for e in MUTANTS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
