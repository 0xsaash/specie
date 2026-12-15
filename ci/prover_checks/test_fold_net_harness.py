#!/usr/bin/env python3
"""Checks that every fold test harness pins the network domain it folds under.
A harness that witnesses the network selector, or builds a chain and folds it through the
production prover, must set the selector, place the base limbs at NET_OFF_*, and hold a named
trace-domain guard while it builds and signs its blocks. A missing piece fails silently otherwise.
A self-test mutates each guarded site (guard moved late, bound to `_`, closed scope) and requires
every mutant to be refused. Line comments are ignored when matching.
"""

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCOPE = ([ROOT / "prover/fold/specie-fold/src/testkit.rs"]
         + sorted((ROOT / "prover/fold/specie-fold/tests").glob("*.rs"))
         + sorted((ROOT / "prover/fold/specie-fold/src/bin").glob("*.rs")))
LINE_COMMENT = re.compile(r"//.*$", re.M)

DESTRUCTURE = re.compile(r"CycCanon(Direct|Classed)Targets\s*\{[^}]*\bnet_sel\b")
BUILDS_CHAIN = re.compile(r"\bmake_real_block_chain24\w*\(|\bmake_real_wots_chain24\w*\(|\bmake_one_block24\w*\(")
FOLDS_IT = re.compile(r"\bFoldProver\b|\bprove_step\b|specie_fold_prove|FoldCore::")
FN = re.compile(r"^\s*(?:pub )?(?:fn|.*\bfn) (\w+)")
GUARD_BIND = re.compile(
    r"\blet\s+(?:mut\s+)?(?!_\s*[=:])([A-Za-z_]\w*)\s*(?::[^=;]+)?=\s*"
    r"(?:[\w:]*::)?(?:fixture_trace_domain\(\)|TraceDomainGuard::set\()")
LITERAL = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'')
OBLIGATIONS = (
    ("selector", re.compile(r"net_sel\.iter\(\)[\s\S]*?set_bool_target")),
    ("base limbs", re.compile(r"\bNET_OFF_(DIRECT|CLASSED|CLASSED_NO_BRIDGE)\b")),
    ("trace domain", re.compile(r"fixture_trace_domain\(\)|TraceDomainGuard::set")),
)


def functions(text):
    """Yields (name, line, body) for each function, split at function starts."""
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(r"^\s*(?:pub )?fn \w+", l)]
    for k, i in enumerate(starts):
        end = starts[k + 1] if k + 1 < len(starts) else len(lines)
        yield re.match(r"^\s*(?:pub )?fn (\w+)", lines[i]).group(1), i + 1, "\n".join(lines[i:end])


def live_ranges(body):
    """Returns the offset ranges in which each named guard binding is in scope."""
    code = LITERAL.sub(lambda m: m.group(0)[0] + " " * (len(m.group(0)) - 2) + m.group(0)[-1], body)
    out = []
    for m in GUARD_BIND.finditer(code):
        depth, open_at = 0, -1
        for i in range(m.start() - 1, -1, -1):
            if code[i] == "}":
                depth += 1
            elif code[i] == "{":
                if depth == 0:
                    open_at = i
                    break
                depth -= 1
        if open_at < 0:
            continue
        depth, close_at = 0, len(code)
        for i in range(open_at + 1, len(code)):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                if depth == 0:
                    close_at = i
                    break
                depth -= 1
        out.append((m.end(), close_at))
    return out


def unguarded_builds(body):
    ranges = live_ranges(body)
    return [m.start() for m in BUILDS_CHAIN.finditer(body)
            if not any(a <= m.start() < b for a, b in ranges)]


def obligations(body):
    if DESTRUCTURE.search(body):
        return OBLIGATIONS
    if BUILDS_CHAIN.search(body) and FOLDS_IT.search(body):
        return OBLIGATIONS[2:]
    return ()


def check(paths, texts=None):
    """Returns the count of obligated harnesses and a list of missing obligations."""
    bad, seen = [], 0
    for p in paths:
        if texts is None and not p.exists():
            continue
        raw = texts[p] if texts is not None else p.read_text()
        text = LINE_COMMENT.sub("", raw)
        for name, line, body in functions(text):
            owed = obligations(body)
            if not owed:
                continue
            seen += 1
            missing = [what for what, rx in owed if not rx.search(body)]
            rel = p.relative_to(ROOT)
            if missing:
                bad.append(f"{rel}:{line} {name}: missing {', '.join(missing)}")
            elif "trace domain" in (w for w, _ in owed):
                for off in unguarded_builds(body):
                    bad.append(f"{rel}:{line + body.count(chr(10), 0, off)} {name}: chain built while no "
                               f"trace-domain guard is live (bind it with a name, BEFORE the build, in a scope "
                               f"that encloses it)")
    return seen, bad


def self_test(texts=None):
    """Mutates each guarded build site and requires the check to refuse every mutant."""
    paths = SCOPE if texts is None else list(texts)
    seen, bad = check(paths, texts)
    if bad or not seen:
        print("self-test: FAIL — the unmutated tree is not clean"); return 1
    if texts is None:
        texts = {p: p.read_text() for p in paths if p.exists()}
    sites, problems = 0, []
    for p, raw in texts.items():
        lines = raw.split("\n")
        code = LINE_COMMENT.sub("", raw)
        code_lines = code.split("\n")
        harness_ranges = [(line - 1, line + body.count("\n"))
                          for _, line, body in functions(code) if obligations(body)]
        for gi, gl in enumerate(code_lines):
            if not any(start <= gi < end for start, end in harness_ranges):
                continue
            if not GUARD_BIND.search(gl):
                continue
            nxt = [i for i in range(gi + 1, len(lines)) if BUILDS_CHAIN.search(code_lines[i])]
            fns = [i for i in range(gi + 1, len(lines)) if re.match(r"^\s*(?:pub )?fn \w+", code_lines[i])]
            if not nxt or (fns and fns[0] < nxt[0]):
                continue
            bi = nxt[0]
            end = next(i for i in range(bi, len(lines)) if lines[i].rstrip().endswith((";", ")")))
            ind = re.match(r"\s*", gl).group(0)
            mutants = {
                "guard moved after the build": lines[:gi] + lines[gi + 1:end + 1] + [gl] + lines[end + 1:],
                "guard bound to `_`": lines[:gi] + [re.sub(r"let\s+(?:mut\s+)?\w+", "let _", gl, count=1)] + lines[gi + 1:],
                "guard in a closed scope": lines[:gi] + [ind + "{ " + gl.strip() + " }"] + lines[gi + 1:],
            }
            sites += 1
            for what, ml in mutants.items():
                _, mbad = check([p], {p: "\n".join(ml)})
                if not any("no trace-domain guard is live" in b for b in mbad):
                    problems.append(f"{p.relative_to(ROOT)}:{gi + 1}: mutant NOT refused — {what}")
    if not sites:
        print("self-test: FAIL — no guarded build site was found to mutate"); return 1
    if problems:
        print("self-test: FAIL"); [print(f"  {x}") for x in problems]; return 1
    print(f"check_fold_net_harness self-test: {sites} guarded build sites x 3 mutations, every mutant refused ✓")
    return 0


def main():
    seen, bad = check(SCOPE)
    if not seen:
        print("check_fold_net_harness: FAIL — no harness drives the network-pinned fold; the gate is testing nothing")
        return 1
    if bad:
        print("check_fold_net_harness: FAIL — a network-pinned fold harness is incomplete:")
        for b in bad:
            print(f"  {b}")
        print("\nEach site must witness `net_sel` (via `fixture_net_row`), carry the base proof's two PIs at")
        print("`NET_OFF_*`, and hold `fixture_trace_domain()` while it BUILDS and SIGNS its blocks.")
        return 1
    print(f"check_fold_net_harness: {seen} network-pinned fold harnesses, every obligation they owe is present ✓")
    return 0


class FoldNetworkHarness(unittest.TestCase):
    """Runs the harness check and its self-test as unit tests."""
    def test_harnesses_name_the_network(self):
        self.assertEqual(0, main())

    def test_guard_lifetime_controls(self):
        self.assertEqual(0, self_test())

    def test_controls_exclude_wrapper_only_builders(self):
        path = ROOT / "prover/fold/specie-fold/src/bin/synthetic.rs"
        text = """fn fold_harness() {
    let _domain = fixture_trace_domain();
    let blocks = make_real_wots_chain24_mixed(&sizes);
    let prover = FoldProver::new(0);
}
fn wrapper_only() {
    // This function does not call FoldProver::new.
    let _domain = fixture_trace_domain();
    let blocks = make_real_wots_chain24_mixed(&sizes);
    wrap_wots_class(128, &blocks[0]);
}
"""
        self.assertEqual((1, []), check([path], {path: text}))
        self.assertEqual(0, self_test({path: text}))


if __name__ == "__main__":
    unittest.main()
