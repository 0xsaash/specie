"""Cheap source checks for faults that compile but are expensive to diagnose later.

Covers four guards over the prover sources: network parsers must not size allocations by a count
read from the wire, word offsets must be named constants rather than arithmetic, every decided
refusal in the fold prover must record its reason, and the sample cache must check every forge
switch. It also checks that the prover pin script verifies the source tree before any build. Each
scanner has a control test showing it flags a bad example and accepts a good one.
"""

import re
import os
import subprocess
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
PARSERS = (
    "prover/validity/src/tx_wire.rs",
    "prover/fold/specie-fold/src/vk.rs",
    "prover/fold/specie-fold/src/bundle.rs",
)
COUNT_BIND = re.compile(r"\blet\s+(?:mut\s+)?(\w+)\s*=\s*[^;]*(?:\.u(?:32|64)\(\)|\.read_u(?:32|64)_le\(\))")
ALLOC = re.compile(r"(?:with_capacity|reserve)\(\s*([A-Za-z_]\w*)\s*\)")
FN = re.compile(r"\bfn\s+\w+")
WORD_OFFSET = re.compile(
    r"^\s*const\s+([A-Z][A-Z0-9_]*)\s*:\s*usize\s*=\s*"
    r"(?:(\d{1,2})\s*\*\s*(12|N2)|(12|N2)\s*\*\s*(\d{1,2}))\s*;"
)
DECIDES = re.compile(r"\breturn None\b|\breturn \{[^}]*\bNone\b")
RECORDS = re.compile(r"fold_reject_at|record_refusal")


def unbounded_allocations(source):
    """List allocations whose size comes from a count read off the wire."""
    counts = set()
    findings = []
    for line_no, line in enumerate(source.splitlines(), 1):
        if FN.search(line):
            counts.clear()
        counts.update(m.group(1) for m in COUNT_BIND.finditer(line))
        for match in ALLOC.finditer(line):
            if match.group(1) in counts:
                findings.append(f"{line_no}: allocation sized by wire count {match.group(1)}")
    return findings


def arithmetic_word_offsets(source):
    """List word-offset constants written as arithmetic instead of a named value."""
    return [f"{line_no}: {m.group(1)}" for line_no, line in enumerate(source.splitlines(), 1)
            if (m := WORD_OFFSET.match(line))]


def unnamed_refusals(source):
    """Count decided refusals and list those that do not record a reason nearby."""
    lines = source.split("\n")
    checked, silent = 0, []
    for index, line in enumerate(lines):
        if line.strip().startswith("//") or not DECIDES.search(line):
            continue
        checked += 1
        if not RECORDS.search("\n".join(lines[max(0, index - 6):index + 2])):
            silent.append(f"{index + 1}: {line.strip()[:90]}")
    return checked, silent


class SourceGuards(unittest.TestCase):
    """Source-scanning guards over the prover and fold code."""
    def test_prover_source_pin_checks_tree_and_dirty_source_before_any_build(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td); (root / 'ci').mkdir(); (root / 'prover/validity').mkdir(parents=True)
            (root / 'prover/validity/Cargo.toml').write_text('[package]\nname="fixture"\n')
            script = root / 'ci/prover_pin.sh'; script.write_text((ROOT / 'ci/prover_pin.sh').read_text())
            tree = 'a' * 40
            (root / 'ci/prover_pin.manifest').write_text('prover_source_tree\t' + tree + '\nprover_source_commit\t' + 'c' * 40 + '\n')
            tools = root / 'bin'; tools.mkdir()
            git = tools / 'git'
            git.write_text('#!/bin/sh\ncase "$*" in *HEAD:prover/validity*) echo "$FAKE_TREE";; *rev-parse*) echo "' + 'b' * 40 + '";; *status*) printf "%s" "$FAKE_DIRTY";; *) exit 2;; esac\n')
            git.chmod(0o755)
            marker = root / 'cargo-was-started'
            cargo = tools / 'cargo'; cargo.write_text('#!/bin/sh\ntouch "$CARGO_MARKER"; exit 99\n'); cargo.chmod(0o755)
            for got, dirty, expected in [(tree, '', 0), ('d' * 40, '', 1), (tree, ' M prover/validity/src/lib.rs', 1)]:
                env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ['PATH'],
                           FAKE_TREE=got, FAKE_DIRTY=dirty, CARGO_MARKER=str(marker))
                env.pop('SPECIE_PROVER_DIR', None); env.pop('SPECIE_PROVER_PREBUILT', None)
                p = subprocess.run(['bash', str(script), '--source-only'], env=env, capture_output=True, text=True)
                self.assertEqual(p.returncode, expected, p.stdout + p.stderr)
                self.assertFalse(marker.exists(), 'source-only check started Cargo')
                self.assertNotIn('linked prover .a was built', p.stdout)
            env.update(FAKE_TREE=tree, FAKE_DIRTY='')
            p = subprocess.run(['bash', str(script)], env=env, capture_output=True, text=True)
            self.assertNotEqual(p.returncode, 0, 'full pin check accepted a missing archive and failed Cargo')
            self.assertTrue(marker.exists())

    def test_sample_cache_checks_every_forge_switch(self):
        source = (ROOT / "prover/validity/src/air/block_tx24.rs").read_text()
        switches = set(re.findall(r"static\s+((?:FORGE_|ESCAPE_)\w+)", source))
        self.assertGreater(len(switches), 5)
        guard = source.split("pub fn sample_cache_pristine_for_test()", 1)[1]
        self.assertFalse(switches - set(re.findall(r"\b[A-Z_][A-Z_0-9]*\b", guard)))
        self.assertIn("crate::digest_w24::forge_ignore_caps()", guard)
        cache = (ROOT / "prover/fold/specie-fold/src/sample_cache.rs").read_text()
        self.assertIn("FORGE_FINAL_POLY_DELTA.with", cache)
        source = (ROOT / "prover/fold/specie-fold/src/testkit.rs").read_text()
        switches = set(re.findall(r"static\s+(\w*FORGE\w*)", source))
        guard = source.split("pub fn sample_cache_pristine_for_test()", 1)[1].split("pub fn wrap_composed_credit", 1)[0]
        self.assertEqual(4, len(switches))
        self.assertFalse(switches - set(re.findall(r"\b[A-Z_][A-Z_0-9]*\b", guard)))
        self.assertIn("crate::testkit::sample_cache_pristine_for_test()", cache)
        self.assertIn("!crate::wrap::wit_log::active()", cache)
        self.assertIn('var_os("SPECIE_PI_WELD_REPORT").is_none()', cache)

        gate = (ROOT / "ci/prover-gate.sh").read_text()
        self.assertRegex(gate, r"env -u SPECIE_FOLD_SAMPLE_CACHE cargo test[^\n]+durable_cache_bake_store_then_load_and_prove_dev_fri")

    def test_wire_counts_do_not_size_allocations(self):
        for relative in PARSERS:
            with self.subTest(path=relative):
                path = ROOT / relative
                self.assertTrue(path.is_file(), f"missing network parser: {relative}")
                self.assertEqual([], unbounded_allocations(path.read_text()), relative)

    def test_word_offsets_are_named(self):
        files = sorted((ROOT / "prover/fold/specie-fold/src").rglob("*.rs"))
        self.assertTrue(files, "no fold source files found")
        for path in files:
            with self.subTest(path=path.relative_to(ROOT)):
                self.assertEqual([], arithmetic_word_offsets(path.read_text()), str(path.relative_to(ROOT)))

    def test_decided_refusals_name_the_reason(self):
        path = ROOT / "prover/fold/specie-fold/src/prove.rs"
        self.assertTrue(path.is_file(), "fold prove.rs is missing")
        checked, silent = unnamed_refusals(path.read_text())
        self.assertGreater(checked, 0, "no decided refusals found; the scanner may be stale")
        self.assertEqual([], silent, "an explicit refusal would leave no reason in the test log")

    def test_wire_count_control(self):
        bad = "fn parse() { let n = c.u32(); let xs = Vec::with_capacity(n); }"
        safe = "fn parse() { let n = c.read_count(100)?; let xs = Vec::with_capacity(n); }"
        self.assertTrue(unbounded_allocations(bad))
        self.assertEqual([], unbounded_allocations(safe))

    def test_word_offset_control(self):
        self.assertTrue(arithmetic_word_offsets("const P_BURN_CONTRACT: usize = 2 * 12;"))
        self.assertEqual([], arithmetic_word_offsets("const OUT_CAP: usize = 512 * 1024;"))

    def test_refusal_control(self):
        self.assertEqual((1, ["2: return None;"]), unnamed_refusals("fn f() {\nreturn None;\n}"))
        self.assertEqual((1, []), unnamed_refusals("fn f() {\nfold_reject_at(line!());\nreturn None;\n}"))

    def test_agg_size_cap_agrees_across_p2p_cpp_rust_and_docs(self):
        cpp = (ROOT / "node/src/consensus/consensus_constants.h").read_text()
        rs = (ROOT / "prover/fold/specie-fold/src/encoding.rs").read_text()
        p2p = (ROOT / "node/src/p2p/net_processing.cpp").read_text()
        proof_spec = (ROOT / "node/specs/PROOF-HANDLING-SPEC.md").read_text()
        fold_doc = (ROOT / "prover/fold/docs/fold-prover-interface.md").read_text()

        m_cpp = re.search(r"MAX_AGG_SIZE\s*=\s*(\d+)", cpp)
        m_rs = re.search(r"pub\s+const\s+MAX_AGG_SIZE\s*:\s*usize\s*=\s*([0-9_]+)\s*;", rs)
        m_p2p = re.search(
            r"MAX_AGGPROOF_BYTES\s*=\s*static_cast<size_t>\(specie::consensus::MAX_AGG_SIZE\)\s*;",
            p2p,
        )
        m_spec = re.search(
            r"\|\s*aggregate size\s*\|[^|\n]*?(\d+)\s*KiB[^|\n]*?([0-9,]+)\s*B",
            proof_spec,
        )
        m_fold = re.search(r"`MAX_AGG_SIZE`\s*\((\d+)\s*KiB\)", fold_doc)

        self.assertIsNotNone(m_cpp, "MAX_AGG_SIZE missing in consensus_constants.h")
        self.assertIsNotNone(m_rs, "MAX_AGG_SIZE missing in encoding.rs")
        self.assertIsNotNone(m_p2p, "MAX_AGGPROOF_BYTES in net_processing.cpp must alias MAX_AGG_SIZE")
        self.assertIsNotNone(m_spec, "aggregate size row missing KiB/B value in PROOF-HANDLING-SPEC.md")
        self.assertIsNotNone(m_fold, "MAX_AGG_SIZE (N KiB) missing in fold-prover-interface.md")

        cap = int(m_cpp.group(1))
        self.assertEqual(cap, int(m_rs.group(1).replace("_", "")))
        self.assertEqual(cap, int(m_spec.group(1)) * 1024)
        self.assertEqual(cap, int(m_spec.group(2).replace(",", "")))
        self.assertEqual(cap, int(m_fold.group(1)) * 1024)


if __name__ == "__main__":
    unittest.main()
