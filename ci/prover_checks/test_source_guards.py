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
RECORDS = re.compile(r"fold_reject_at|fold_transient_at|record_refusal")
WEAK_HEIGHT_CALL = re.compile(r"\bc_bind_height_limbs_field_only_for_test\s*\(")
WEAK_HEIGHT_INLINE = re.compile(
    r"PI_HEIGHT[\s\S]{0,300}?(?:mul_add\([^;]*two16|two16[^;]*mul_add)"
    r"|(?:1\s*<<\s*16|65536)[\s\S]{0,300}?PI_HEIGHT[\s\S]{0,200}?mul_add"
)
LEGACY_CANONICITY_BUILDERS = (
    "build_cyclic_ivc_transition_bridge_n12",
    "build_cyclic_ivc_transition_n12",
    "build_cyclic_ivc_canonicity_direct",
)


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


def weak_height_bindings(source):
    """Detect both named and inline modulo-p field-only PI_HEIGHT reconstructions."""
    stripped = "\n".join(l.split("//")[0] for l in source.splitlines())
    hits = []
    for m in WEAK_HEIGHT_CALL.finditer(stripped):
        line_no = stripped[:m.start()].count("\n") + 1
        hits.append(f"{line_no}: named field-only height twin")
    for m in WEAK_HEIGHT_INLINE.finditer(stripped):
        line_no = stripped[:m.start()].count("\n") + 1
        hits.append(f"{line_no}: inline field-only PI_HEIGHT reconstruction")
    return hits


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

    def test_production_fold_has_no_weak_height_binding(self):
        fold_src = ROOT / "prover/fold/specie-fold/src"
        canon = (fold_src / "canonicity.rs").read_text()
        classed = canon.split("pub fn build_cyclic_ivc_canonicity_classed(", 1)[1]
        self.assertEqual([], weak_height_bindings(classed), "production classed step has weak height binding")
        for rel in ("fold_core.rs", "prove.rs", "vk.rs", "pipeline.rs", "abi.rs"):
            self.assertEqual([], weak_height_bindings((fold_src / rel).read_text()), rel)
        # The three legacy unclassed builders in canonicity.rs (and vk::derive_fold_fixed_point,
        # which wraps the direct demo builder) carry inline field-only height copies; ensure no
        # production fold module calls any of them.
        prod_only = ("fold_core.rs", "prove.rs", "pipeline.rs", "abi.rs")
        for rel in prod_only:
            text = "\n".join(l.split("//")[0] for l in (fold_src / rel).read_text().splitlines())
            for legacy in LEGACY_CANONICITY_BUILDERS + ("derive_fold_fixed_point",):
                calls = re.findall(rf"(?<!fn )\b{legacy}\s*\(", text)
                self.assertEqual([], calls, f"{rel} calls legacy builder {legacy}")
        for legacy in LEGACY_CANONICITY_BUILDERS + ("derive_fold_fixed_point",):
            calls = re.findall(rf"(?<!fn )\b{legacy}\s*\(", classed)
            self.assertEqual([], calls, f"build_cyclic_ivc_canonicity_classed calls legacy builder {legacy}")

    def test_weak_height_binding_control(self):
        bad_named = "c_bind_height_limbs_field_only_for_test(&mut b, h, lo, hi);"
        bad_inline = (
            "let two16 = builder.constant(KoalaBear::from_canonical_u32(1 << 16));\n"
            "let ph = specie_prover::air::block_tx24::PI_HEIGHT;\n"
            "let recon = builder.mul_add(block.public_inputs[ph + 1], two16, block.public_inputs[ph]);\n"
            "builder.connect(recon, new_height);\n"
        )
        safe = (
            "let ph = specie_prover::air::block_tx24::PI_HEIGHT;\n"
            "crate::gadgets::c_bind_height_limbs(&mut builder, &hcanon_bits, h_lo, h_hi);\n"
        )
        self.assertTrue(weak_height_bindings(bad_named))
        self.assertTrue(weak_height_bindings(bad_inline))
        self.assertEqual([], weak_height_bindings(safe))

    def test_cpp_block_format_version_matches_spec_and_rust(self):
        spec = (ROOT / "docs/spec/specie-data-structures-spec.tex").read_text()
        rust = (ROOT / "prover/validity/src/header.rs").read_text()
        cpp = (ROOT / "node/src/chainstate/validation.hpp").read_text()
        m_spec = re.search(r"\\newcommand\{\\specFormatVersion\}\{(\d+)\}", spec)
        m_rust = re.search(r"pub const FORMAT_VERSION: u32 = (\d+);", rust)
        m_cpp = re.search(r"static constexpr int32_t BLOCK_FORMAT_VERSION = (\d+);", cpp)
        self.assertIsNotNone(m_spec)
        self.assertIsNotNone(m_rust)
        self.assertIsNotNone(m_cpp)
        self.assertEqual(m_spec.group(1), m_rust.group(1))
        self.assertEqual(m_spec.group(1), m_cpp.group(1))

    def test_reserved_bridge_lock_rejects_not_raised(self):
        pat = re.compile(
            r"\breturn\s+Reject::(?:BridgeLockChainIdMismatch|BridgeLockFieldsInV1|BridgeLockMalformedCommitment)\b"
        )
        hits = []
        for d in ("node/consensus", "node/src"):
            for path in sorted((ROOT / d).rglob("*")):
                if path.suffix not in (".h", ".hpp", ".cpp"):
                    continue
                for lineno, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
                    code = line.split("//", 1)[0]
                    if pat.search(code):
                        hits.append(f"{path.relative_to(ROOT)}:{lineno}: {code.strip()}")
        self.assertEqual([], hits, "reserved bridge-lock Reject ordinals (19/21/22) must never be raised by node code")

    def test_cpp_and_rust_fork_schedules_match_entry_by_entry(self):
        rust = (ROOT / "prover/validity/src/signing_domain.rs").read_text()
        cpp = (ROOT / "node/consensus/signing_domain.hpp").read_text()

        def parse_rust_pairs(pattern):
            m = re.search(pattern, rust)
            self.assertIsNotNone(m, f"missing Rust schedule: {pattern}")
            return [(int(h), int(f)) for h, f in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", m.group(1))]

        def parse_cpp_pairs(name):
            m = re.search(rf"FORK_SCHEDULE_{name}\[\]\s*=\s*\{{(.*?)\}};", cpp, re.S)
            self.assertIsNotNone(m, f"missing C++ schedule: FORK_SCHEDULE_{name}")
            return [(int(h), int(f)) for h, f in re.findall(r"\{\s*(\d+)\s*,\s*(\d+)\s*\}", m.group(1))]

        for cpp_name, rs_pat in [
            ("MAINNET", r"Network::Mainnet\s*=>\s*&\[([^\]]+)\]"),
            ("TESTNET", r"Network::Testnet\s*=>\s*&\[([^\]]+)\]"),
            ("REGTEST", r"Network::Regtest\s*=>\s*&\[([^\]]+)\]"),
            ("TEST_ACTIVATION", r"TEST_SCHEDULE_WITH_ACTIVATION[^=]+=\s*&\[([^\]]+)\]"),
        ]:
            rs_entries = parse_rust_pairs(rs_pat)
            cpp_entries = parse_cpp_pairs(cpp_name)
            self.assertTrue(rs_entries, cpp_name)
            self.assertEqual(rs_entries, cpp_entries, f"fork schedule drift on {cpp_name}")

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

    def test_release_proof_cap_agrees_across_cpp_and_rust(self):
        cpp = (ROOT / "node/src/tx/transaction.hpp").read_text()
        vk_rs = (ROOT / "prover/fold/specie-fold/src/vk.rs").read_text()
        tx_rs = (ROOT / "prover/validity/src/tx_wire.rs").read_text()
        rel_rs = (ROOT / "relayer/src/wire.rs").read_text()
        fuzz_sh = (ROOT / "ci/release_batch_fuzz.sh").read_text()
        m_cpp = re.search(r"MAX_RELEASE_PROOF_BYTES\s*=\s*1u?\s*<<\s*(\d+)", cpp)
        m_vk = re.search(r"MAX_WRAP_PROOF_BYTES:\s*usize\s*=\s*1\s*<<\s*(\d+)", vk_rs)
        m_tx = re.search(r"MAX_RELEASE_PROOF_BYTES:\s*usize\s*=\s*1\s*<<\s*(\d+)", tx_rs)
        m_rel = re.search(r"MAX_RELEASE_PROOF_BYTES:\s*usize\s*=\s*1\s*<<\s*(\d+)", rel_rs)
        self.assertIsNotNone(m_cpp, "MAX_RELEASE_PROOF_BYTES shift not found in transaction.hpp")
        self.assertIsNotNone(m_vk, "MAX_WRAP_PROOF_BYTES shift not found in vk.rs")
        self.assertIsNotNone(m_tx, "MAX_RELEASE_PROOF_BYTES shift not found in tx_wire.rs")
        self.assertIsNotNone(m_rel, "MAX_RELEASE_PROOF_BYTES shift not found in relayer/src/wire.rs")
        shifts = {int(m_cpp.group(1)), int(m_vk.group(1)), int(m_tx.group(1)), int(m_rel.group(1))}
        self.assertEqual(len(shifts), 1, f"release proof cap shifts disagree across C++/Rust/relayer: {shifts}")
        expected_wire_cap = 4 + 32 * 152 + 4 + (1 << int(m_cpp.group(1))) + 4 + (1 << 18) + 240
        self.assertIn(f"MAX_LEN=$(({expected_wire_cap} + 1))", fuzz_sh,
                      "ci/release_batch_fuzz.sh MAX_LEN must track MAX_RELEASE_BATCH_WIRE_BYTES")

    def test_rebake_unsets_sample_cache(self):
        rebake = (ROOT / "ci/rebake.sh").read_text()
        self.assertIn("unset SPECIE_FOLD_SAMPLE_CACHE", rebake)
        self.assertIn("env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 \"$BIN/gen_fold_vk\"", rebake)
        self.assertIn("env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 \"$BIN/gen_aggregate_kats\"", rebake)
        self.assertIn("env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 \"$BIN/gen_release_accept_kats\"", rebake)

    def test_conformance_generators_use_batch_release_envelope(self):
        gc = (ROOT / "prover/validity/src/bin/gen_conformance.rs").read_text()
        br = (ROOT / "prover/validity/src/bridge_register.rs").read_text()
        self.assertIn("bridge_verify::BATCH_WIDTH", gc)
        self.assertIn("bridge_verify::BATCH_WRAP_NUM_PIS", gc)
        self.assertNotIn("bridge_verify::WIDTH", gc)
        self.assertNotIn("bridge_verify::NUM_PIS", gc)
        self.assertIn("bridge_verify::BATCH_WIDTH", br)
        self.assertIn("bridge_verify::BATCH_WRAP_NUM_PIS", br)
        self.assertNotIn("bridge_verify::WIDTH", br)
        self.assertNotIn("bridge_verify::NUM_PIS", br)

    def test_rebake_stamp_excludes_outputs_and_checks_reachability(self):
        stamp = (ROOT / "ci/rebake_stamp.sh").read_text()
        self.assertIn("BAKE_OUTPUT_EXCLUDES", stamp)
        self.assertIn("':!conformance/'", stamp)
        self.assertIn("git merge-base --is-ancestor", stamp)
        self.assertIn('DIRTY_JSON=\'"unknown"\'', stamp)
        land = (ROOT / "ci/rebake_land.sh").read_text()
        self.assertIn("git merge-base --is-ancestor \"$STAMP_COMMIT\" HEAD", land)
        self.assertNotIn("bash ci/rebake_stamp.sh", land)


if __name__ == "__main__":
    unittest.main()
