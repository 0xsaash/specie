"""Tests for what the verifier-profile freshness check may and may not ignore.

`docs/spec/tools/check_release_profile.py` rejects any source change under the pinned trees that
could reach the published reference verifier. It exempts targets outside the profile's own
recorded build command, such as other bin targets, integration tests, benches and dev scripts.
These tests pin both directions, because both failures matter: exempting too much lets a change
reach the published binary unnoticed, and exempting too little blocks unrelated work behind a
check that claims the acceptance source has drifted.
"""

import importlib.util
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKER = ROOT / "docs/spec/tools/check_release_profile.py"


def _load():
    spec = importlib.util.spec_from_file_location("check_release_profile", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ReleaseProfileScope(unittest.TestCase):
    """Checks the exemption rules of the release-profile freshness check."""
    @classmethod
    def setUpClass(cls):
        cls.m = _load()
        cls.bins = {"export_verifier_profile"}

    def test_targets_outside_the_recorded_build_are_exempt(self):
        for path in (
            "prover/fold/specie-fold/src/bin/bench_fold_prod_1024.rs",
            "prover/fold/specie-fold/src/bin/specie-proverd.rs",
            "prover/fold/specie-fold/src/bin/gen_fold_vk.rs",
            "prover/validity/src/bin/gen_conformance.rs",
            "prover/fold/specie-fold/tests/specie_profile_pin.rs",
            "prover/validity/tests/release_boundary_battery.rs",
            "prover/fold/specie-fold/benches/whatever.rs",
        ):
            with self.subTest(path=path):
                self.assertTrue(self.m.outside_recorded_build(path, self.bins))

    def test_anything_that_can_reach_the_binary_stays_pinned(self):
        for path in (
            "prover/fold/specie-fold/src/bin/export_verifier_profile.rs",
            "prover/fold/specie-fold/src/lib.rs",
            "prover/fold/specie-fold/src/config.rs",
            "prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_data.rs",
            "prover/validity/src/air/block_tx24.rs",
            "prover/fold/specie-fold/build.rs",
            "prover/fold/specie-fold/Cargo.toml",
            "prover/fold/Cargo.lock",
            "prover/fold/specie-fold/src/bin/helper/mod.rs",
            "prover/fold/with-cpu-profile.sh",
            "prover/fold/vendor/plonky2_goldibear/plonky2/tests/data.bin",
            "prover/fold/vendor/plonky2_goldibear/plonky2/benches/b.rs",
            "prover/validity/src/tests/helper.rs",
            "prover/fold/specie-fold/src/benches/inner.rs",
        ):
            with self.subTest(path=path):
                self.assertFalse(self.m.outside_recorded_build(path, self.bins))

    def test_the_exemption_follows_the_recorded_command(self):
        path = "prover/fold/specie-fold/src/bin/export_verifier_profile.rs"
        other = "prover/fold/specie-fold/src/bin/gen_fold_vk.rs"
        self.assertFalse(self.m.outside_recorded_build(path, {"export_verifier_profile"}))
        self.assertTrue(self.m.outside_recorded_build(other, {"export_verifier_profile"}))
        self.assertTrue(self.m.outside_recorded_build(path, {"gen_fold_vk"}))
        self.assertFalse(self.m.outside_recorded_build(other, {"gen_fold_vk"}))

    def test_recorded_bins_are_read_from_the_published_profile(self):
        profile = json.loads((ROOT / "docs/spec/verifier-profile.json").read_text())
        bins = self.m.recorded_bins(profile)
        self.assertTrue(bins, "the recorded build command names no --bin target")
        for name in bins:
            self.assertIn("--bin " + name, profile["build"]["command"])

    def test_a_content_pinned_overlay_exempts_one_state_and_nothing_else(self):
        import hashlib, tempfile, os
        with tempfile.TemporaryDirectory() as td:
            f = os.path.join(td, "air.rs")
            with open(f, "w") as fh:
                fh.write("const A: usize = 1;\n")
            rel = os.path.relpath(f, self.m.ROOT)
            good = hashlib.sha256(open(f, "rb").read()).hexdigest()
            paths, pinned = self.m.overlay_index([{"path": rel, "sha256": good}])
            self.assertEqual(paths, set(), "a content entry must NOT become a path exemption")
            self.assertEqual(pinned, {rel: good})

            self.assertEqual(
                self.m.production_changes([rel], set(), self.bins, pinned), set())
            with open(f, "a") as fh:
                fh.write("// an unrelated edit\n")
            self.assertEqual(
                self.m.production_changes([rel], set(), self.bins, pinned), {rel},
                "a content-pinned overlay must not exempt a DIFFERENT state of that file")
            os.remove(f)
            self.assertEqual(
                self.m.production_changes([rel], set(), self.bins, pinned), {rel},
                "a missing file is not the recorded content")

    def test_path_only_overlays_keep_their_historical_meaning(self):
        paths, pinned = self.m.overlay_index([{"path": "a.rs"}, {"path": "b.rs", "sha256": "x"}])
        self.assertEqual(paths, {"a.rs"})
        self.assertEqual(pinned, {"b.rs": "x"})
        self.assertEqual(self.m.production_changes(["a.rs"], paths, self.bins, pinned), set())

    def test_the_shipped_overlay_is_content_pinned_not_path_only(self):
        import json
        profile = json.loads((ROOT / "docs/spec/verifier-profile.json").read_text())
        for entry in profile["source_overlay"]:
            with self.subTest(path=entry["path"]):
                self.assertTrue(
                    entry.get("sha256"),
                    f"{entry['path']} is exempted by PATH, which hides every future change to it; "
                    "record a sha256 so the exemption names one reviewed state",
                )
                self.assertTrue(entry.get("reason"), "an exemption must say why")

    def test_overlays_still_apply(self):
        pinned = "prover/fold/specie-fold/src/lib.rs"
        self.assertEqual(self.m.production_changes([pinned], set(), self.bins), {pinned})
        self.assertEqual(self.m.production_changes([pinned], {pinned}, self.bins), set())


if __name__ == "__main__":
    unittest.main()
