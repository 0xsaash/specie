"""Tests for the worker build cache (build_cache.py): saved outputs restore as real directories,
test results are never restored as current evidence, caches are keyed by compiler and checkout,
dirty or symlinked restore targets are rejected, and the cache cannot live inside the checkout.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "build_cache.py"
spec = importlib.util.spec_from_file_location("build_cache", SCRIPT)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class BuildCache(unittest.TestCase):
    """Checks build cache save, restore, isolation and rejection rules."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.work = self.base / "checkout"
        self.work.mkdir()
        self.root = self.base / "cache"
        self.saved = cache.location(self.work, self.root, {"compiler": "a"})

    def put(self, name, content="object"):
        p = self.work / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)
        return p

    def test_save_survives_checkout_cleanup_and_restores_real_directories(self):
        self.put("build/object.o")
        self.put("prover/validity/target/release/test-binary")
        source = self.put("node/source.cpp", "source")
        self.assertEqual(cache.transfer("save", self.work, self.saved), 2)
        self.assertFalse((self.work / "build").exists())
        self.assertEqual(source.read_text(), "source")
        self.assertEqual(cache.transfer("restore", self.work, self.saved), 2)
        self.assertFalse((self.work / "build").is_symlink())
        self.assertEqual((self.work / "build/object.o").read_text(), "object")
        self.assertTrue((self.work / "prover/validity/target/release/test-binary").is_file())

    def test_results_are_not_restored_as_current_evidence(self):
        self.put("build/object.o")
        for name in ("ctest-results.xml", "ctest-shard.json", "Testing/Temporary/LastTest.log"):
            self.put("build/" + name, "old result")
        cache.transfer("save", self.work, self.saved)
        cache.transfer("restore", self.work, self.saved)
        self.assertTrue((self.work / "build/object.o").exists())
        self.assertFalse((self.work / "build/ctest-results.xml").exists())
        self.assertFalse((self.work / "build/ctest-shard.json").exists())
        self.assertFalse((self.work / "build/Testing").exists())

    def test_new_compiler_and_checkout_use_separate_caches(self):
        self.put("build/object.o")
        cache.transfer("save", self.work, self.saved)
        other = cache.location(self.work, self.root, {"compiler": "b"})
        self.assertNotEqual(other, self.saved)
        self.assertEqual(cache.transfer("restore", self.work, other), 0)
        self.assertNotEqual(cache.location(self.base / "other", self.root, {"compiler": "a"}), self.saved)

    def test_dirty_restore_and_symlinks_are_rejected(self):
        self.put("build/object.o")
        cache.transfer("save", self.work, self.saved)
        self.put("build/current.o")
        with self.assertRaises(ValueError):
            cache.transfer("restore", self.work, self.saved)
        import shutil
        shutil.rmtree(self.work / "build")
        (self.work / "build").symlink_to(self.base / "outside")
        with self.assertRaises(ValueError):
            cache.transfer("restore", self.work, self.saved)

    def test_cache_cannot_be_inside_checkout(self):
        with self.assertRaises(ValueError):
            cache.location(self.work, self.work / "cache", {})

    def test_updated_outputs_replace_previous_saved_outputs(self):
        self.put("build/object.o", "old")
        cache.transfer("save", self.work, self.saved)
        self.put("build/object.o", "new")
        cache.transfer("save", self.work, self.saved)
        cache.transfer("restore", self.work, self.saved)
        self.assertEqual((self.work / "build/object.o").read_text(), "new")


if __name__ == "__main__":
    unittest.main()
