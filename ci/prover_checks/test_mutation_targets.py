"""Checks that every mutation-matrix row still finds the source text it edits.
The mutation scripts (ci/mutants_*.py) each list edits that break a proof or node source file.
A row whose target text has drifted would silently test nothing, so this test loads every
matrix, resolves each edit's file, and asserts the text to change is present. It also checks
the three accepted edit shapes (delete, replace, replace in another file).
"""

import importlib.util
import unittest
from pathlib import Path
from types import SimpleNamespace


ROOT = Path(__file__).resolve().parents[2]


def rows_of(module):
    source = getattr(module, "SRC", None) or getattr(module, "AIR", None)
    for name, edits, *_ in getattr(module, "MUTANTS", []):
        for edit in edits:
            if isinstance(edit, str):
                yield name, source, edit
            elif len(edit) == 2:
                yield name, source, edit[0]
            elif len(edit) == 3 and isinstance(edit[0], str) and edit[0].endswith(".rs"):
                yield name, edit[0], edit[1]
            else:
                yield name, source, edit[0]


class MutationTargets(unittest.TestCase):
    def test_every_mutation_target_exists(self):
        scripts = sorted(path for path in (ROOT / "ci").glob("mutants_*.py")
                         if path.name != "mutants_lib.py")
        self.assertTrue(scripts, "no mutation matrices found")
        total = 0
        for script in scripts:
            with self.subTest(matrix=script.name):
                spec = importlib.util.spec_from_file_location(script.stem, script)
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                names = [entry[0] for entry in getattr(module, "MUTANTS", [])]
                self.assertEqual(len(names), len(set(names)),
                                 f"{script.name}: release evidence is indexed by row name")
                rows = list(rows_of(module))
                if not rows and not getattr(module, "MUTANTS", []):
                    continue
                self.assertTrue(rows, f"{script.name} declares no mutation edits")
                print(f"{script.name}: {len(rows)} mutation edits resolve")
                total += len(rows)
                cache = {}
                for name, source, find in rows:
                    self.assertIsNotNone(source, f"{script.name}: {name} has no SRC/AIR")
                    path = Path(source)
                    if not path.is_absolute():
                        path = ROOT / path
                    self.assertTrue(path.is_file(), f"{script.name}: {name} mutates missing {source}")
                    if path not in cache:
                        cache[path] = path.read_text()
                    self.assertIn(find, cache[path],
                                  f"{script.name}: {name} cannot find its target in {path.name}")
        self.assertGreater(total, 0, "no mutation edits were checked")

    def test_edit_shapes(self):
        module = SimpleNamespace(SRC="main.rs", MUTANTS=[
            ("delete", ["source text"]),
            ("replace", [("old", "new")]),
            ("other file", [("other.rs", "old", "new")]),
        ])
        self.assertEqual([
            ("delete", "main.rs", "source text"),
            ("replace", "main.rs", "old"),
            ("other file", "other.rs", "old"),
        ], list(rows_of(module)))


if __name__ == "__main__":
    unittest.main()
