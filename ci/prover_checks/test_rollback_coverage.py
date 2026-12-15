#!/usr/bin/env python3
"""Check that every mutable prover field is covered by the atomic block-build rollback.

Parses `prover/fold/specie-fold/src/prove.rs` and compares the fields of `FoldProver` with
`SavedState`, `save_state` and `restore_state`. A field mutated during a block build but missing
from the rollback would stay mutated after a failed build. Fields that are never mutated, or that
must not be restored, are declared explicitly with the reason. Runs as a unit test or as a script.
"""

import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = ROOT / "prover/fold/specie-fold/src/prove.rs"

# Fields never written after construction: nothing to restore, so absence from the rollback is fine.
NOT_MUTATED = {
    "core": "the VK-side bake — built once by FoldCore::new, a pure function of "
            "(ring_depth, fri_mode, circuit code), never mutated",
    "genesis_root": "written only at genesis-establishment and documented there as immune to "
                    "later OP_PROVE tree mutations",
}
# Fields whose restoration would be a defect, so their absence from the rollback is enforced.
MUST_NOT_RESTORE = {
    "poisoned": "set by poison() when the ABI catches a panic, and the rollback runs on that same "
                "exit — restoring it would un-poison a handle whose state was mid-mutation and let "
                "later proves run from it",
}
EXCLUDED = {**NOT_MUTATED, **MUST_NOT_RESTORE}


def fields_of(src: str, pattern: str) -> list[str]:
    """Return the field names declared in the struct matched by pattern."""
    m = re.search(pattern + r"\s*\{(.*?)\n\}", src, re.S)
    if not m:
        return []
    return re.findall(r"^\s{4}(?:pub )?([a-z_][a-z0-9_]*)\s*:", m.group(1), re.M)


def assigned_in(src: str, fn: str) -> set[str]:
    """Return the fields assigned inside the named method of the source."""
    m = re.search(r"\n\s*fn " + re.escape(fn) + r"\b.*?\n    \}", src, re.S)
    if not m:
        return set()
    out: set[str] = set()
    for raw in m.group(0).split("\n"):
        line = raw.split("//", 1)[0]
        if not line.strip():
            continue
        for f in re.findall(r"^\s+([a-z_][a-z0-9_]*):\s", line):
            out.add(f)
        parts = re.split(r"(?<![=!<>])=(?!=)", line, maxsplit=1)
        if len(parts) == 2:
            out.update(re.findall(r"self\.([a-z_][a-z0-9_]*)", parts[0]))
    return out


def main() -> int:
    """Run the coverage check, print a report, and return the exit status."""
    src = SRC.read_text()
    prover = fields_of(src, r"pub struct FoldProver")
    saved = fields_of(src, r"struct SavedState")
    if len(prover) < 8 or len(saved) < 6:
        print(f"  parsed {len(prover)} FoldProver field(s) and {len(saved)} SavedState field(s) — "
              f"too few to be the real structs.\n  The pattern stopped matching: a FAILURE, not a pass.")
        return 2

    restored = assigned_in(src, "restore_state")
    captured = assigned_in(src, "save_state")
    print(f"  FoldProver: {len(prover)} field(s); SavedState: {len(saved)}; "
          f"save_state captures {len(captured)}; restore_state assigns {len(restored)}")

    bad, forbidden = [], []
    for f in prover:
        if f in MUST_NOT_RESTORE:
            seen = [w for w, c in (("SavedState", saved), ("save_state", captured),
                                   ("restore_state", restored)) if f in c]
            if seen:
                forbidden.append((f, seen))
                print(f"  !! FORBIDDEN {f:18} — appears in {', '.join(seen)}")
            else:
                print(f"  absent OK {f:22} — must not be restored: {MUST_NOT_RESTORE[f]}")
            continue
        if f in NOT_MUTATED:
            print(f"  excluded  {f:22} — {NOT_MUTATED[f]}")
            continue
        where = []
        if f not in saved:
            where.append("SavedState")
        if f not in captured:
            where.append("save_state")
        if f not in restored:
            where.append("restore_state")
        if where:
            bad.append((f, where))
        else:
            print(f"  covered   {f}")

    stale = [f for f in EXCLUDED if f not in prover]
    for f in stale:
        print(f"  NOTE      {f} is excluded but no longer a FoldProver field — drop it from EXCLUDED")

    if forbidden:
        print(f"\n  !! {len(forbidden)} field(s) that MUST NOT be restored are in the rollback:")
        for f, seen in forbidden:
            print(f"     {f}  in {', '.join(seen)} — {MUST_NOT_RESTORE[f]}")

    if bad:
        print(f"\n  !! {len(bad)} FoldProver field(s) outside the atomic rollback:")
        for f, where in bad:
            print(f"     {f}  missing from: {', '.join(where)}")
        print("\n  A failed block build would leave these mutated. Add them to SavedState /\n"
              "  save_state / restore_state, or to EXCLUDED with the reason restoring them is wrong.")
        return 1
    if forbidden:
        return 1
    print(f"\n  ok       every mutable field saved and restored; "
          f"{len(MUST_NOT_RESTORE)} forbidden field(s) verified ABSENT from the rollback")
    return 0


class RollbackCoverage(unittest.TestCase):
    def test_every_mutable_field_is_rolled_back(self):
        self.assertEqual(0, main())

    def test_poisoned_must_not_be_restored(self):
        sample = "\n    fn restore_state(&mut self, s: SavedState) {\n        self.poisoned = false;\n    }"
        self.assertIn("poisoned", assigned_in(sample, "restore_state"))


if __name__ == "__main__":
    unittest.main()
