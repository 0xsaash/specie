"""Checks that negative-control probes restore the files they break.
The probe helpers in negative_controls.sh temporarily corrupt an input and put it back.
A source-only probe must keep the original modification time; a compiled probe must bump it
so builds see the input as changed. An interrupted probe must still restore the original file.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("negative_controls.sh")
FUNCTIONS = SCRIPT.read_text().split('BK=$(mktemp -d)', 1)[1].split('echo "==== negative controls ===="', 1)[0]


class RestoreInput(unittest.TestCase):
    def run_probe(self, compiled, interrupt=False):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input"
            path.write_text("original")
            os.utime(path, (1_600_000_000, 1_600_000_000))
            before = path.stat().st_mtime_ns
            script = "BK=$(mktemp -d)" + FUNCTIONS
            if interrupt:
                script += '\ncp -p "$TEST_FILE" "$BK/input.bak"\nactive_file="$TEST_FILE"\nactive_rebuild=0\necho broken > "$TEST_FILE"\nexit 143\n'
            else:
                script += f'\nprobe probe "$TEST_FILE" \'echo broken > "$TEST_FILE"\' false {int(compiled)}\n'
            result = subprocess.run(["bash", "-c", script],
                                    env={**os.environ, "TEST_FILE": str(path)},
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 143 if interrupt else 0, result.stderr)
            self.assertEqual(path.read_text(), "original")
            if compiled:
                self.assertGreater(path.stat().st_mtime_ns, before)
            else:
                self.assertEqual(path.stat().st_mtime_ns, before)

    def test_source_check_preserves_original_timestamp(self):
        self.run_probe(False)

    def test_compiled_input_is_invalidated_on_restore(self):
        self.run_probe(True)

    def test_trap_restores_interrupted_source_probe(self):
        self.run_probe(False, interrupt=True)


if __name__ == "__main__":
    unittest.main()
