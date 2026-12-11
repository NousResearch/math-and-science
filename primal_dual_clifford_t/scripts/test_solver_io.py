"""Run with a compiled C++20 solver: python3 scripts/test_solver_io.py ./pdc_solver_v3."""
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile
import unittest

try:
    import resource
except ImportError:
    resource = None


class SolverIOTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.seed = self.root / "seed.txt"
        self.seed.write_text("3 1\n100\n", encoding="ascii")
        self.output = self.root / "result.txt"

    def run_solver(self, output=None, *, seconds="0", workers="1", target="0", preexec_fn=None):
        return subprocess.run(
            [str(self.solver), str(output or self.output), seconds, workers, target, str(self.seed)],
            capture_output=True,
            text=True,
            timeout=8,
            preexec_fn=preexec_fn,
        )

    def test_valid_seed_is_saved(self):
        result = self.run_solver()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("saved=", result.stdout)
        self.assertEqual(self.output.read_text(encoding="ascii"), "3 1\n100\n")

    def test_existing_output_keeps_its_inode_and_mode(self):
        self.output.write_text("3 1\n010\n", encoding="ascii")
        self.output.chmod(0o640)
        before = self.output.stat()
        result = self.run_solver()
        after = self.output.stat()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.output.read_text(encoding="ascii"), "3 1\n100\n")
        self.assertEqual(after.st_ino, before.st_ino)
        self.assertEqual(stat.S_IMODE(after.st_mode), stat.S_IMODE(before.st_mode))

    def test_nonbinary_seed_is_rejected(self):
        self.seed.write_text("3 1\n10x\n", encoding="ascii")
        result = self.run_solver()
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("Failed to load seed", result.stderr)
        self.assertFalse(self.output.exists())

    def test_truncated_seed_is_rejected(self):
        for content in ("3\n", "3 2\n100\n"):
            with self.subTest(content=content):
                self.seed.write_text(content, encoding="ascii")
                result = self.run_solver()
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertFalse(self.output.exists())

    def test_missing_output_parent_fails(self):
        output = self.root / "missing" / "result.txt"
        result = self.run_solver(output=output)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Failed to save initial output", result.stderr)
        self.assertNotIn("saved=", result.stdout)
        self.assertFalse(output.exists())

    @unittest.skipUnless(resource is not None and hasattr(signal, "SIGXFSZ"), "requires POSIX file limits")
    def test_buffered_write_failure_is_reported(self):
        def limit_file_size():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (4, 4))

        result = self.run_solver(preexec_fn=limit_file_size)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Failed to save initial output", result.stderr)
        self.assertNotIn("saved=", result.stdout)

    def test_worker_can_save_improved_checkpoint(self):
        columns = [format(i, "04b") for i in range(1, 16)]
        self.seed.write_text("4 15\n" + "\n".join(columns) + "\n", encoding="ascii")
        result = self.run_solver(seconds="1", workers="2", target="1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("[IMPROVED]", result.stdout)
        self.assertEqual(self.output.read_text(encoding="ascii"), "4 0\n")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(f"Usage: {sys.argv[0]} <compiled solver>")
    SolverIOTests.solver = Path(sys.argv[1]).resolve(strict=True)
    unittest.main(argv=[sys.argv[0]])
