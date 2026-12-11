"""Fast startup checks for the assertion-based scientific verification commands."""
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
VERIFIERS = (
    "f4_instanton_elliptic_complex/supplementary_checks.py",
    "spectral_turan_icosahedron/make_hero.py",
    "gaia_dr4_compact_object_binaries/31_verify_paper_consistency.py",
)


class VerificationModeTest(unittest.TestCase):
    def test_optimized_modes_are_rejected(self):
        for script in VERIFIERS:
            for flags, optimize in ((["-O"], ""), ([], "1"), (["-OO"], "")):
                with self.subTest(script=script, flags=flags, optimize=optimize):
                    result = subprocess.run(
                        [sys.executable, *flags, str(ROOT / script)],
                        env={**os.environ, "PYTHONOPTIMIZE": optimize},
                        capture_output=True, text=True, timeout=15,
                    )
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("Verification requires Python assertions", result.stderr)


if __name__ == "__main__":
    unittest.main()
