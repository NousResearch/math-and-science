"""Test the published witness using the pinned VarTodd input file."""
import json
import os
from pathlib import Path
import unittest

from verify_vartodd_gf8 import CERTIFICATE, DEFAULT_SOURCE, verify_certificate


class GF8CertificateTest(unittest.TestCase):
    def setUp(self):
        self.source = Path(os.environ.get("VARTODD_GF8_INPUT", DEFAULT_SOURCE))
        self.certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))

    def test_checks_published_reference_match_and_rank_audit(self):
        self.assertEqual(verify_certificate(self.source, self.certificate), self.certificate)

    def test_rejects_singular_basis(self):
        self.certificate["reference_match"]["row_masks"][1] = 1
        with self.assertRaisesRegex(ValueError, "has rank 8, expected 9"):
            verify_certificate(self.source, self.certificate)

    def test_rejects_invertible_wrong_basis(self):
        self.certificate["reference_match"]["row_masks"][1] ^= 1
        with self.assertRaisesRegex(ValueError, "signature does not equal"):
            verify_certificate(self.source, self.certificate)


if __name__ == "__main__":
    unittest.main()
