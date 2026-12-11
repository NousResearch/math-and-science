"""Regression tests for the VarTodd tripartite signature check."""
from pathlib import Path
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from phase_poly import is_tripartite_signature, signature_tensor_from_parity


class TripartiteAuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.k = 4
        cls.parities = np.load(ROOT / "benchmarks/vartodd_audit/K_gf2p4.npy").T
        cls.signature = signature_tensor_from_parity(cls.parities)

    def test_accepts_field_tensor(self):
        self.assertTrue(is_tripartite_signature(self.signature, self.k))

    def test_rejects_repeated_indices(self):
        k = self.k
        for u in (0, k, 2 * k):
            with self.subTest(u=u):
                extra = np.zeros((3 * k, 1), dtype=np.uint8)
                extra[u, 0] = 1
                modified = signature_tensor_from_parity(np.concatenate((self.parities, extra), axis=1))
                self.assertEqual(modified[u, u, u], 1)
                np.testing.assert_array_equal(
                    modified[:k, k : 2 * k, 2 * k :], self.signature[:k, k : 2 * k, 2 * k :]
                )
                self.assertFalse(is_tripartite_signature(modified, k))

    def test_rejects_distinct_indices_in_the_same_block(self):
        modified = self.signature.copy()
        # Add the full symmetric orbit of one cubic term with two indices in block A.
        for u, v, w in ((0, 1, 8), (0, 8, 1), (1, 0, 8), (1, 8, 0), (8, 0, 1), (8, 1, 0)):
            modified[u, v, w] = 1
        self.assertFalse(is_tripartite_signature(modified, self.k))


if __name__ == "__main__":
    unittest.main()
