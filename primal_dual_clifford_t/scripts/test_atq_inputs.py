"""Exercise the finite-field archive reader at its file boundary."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))
from atq_inputs import load_atq_parity


class AtqInputsTest(unittest.TestCase):
    def test_published_layout(self):
        solutions = np.array([[[False, True], [False, False], [True, True]]])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "solutions.npz"
            np.savez(path, key=solutions)
            parity = load_atq_parity(path, "key", 2)
        np.testing.assert_array_equal(parity, [[0, 0, 1], [1, 0, 1]])
        self.assertEqual(parity.dtype, np.uint8)

    def test_incompatible_layouts(self):
        samples = [
            np.zeros((1, 2), dtype=bool),
            np.zeros((1, 2, 3), dtype=bool),
            np.zeros((0, 2, 2), dtype=bool),
            np.zeros((1, 0, 2), dtype=bool),
            np.zeros((1, 2, 2), dtype=np.uint8),
            np.zeros((1, 2, 2), dtype=object),
        ]
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "solutions.npz"
            for data in samples:
                with self.subTest(shape=data.shape, dtype=data.dtype):
                    np.savez(path, key=data)
                    with self.assertRaises(ValueError):
                        load_atq_parity(path, "key", 2)


if __name__ == "__main__":
    unittest.main()
