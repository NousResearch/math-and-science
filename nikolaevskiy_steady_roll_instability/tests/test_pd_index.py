import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from certify_pd_index import check_index
from certify_pd_exclusion import Roll, bounds
from certify_pd_transect import check_box


class TestPeriodDoublingIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.positive = json.loads((ROOT / "data/pd_q1_interval.json").read_text())
        cls.certificate = json.loads((ROOT / "data/pd_q1_index_bases.json").read_text())

    def test_missing_interval_or_sector(self):
        for remove in ("interval", "sector"):
            data = copy.deepcopy(self.certificate)
            if remove == "interval":
                data["intervals"].pop()
            else:
                data["matrices"][0]["parities"].pop()
            with self.subTest(remove=remove), self.assertRaises(ValueError):
                check_index(self.positive, data)

    def test_singular_basis(self):
        data = copy.deepcopy(self.certificate)
        matrix = data["matrices"][0]["parities"][0]["basis"]
        matrix[0] = matrix[1][:]
        with self.assertRaisesRegex(ValueError, "singular basis"):
            check_index(self.positive, data)

    def test_circle_must_contain_the_positive_eigenvalue(self):
        sample = Q("0.042")
        index = next(i for i, row in enumerate(self.positive["intervals"])
                     if Q(row["r"][0]) <= sample <= Q(row["r"][1]))
        box = check_box(self.positive["intervals"][index])
        roll = Roll(box.lo, box.hi, box.a0, box.ar, box.r0, box.r1)
        record = self.certificate["matrices"][self.certificate["intervals"][index]["basis"]]
        args = (roll, box.lo, box.hi, -1, record["parities"][1], -Q(1, 10), record["isolated"])
        self.assertGreaterEqual(bounds(*args, ceiling=Q(1, 10)), 0)
        self.assertLess(bounds(*args, ceiling=Q(1, 2)), 0)


if __name__ == "__main__":
    unittest.main()
