import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certify_reported_growth import certify, q_halves, verify_child
import replay_affine_archive as primary


class ReportedFloorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = ROOT / "data/part2_certificate.json"
        cls.rows = json.loads(cls.archive.read_text())["boxes"]
        cls.receipt = ROOT / "receipts/affine-archive-reconstruction.json"

    def test_translated_affine_centers(self):
        for i in (1796, 4760):
            row = self.rows[i]
            left, right = q_halves(row)
            self.assertEqual(left["q"][1], right["q"][0])
            for child in (left, right):
                self.assertEqual(child["r"], row["r"])
                for q in map(Q, child["q"]):
                    for k, slope in enumerate(map(Q, row["aq"])):
                        value = Q(row["a0"][k]) + (q - sum(map(Q, row["q"])) / 2) * slope
                        translated = Q(child["a0"][k]) + (q - sum(map(Q, child["q"])) / 2) * slope
                        self.assertEqual(value, translated)

    def test_child_floor_and_parent_identity(self):
        row = self.rows[4760]
        roll, _ = primary.verify_box(row)
        child = next(q_halves(row))
        floor = Q(row["re_lambda_lb"])
        self.assertGreaterEqual(verify_child(child, roll, floor), floor)
        with self.assertRaisesRegex(ValueError, "historical growth floor"):
            verify_child(child, roll, Q(1000))
        with self.assertRaisesRegex(ValueError, "identified with the parent"):
            verify_child(child, dict(r0=Q(1000), r1=Q(0)), floor)

    def test_substituted_floor_and_matching_input_digest(self):
        with TemporaryDirectory() as tmp:
            cover = Path(tmp) / "cover.json"
            fake = Path(tmp) / "receipt.json"
            data = json.loads(self.archive.read_bytes())
            data["boxes"][0]["re_lambda_lb"] = "0"
            payload = json.dumps(data).encode()
            cover.write_bytes(payload)
            receipt = json.loads(self.receipt.read_bytes())
            receipt["inputs_sha256"]["data/part2_certificate.json"] = hashlib.sha256(payload).hexdigest()
            fake.write_text(json.dumps(receipt))
            with self.assertRaisesRegex(ValueError, "parent receipt differs"):
                certify(cover, fake)

    def test_wrong_archive_is_rejected(self):
        with TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.json"
            bad.write_text("{}")
            with self.assertRaisesRegex(ValueError, "archive digest"):
                certify(bad, self.receipt)


if __name__ == "__main__":
    unittest.main()
