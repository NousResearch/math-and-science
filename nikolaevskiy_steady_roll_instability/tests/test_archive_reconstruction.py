import copy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import replay_affine_archive as reconstruction
from part1_exact_q_proof import certify_lemma_1_1
from part2_run_full_cover import audit_tiling_and_gluing
from replay_affine_archive import DISPLAYED_FIRST_MODES, Q, check_point, replay, verify_box


class ArchiveReconstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = ROOT / "data"
        cls.boxes = json.loads((cls.data / "part2_certificate.json").read_text())["boxes"]
        cls.points = json.loads((cls.data / "point_witnesses_certificate.json").read_text())

    def test_three_verification_paths(self):
        _, oscillatory = verify_box(self.boxes[0])
        _, sideband = verify_box(self.boxes[3201])
        _, doubling = verify_box(self.boxes[4142], alternative=True)
        self.assertGreater(oscillatory["im_lambda_lb"], Q("0.0724"))
        self.assertGreater(sideband["re_lambda_lb"], Q("0.001737"))
        self.assertGreater(doubling["re_lambda_lb"], Q("0.00217"))

    def test_invalid_frequency(self):
        row = dict(self.boxes[0], sigma_val="0")
        with self.assertRaisesRegex(ValueError, "frequency outside"):
            verify_box(row)

    def test_each_gluing_constant(self):
        fresh = certify_lemma_1_1(Q(1, 10))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "onset.json"
            for key in ("r1", "C_r"):
                archived = {k: str(fresh[k]) for k in ("r1", "C_r")}
                archived[key] = "0"
                path.write_text(json.dumps({"lemma_1_1_roll": archived}))
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                    audit_tiling_and_gluing([], path, certified_onset=fresh)

    def test_accelerated_transition_to_onset_proof(self):
        try:
            from gmpy2 import mpq
        except ImportError:
            self.skipTest("optional gmpy2 backend unavailable")
        with TemporaryDirectory() as tmp, reconstruction.rational_backend(True):
            with self.assertRaisesRegex(ValueError, "C_r"):
                path = Path(tmp) / "onset.json"
                path.write_text(json.dumps({"lemma_1_1_roll": {"r1": "2/5", "C_r": "0"}}))
                reconstruction.global_checks([], path)
            self.assertIs(reconstruction.Q, mpq)
        self.assertIs(reconstruction.Q, Q)

    def test_point_identity_and_threshold(self):
        with TemporaryDirectory() as tmp:
            changed = copy.deepcopy(self.points)
            changed["points"][0]["tag"] = "different-point"
            (Path(tmp) / "point_witnesses_certificate.json").write_text(json.dumps(changed))
            with self.assertRaisesRegex(ValueError, "differs from the reviewed release"):
                replay(Path(tmp), "points")
        original = self.points["points"][0]
        with patch.dict(DISPLAYED_FIRST_MODES, {original["tag"]: "0"}):
            with self.assertRaisesRegex(ValueError, "printed table"):
                check_point(original)
        point = dict(original, re_lambda_lb_floor6="3")
        with self.assertRaisesRegex(ValueError, "growth floor missed"):
            check_point(point)


if __name__ == "__main__":
    unittest.main()
