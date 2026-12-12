"""Checks for the Gaia release inventories and posterior draw identities."""
import importlib.util
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("verify_paper", ROOT / "31_verify_paper_consistency.py")
verify = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(verify)


class ReleaseIntegrityTest(unittest.TestCase):
    def setUp(self):
        self.figures = ROOT / "paper" / "figures"
        self.ti = json.loads((ROOT / "data" / "controlled_ti_vs_campbell.json").read_text())
        self.summaries = json.loads((ROOT / "data" / "referee_hardened_campbell_mcmc.json").read_text())

    def check(self):
        verify.check_release_inventories(self.figures, self.ti, self.summaries)

    def test_historical_archive(self):
        self.check()

    def test_figure_inventory_and_sizes(self):
        with TemporaryDirectory() as tmp:
            copied = Path(tmp) / "figures"
            shutil.copytree(self.figures, copied)
            self.figures = copied
            path = copied / "figures_manifest.json"
            original = json.loads(path.read_text())
            name = "fig0_page1_hero.pdf"
            short = dict(original)
            del short[name]
            for manifest in ({}, short):
                path.write_text(json.dumps(manifest))
                with self.assertRaisesRegex(AssertionError, "Figure inventory mismatch"):
                    self.check()
            original[name]["bytes"] += 1
            path.write_text(json.dumps(original))
            with self.assertRaisesRegex(AssertionError, "Figure byte count mismatch"):
                self.check()

    def test_ti_inventory(self):
        self.ti.pop("3529448096281322368")
        with self.assertRaisesRegex(AssertionError, "TI target inventory mismatch"):
            self.check()
        self.ti.clear()
        with self.assertRaisesRegex(AssertionError, "TI target inventory mismatch"):
            self.check()

    def test_ti_delta_and_aggregates(self):
        row = self.ti["3529448096281322368"]
        row["delta_mean"] += 0.01
        with self.assertRaisesRegex(AssertionError, "TI aggregate mismatch"):
            self.check()
        row["delta_ti_minus_campbell_5seeds"][0] += 0.01
        with self.assertRaisesRegex(AssertionError, "TI per-run delta mismatch"):
            self.check()

    def test_seed_identifiers(self):
        for sid, row in self.ti.items():
            offset = int(sid) % 997
            row["seeds"] = [dict(draw=20267000 + 31 * i + offset, sampler=20268000 + 37 * i + offset)
                            for i in range(5)]
        self.check()
        row["seeds"].reverse()
        with self.assertRaisesRegex(AssertionError, "TI seed identifier mismatch"):
            self.check()
        del row["seeds"]
        with self.assertRaisesRegex(AssertionError, "TI seed metadata missing"):
            self.check()

    def test_new_seedless_data(self):
        # A changed numerical result that still meets the summary rounding tolerance.
        self.ti["3529448096281322368"]["m2_flat_ti_5seeds"][0] += 0.000001
        with self.assertRaisesRegex(AssertionError, "must record their seed identifiers"):
            self.check()

    def test_joint_near_face_on_deprojection(self):
        sid = "1635907555050148992"
        with np.load(ROOT / "data" / "posterior_draws" / f"{sid}.npz") as archive:
            draws = dict(archive)
        # Hold the physical axis and mass fixed. K1 scales with the true sine.
        sini = np.sin(np.deg2rad(draws["inc_deg"]))
        small = np.rad2deg(np.arcsin(0.025))
        draws["inc_deg"][::2] = small
        draws["inc_deg"][1::2] = 180.0 - small
        draws["K1"] *= 0.025 / sini
        draws["K1_pred"] = draws["K1"].copy()
        verify.check_draw_identities(sid, draws)

        # With unchanged derived fields, the following would pass a 0.05-floor check.
        draws["K1"] *= 2
        draws["K1_pred"] = draws["K1"].copy()
        with self.assertRaisesRegex(AssertionError, "Draw identity mismatch"):
            verify.check_draw_identities(sid, draws)

    def test_permutations_preserve_marginals_but_break_identities(self):
        for sid, field in (("3529448096281322368", "m2"), ("1106573382943852032", "l_zp")):
            with np.load(ROOT / "data" / "posterior_draws" / f"{sid}.npz") as archive:
                draws = dict(archive)
            draws[field] = draws[field][::-1]
            with self.assertRaisesRegex(AssertionError, "Draw identity mismatch"):
                verify.check_draw_identities(sid, draws)


if __name__ == "__main__":
    unittest.main()
