"""Forward-generate radial velocities from a physical binary and recover its orbit."""
import importlib.util
from pathlib import Path
import unittest

import numpy as np
from astropy.constants import GM_sun, au

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("pipeline", ROOT / "29_unified_verified_pipeline.py")
pipeline = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pipeline)


class JointRvDeprojectionTest(unittest.TestCase):
    def test_keplerian_binary_at_allowed_inclinations(self):
        # Exercise both poles of the prior and one ordinary inclination.
        cos_i = np.array([0.9997, -0.9997, 0.4])
        inc = np.arccos(cos_i)
        primary, companion = 0.8, 1.4
        period_days, ecc = 220.0, 0.3
        period_s = period_days * 86400
        total = primary + companion
        separation = np.cbrt(GM_sun.value * total * (period_s / (2 * np.pi))**2)
        axis_m = separation * companion / total
        k1 = 2 * np.pi * axis_m * np.sin(inc) / (1000 * period_s * np.sqrt(1 - ecc**2))

        mass, axis = pipeline.joint_rv_mass_and_axis(period_days, ecc, k1, inc, primary)
        np.testing.assert_allclose(axis, axis_m / au.value, rtol=1e-12)
        # Production uses a rounded spectroscopic mass-function conversion.
        np.testing.assert_allclose(mass, companion, rtol=1e-4)


if __name__ == "__main__":
    unittest.main()
