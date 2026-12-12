"""Bracket the measured photocentre amplitude for the Table 4 astrometry-only WD+dwarf examples."""
import importlib
import json
from pathlib import Path

import numpy as np

pipeline = importlib.import_module("29_unified_verified_pipeline")
DATA = Path(__file__).resolve().parent / "data"
XP_EXAMPLES = {"2820326936759269760", "3953192181044704896"}


def branch_counts(draws, g_mag, extinction, wd_mass, dwarf_mass):
    """Count draws with a root bracketed on each signed photocentre branch."""
    dwarf_mag = np.interp(dwarf_mass, pipeline.PM_M, pipeline.PM_MG)
    companion = wd_mass + dwarf_mass
    counts = np.zeros(3, dtype=int)
    for primary, parallax, period, axis in zip(
        draws["m1"], draws["plx_zp"], draws["P"], draws["a0"], strict=True
    ):
        total_mag = g_mag + 5 * np.log10(parallax) - 10 - extinction
        light_fraction = 10 ** (0.4 * (total_mag - dwarf_mag))
        # Positive light from the visible primary is required at both bracket ends.
        valid_pair = (light_fraction[:-1] < 1) & (light_fraction[1:] < 1)
        total_mass = primary + companion
        signed_axis = np.cbrt(total_mass) * (companion / total_mass - light_fraction)
        observed = axis / parallax / (period / 365.25) ** (2 / 3)
        lower = np.minimum(signed_axis[:-1], signed_axis[1:])
        upper = np.maximum(signed_axis[:-1], signed_axis[1:])
        primary_side = np.any(valid_pair & (lower <= observed) & (observed <= upper))
        companion_side = np.any(valid_pair & (lower <= -observed) & (-observed <= upper))
        counts += (primary_side, companion_side, primary_side or companion_side)
    return counts


def main():
    records = json.loads((DATA / "referee_hardened_campbell_mcmc.json").read_text())
    metadata = json.loads((DATA / "finalists_metadata.json").read_text())
    # Include all interpolation knots so that admissibility at the two ends
    # guarantees admissibility throughout each continuous mass interval.
    grid = np.unique(np.r_[np.linspace(0.078, 0.70, 623),
                           pipeline.PM_M[(pipeline.PM_M >= 0.078) & (pipeline.PM_M <= 0.70)]])
    print("source_id WD_mass A_G primary_side companion_side either draws")
    for sid, rec in records.items():
        if rec["group"] not in {"MDWARF", "WD", "HISNR_FGK"}:
            continue
        with np.load(DATA / "posterior_draws" / f"{sid}.npz") as archive:
            draws = {key: archive[key] for key in ("P", "a0", "plx_zp", "m1")}
        extinctions = [rec["A_G_used"]]
        if sid in XP_EXAMPLES:
            extinctions.append(metadata[sid]["ap_xp"]["ag_gspphot"])
        for extinction in extinctions:
            for mass in (0.90, 1.10):
                counts = branch_counts(draws, rec["G_mag"], extinction, mass, grid)
                print(sid, f"{mass:.2f}", extinction, *counts, len(draws["P"]))


if __name__ == "__main__":
    main()
