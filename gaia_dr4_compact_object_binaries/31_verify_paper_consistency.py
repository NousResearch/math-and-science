"""COMPLETE ADVERSARIAL REGRESSION VERIFIER (R6 & R8 CLOSED).

Verifies every explicitly listed invariant across the release archive:
  1. Production conditional 5-parameter projection (`pipe29.sample_conditional_5p`)
     replayed on `3715719801411960320` against an independent unfurled projection,
     plus AST verification that `run_one_target` passes unmodified `Om_rad_s`.
  2. Exact recomputation of published quantiles and tails (`m2_q`, `P_gt_1p40`,
     `P_gt_2p00`, `plx_zp_q`, `plx_snr`, `K1_kms_q`, `l_zp` limits) directly from
     archived `.npz` draw arrays, plus ordered-chain zero-stuck-walker checks.
  3. Exact AL and RV mask counts, lengths, AND epoch identity:
     - AL mask verified via recomputed ESA K35 and coupled MAP AL chi2 on `al_mask`.
     - RV mask verified via recomputed coupled MAP RV chi2 and RMS on `rv_mask`
       (catching any count-preserving swap of accepted/clipped RV epochs!).
  4. Independent recomputation of ESA DR4 §15.19.3.6 K3/K5 (rank 9, m=3,5 only),
     keyed ESA `all_source_astrometry` IPD amplitudes, Mardling-Aarseth stability
     and Astropy-exact Peters (1964) GW coefficient, Mamajek v2022.04.16 flux
     ratios (all 4 columns), and per-draw UTC next-periastron dates.
  5. Complete 100%-column + full-source verification of ALL FIVE LaTeX tables (`tab1`..`tab5`):
     - Every table (`tab1`..`tab5`) is verified for exact newline-normalized full-text
       equality against fresh regeneration from `30_make_all_figures_and_tables.py`
       (blocking any TeX-commented rows, trailing same-line `\\` rows, spoofed IDs,
       or altered captions/footnotes) IN ADDITION TO independent cell-by-cell checks:
     - Table 1 (`tab1_selection.tex`): exact newline-normalized text match to
       dynamic `render_tab1_tex(LED)` PLUS pinned provenance audit of key ID-role
       assignments (`selection_ledger.json`).
     - Table 2 (`tab2_orbits.tex`): ALL 13 columns checked (`source_id`, `Class`,
       `G`, `M_G0`, `m1`, `P`, `e`, `i`, `a0`, `plx_zp (SNR)`, `m2`, `P>1.4`, `P>2.0`),
       with duplicate-ID, first-cell ID, and row-count rejection.
     - Table 3 (`tab3_diagnostics.tex`): ALL 12 columns checked (`source_id`, `N_AL`,
       `N_RV`, `CCD rchi2`, `rchi2_AL`, `Delta_chi2_K35`, `k2`, `dOm_psi`,
       `ens_delta_m2`, `gap`, `N_prod/tau`, and exact 3dp string `IPD`).
     - Table 4 (`tab4_impostor.tex`): ALL 9 columns checked (`source_id`, `m2_16`,
       `a_in_max`, `P_in_max`, `MS`, `MSMS`, `WD09_MS`, `WD11_MS`, and reviewed
       per-ID `Viable dark / faint alternatives` text).
     - Table 5 (`tab5_followup.tex`): ALL 9 columns checked (`source_id`, `Class`,
       `RA`, `Dec`, `G`, `P`, `K1`, `2K1`, exact ordered `median [q16..q84]` UTC triple).
  6. Exact SHA-256 verification of all 5 figure PDFs & PNGs against `figures_manifest.json`.
  7. 5-seed matched-support TI benchmark integrity & portable relative-path hygiene.

`--self-test` runs 24 isolated adversarial mutations against a clean baseline copy and
requires every single one to raise an `AssertionError` matching its expected failure reason.
"""
import ast
import hashlib
import importlib.util
import json
import math
import re
import shutil
import sys
import tempfile
from pathlib import Path

from astropy import constants as const, units as u
import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
PAPER = ROOT / "paper"

PRIMARY_SIDS = [
    "1106573382943852032", "3529448096281322368", "2820326936759269760",
    "3953192181044704896", "3985781052856829440", "3723361785181985280",
    "3715719801411960320", "5382685703794320768", "5400670862165771008",
]
ALL11 = PRIMARY_SIDS + ["1635907555050148992", "4621487687849776768"]
JOINT_SIDS = {"1106573382943852032", "1635907555050148992"}

# Audited release provenance anchors (catches swapped ID roles in selection_ledger.json!)
AUDITED_LEDGER_ROLES = {
    ("track_A_asb1_dwarfs", "1106573382943852032"): "primary_survivor",
    ("track_A_asb1_dwarfs", "992818111793927040"): "subgiant",
    ("track_A_asb1_dwarfs", "4504502502541695104"): "demoted",
    ("track_A_asb1_dwarfs", "1635907555050148992"): "relaxed",
    ("track_B_white_dwarfs", "3985781052856829440"): "primary_survivor",
    ("track_B_white_dwarfs", "2909342818326298112"): "in_dr3",
    ("track_B_white_dwarfs", "3431656505612377856"): "blend_jitter",
    ("track_B_white_dwarfs", "4453059858143432960"): "Yan2024",
    ("track_C1_mdwarfs", "3529448096281322368"): "primary_survivor",
    ("track_C1_mdwarfs", "2820326936759269760"): "primary_survivor",
    ("track_C1_mdwarfs", "3953192181044704896"): "primary_survivor",
    ("track_C1_mdwarfs", "1854241667792418304"): "extinction_triage",
    ("track_C2_high_snr_fgk", "3723361785181985280"): "earlier_vetted_overlap",
    ("track_C2_high_snr_fgk", "3715719801411960320"): "primary_survivor",
    ("track_C2_high_snr_fgk", "5382685703794320768"): "primary_survivor",
    ("track_C2_high_snr_fgk", "5400670862165771008"): "primary_survivor",
    ("track_C2_high_snr_fgk", "1162338825994552960"): "LS10_blend",
    ("track_C2_high_snr_fgk", "4621487687849776768"): "borderline",
    ("track_C2_high_snr_fgk", "4274206214370247936"): "low_lat_triage",
    ("earlier_fg_comparison_pool", "4483329000943305344"): "rejected_in_rejection_log",
    ("exploratory_multiple_orbits", "2927344572460253824"): "rejected_in_rejection_log",
}


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fmt_ratio(x: float) -> str:
    if x >= 100.0:
        return f"${x:,.0f}\\times$"
    if x >= 10.0:
        return f"${x:.1f}\\times$"
    if x >= 1.0:
        return f"${x:.2f}\\times$"
    return f"${x:.3f}\\times$"


def fmt_pm(q, dec: int = 3) -> str:
    med = q[1]
    up = q[2] - q[1]
    lo = q[1] - q[0]
    return f"${med:.{dec}f}^{{+{up:.{dec}f}}}_{{-{lo:.{dec}f}}}$"


def _strip_tex_comment(line: str) -> str:
    """Remove unescaped TeX comments starting at `%`."""
    out = []
    i = 0
    while i < len(line):
        if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
            break
        out.append(line[i])
        i += 1
    return "".join(out)


def parse_table_rows(tex_text: str, table_label: str = "table") -> dict[str, list[str]]:
    rows = {}
    row_count = 0
    for raw_line in tex_text.splitlines():
        line = _strip_tex_comment(raw_line).strip()
        if not line or "&" not in line:
            continue
        if r"\texttt{" not in line:
            continue
        # Split on TeX row terminator `\\` to catch multiple rows placed on a single physical source line!
        segments = [seg.strip() for seg in line.split(r"\\") if seg.strip()]
        for seg in segments:
            if "&" not in seg:
                continue
            cells = [c.strip() for c in seg.split("&")]
            m_first = re.fullmatch(r"\\texttt\{(\d{18,19})\}", cells[0])
            if not m_first:
                continue
            sid = m_first.group(1)
            row_count += 1
            assert sid not in rows, f"Duplicate {table_label} row for source_id {sid}!"
            rows[sid] = cells
    assert row_count == len(rows), f"Row count mismatch in {table_label}!"
    return rows


def check_production_node_projection(pipe29_mod, data_dir: Path, root_dir: Path):
    """Execute the ACTUAL production `sample_conditional_5p` in script 29 on 371571 and verify AST wiring."""
    src = (root_dir / "29_unified_verified_pipeline.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    found_call = False
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "run_one_target":
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "sample_conditional_5p":
                    assert len(sub.args) >= 13 and isinstance(sub.args[12], ast.Name) and sub.args[12].id == "Om_rad_s", (
                        "run_one_target does not pass raw Om_rad_s to sample_conditional_5p!"
                    )
                    found_call = True
    assert found_call, "run_one_target must call production helper sample_conditional_5p!"

    sid = "3715719801411960320"
    m_info = json.loads((data_dir / "masks" / f"{sid}.json").read_text(encoding="utf-8"))
    al_mask = np.array(m_info["al_mask"], dtype=bool)
    t_al, w_al, sig_al, psi_rad, pf_al, _, _, _, _ = pipe29_mod.load_raw_astro_weighted(int(sid))
    t_c, w_c, sig_c, psi_c, pf_c = t_al[al_mask], w_al[al_mask], sig_al[al_mask], psi_rad[al_mask], pf_al[al_mask]
    dt_c = (t_c - pipe29_mod.T_REF) / 365.25
    sp_c, cp_c = np.sin(psi_c), np.cos(psi_c)
    X5_c = np.column_stack([sp_c, cp_c, dt_c * sp_c, dt_c * cp_c, pf_c])

    with np.load(data_dir / "posterior_draws" / f"{sid}.npz") as npz:
        P_s, e_s, lam0_s, a0_s = npz["P"].copy(), npz["e"].copy(), npz["lam0"].copy(), npz["a0"].copy()
        inc_s, om_s, Om_s, jit_s = np.radians(npz["inc_deg"]), npz["om"].copy(), npz["Om"].copy(), npz["jit_al"].copy()

    class ZeroRng:
        def normal(self, size=None):
            return np.zeros(size, dtype=float)

    _, plx_prod = pipe29_mod.sample_conditional_5p(
        t_c, w_c, sig_c, cp_c, sp_c, X5_c, P_s, e_s, lam0_s, a0_s, inc_s, om_s, Om_s, jit_s, ZeroRng()
    )

    plx_ind = np.empty(len(P_s))
    for k in range(len(P_s)):
        ci, si = math.cos(inc_s[k]), math.sin(inc_s[k])
        co, so = math.cos(om_s[k]), math.sin(om_s[k])
        cO, sO = math.cos(Om_s[k]), math.sin(Om_s[k])
        A = a0_s[k] * (co * cO - so * sO * ci)
        B = a0_s[k] * (co * sO + so * cO * ci)
        F = a0_s[k] * (-so * cO - co * sO * ci)
        G = a0_s[k] * (-so * sO + co * cO * ci)
        M_al = (lam0_s[k] - om_s[k]) + 2.0 * math.pi * (t_c - pipe29_mod.T_REF) / P_s[k]
        Ea = pipe29_mod.solve_kepler(M_al, e_s[k])
        Xo = np.cos(Ea) - e_s[k]
        Yo = math.sqrt(max(0.0, 1.0 - e_s[k] * e_s[k])) * np.sin(Ea)
        w_orb = (A * Xo + F * Yo) * cp_c + (B * Xo + G * Yo) * sp_c
        iv = 1.0 / (sig_c * sig_c + jit_s[k] ** 2)
        Xw = X5_c * iv[:, None]
        b5 = np.linalg.solve(X5_c.T @ Xw, Xw.T @ (w_c - w_orb))
        plx_ind[k] = b5[4]

    max_diff = float(np.max(np.abs(plx_prod - plx_ind)))
    assert max_diff < 1e-12, f"Production conditional projection diverged from unfurled reference by {max_diff:.3e} mas!"


def check_release_inventories(fig_dir, ti, summaries):
    stems = ("fig0_page1_hero", "fig1_cmd_and_orbits", "fig2_flagship_joint_1106573382943852032",
             "fig3_flagship_astrometry_four", "fig4_highsnr_and_impostors")
    expected_files = {f"{stem}.{ext}" for stem in stems for ext in ("pdf", "png")}
    manifest = json.loads((fig_dir / "figures_manifest.json").read_text(encoding="utf-8"))
    if set(manifest) != expected_files:
        raise AssertionError(f"Figure inventory mismatch: {sorted(set(manifest) ^ expected_files)}")
    for name, meta in manifest.items():
        data = (fig_dir / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != meta["sha256"]:
            raise AssertionError(f"Figure SHA-256 mismatch on {name}")
        if len(data) != meta["bytes"]:
            raise AssertionError(f"Figure byte count mismatch on {name}")

    expected_targets = {"3529448096281322368", "2820326936759269760", "3953192181044704896",
                        "3985781052856829440", "3723361785181985280"}
    if set(ti) != expected_targets:
        raise AssertionError(f"TI target inventory mismatch: {sorted(set(ti) ^ expected_targets)}")
    has_seeds = ["seeds" in run for run in ti.values()]
    if any(has_seeds) and not all(has_seeds):
        raise AssertionError("TI seed metadata missing for part of the benchmark")
    for sid, run in ti.items():
        if "seeds" in run:
            offset = int(sid) % 997
            expected = [{"draw": 20267000 + 31 * i + offset, "sampler": 20268000 + 37 * i + offset}
                        for i in range(5)]
            if run["seeds"] != expected:
                raise AssertionError(f"TI seed identifier mismatch on {sid}")
        med = summaries[sid]["m2_q"][1]
        if run["prior_P_bounds"] != summaries[sid]["prior_P_bounds"] or run["m2_campbell_med"] != round(med, 4):
            raise AssertionError(f"TI Campbell reference mismatch on {sid}")
        masses = np.asarray(run["m2_flat_ti_5seeds"], dtype=float)
        deltas = np.asarray(run["delta_ti_minus_campbell_5seeds"], dtype=float)
        if masses.shape != (5,) or deltas.shape != (5,) or not np.all(np.isfinite([masses, deltas])):
            raise AssertionError(f"TI five-run data mismatch on {sid}")
        # TI medians and their differences from the unrounded Campbell median are
        # independently rounded to four decimals. Their combined error is at most 1e-4.
        if not np.allclose(masses - med, deltas, rtol=0, atol=0.000100000001):
            raise AssertionError(f"TI per-run delta mismatch on {sid}")
        if (run["delta_mean"] != round(float(np.mean(deltas)), 4)
                or run["delta_sd"] != round(float(np.std(deltas, ddof=1)), 4)
                or run["delta_range"] != [min(deltas), max(deltas)]):
            raise AssertionError(f"TI aggregate mismatch on {sid}")

    if not any(has_seeds):
        # Only the published legacy data predates seed IDs; ignore JSON formatting.
        serialized = json.dumps(ti, sort_keys=True, separators=(",", ":")).encode()
        if hashlib.sha256(serialized).hexdigest() != "a708f014b9b22105fe51e4c3eb74145d7e22c392c6bf73cbfac238175cc23b15":
            raise AssertionError("New TI benchmark outputs must record their seed identifiers")
        print("Historical TI archive has no recorded seed IDs; verified five positional runs per target.")


def check_draw_identities(sid, draws):
    fields = ["P", "e", "inc_deg", "m1", "m2", "a0", "plx_zp", "A2_zp", "K1_pred"]
    if sid in JOINT_SIDS:
        fields.extend(("K1", "eps_zp", "l_zp"))
    for name in fields:
        if draws[name].shape != (4000,) or not np.all(np.isfinite(draws[name])):
            raise AssertionError(f"Invalid draw shape or value on {sid}: {name}")

    def compare(name, actual, expected):
        # All checks here compare full-precision quantities from the same draw.
        if not np.allclose(actual, expected, rtol=1e-9, atol=1e-12):
            raise AssertionError(f"Draw identity mismatch on {sid}: {name}")

    period, ecc = draws["P"], draws["e"]
    sin_i = np.sin(np.deg2rad(draws["inc_deg"]))
    plx, a0, m1, m2 = (draws[name] for name in ("plx_zp", "a0", "m1", "m2"))
    if (np.any(period <= 0) or np.any((ecc < 0) | (ecc >= 1)) or np.any(plx <= 0)
            or np.any(m1 <= 0) or np.any(m2 <= 0) or np.any(a0 <= 0)):
        raise AssertionError(f"Invalid physical draw on {sid}")
    f_astro = (a0 / plx)**3 / (period / 365.25)**2
    compare("A2_zp", draws["A2_zp"], np.cbrt(f_astro))
    # AU in km and day in seconds give the velocity in km/s.
    velocity = 2 * np.pi * 149597870.7 / (period * 86400 * np.sqrt(1 - ecc**2))
    if sid in JOINT_SIDS:
        sin_i = np.maximum(0.05, sin_i)  # Production floor for the spectroscopic inversion.
        k1 = draws["K1"]
        f_mass = 1.0361e-7 * period * (k1 / sin_i)**3 * (1 - ecc**2)**1.5
        compare("K1_pred", draws["K1_pred"], k1)
        eps = a0 / np.maximum(1e-6, plx * k1 / (velocity * sin_i))
        compare("eps_zp", draws["eps_zp"], eps)
        q = m2 / m1
        compare("l_zp", draws["l_zp"], q * (1 - eps) / np.maximum(0.05, 1 + q * eps))
    else:
        f_mass = f_astro
        compare("K1_pred", draws["K1_pred"], velocity * (a0 / plx) * sin_i)
    compare("m2 mass function", m2**3 / (m1 + m2)**2, f_mass)


def verify_all(data_dir: Path = DATA, paper_dir: Path = PAPER, root_dir: Path = ROOT):
    pipe29 = _load_module("pipe29_v", root_dir / "29_unified_verified_pipeline.py")
    pipe29.RAW_DIR = DATA / "raw_epochs"
    pipe29.DATA_DIR = data_dir
    mod30 = _load_module("mod30_v", root_dir / "30_make_all_figures_and_tables.py")
    mod30.pipe29.RAW_DIR = DATA / "raw_epochs"
    mod30.pipe29.DATA_DIR = data_dir

    J = json.loads((data_dir / "referee_hardened_campbell_mcmc.json").read_text(encoding="utf-8"))
    M = {**json.loads((data_dir / "finalists_metadata.json").read_text(encoding="utf-8")),
         **json.loads((data_dir / "new6_highsnr_metadata.json").read_text(encoding="utf-8"))}
    IPD = json.loads((data_dir / "ipd_all_source_astrometry.json").read_text(encoding="utf-8"))
    TI = json.loads((data_dir / "controlled_ti_vs_campbell.json").read_text(encoding="utf-8"))
    LED = json.loads((data_dir / "selection_ledger.json").read_text(encoding="utf-8"))
    PM_M, PM_MG, _ = pipe29.load_mamajek_v20220416()
    assert len(PM_M) >= 60, "Mamajek v2022.04.16 sequence truncated!"
    assert abs(float(np.interp(0.37, PM_M, PM_MG)) - 10.05) < 0.01, "Mamajek M3V anchor mismatch!"
    assert abs(float(np.interp(0.44, PM_M, PM_MG)) - 9.29) < 0.01, "Mamajek M2V anchor mismatch!"

    # 1. Exact Astropy-verified Peters (1964) GW merger coefficient & production node-projection check
    peters_exact = ((5.0 / 256.0) * (const.c ** 5) * (const.au ** 4) / ((const.G * const.M_sun) ** 3)).to(u.Gyr).value
    assert abs(pipe29.PETERS_COEFF_GYR - peters_exact) / peters_exact < 1e-4, "Peters constant mismatch!"
    check_production_node_projection(pipe29, data_dir, root_dir)

    if set(J) != set(ALL11) | {"4453059858143432960"}:
        raise AssertionError("Posterior source inventory mismatch")

    # 2. Validate EVERY .npz draw archive, EVERY AL & RV mask (counts AND epoch identity!), ESA K35, IPD, Mamajek, MA, UTC
    unrounded_k35 = {}
    exact_plx_snr = {}
    for sid, r in J.items():
        gs = M[sid]["gaia_source"]
        assert abs(r["ra_deg"] - float(gs["ra"])) < 1e-12, f"RA mismatch {sid}"
        assert abs(r["dec_deg"] - float(gs["dec"])) < 1e-12, f"Dec mismatch {sid}"
        assert abs(r["G_mag"] - float(gs["phot_g_mean_mag"])) < 1e-12, f"G mismatch {sid}"
        assert abs(r["ipd_gof_harmonic_amplitude"] - float(IPD[sid]["ipd_gof_harmonic_amplitude"])) < 1e-9, f"IPD mismatch {sid}"

        m_info = json.loads((data_dir / "masks" / f"{sid}.json").read_text(encoding="utf-8"))
        al_mask = np.array(m_info["al_mask"], dtype=bool)
        assert len(al_mask) == m_info["n_al_total"] and len(al_mask) > 30, f"Bad AL mask on {sid}"
        assert int(al_mask.sum()) == r["n_astro_used"], f"AL mask count mismatch on {sid}"
        rv_mask = np.array(m_info["rv_mask"], dtype=bool)
        if sid in JOINT_SIDS:
            assert len(rv_mask) == m_info["n_rv_total"] and len(rv_mask) > 10, f"Missing/empty RV mask on joint {sid}"
            assert int(rv_mask.sum()) == r["n_rv_used"], f"RV mask count mismatch on {sid}"
            assert int((~rv_mask).sum()) == r["n_rv_clipped"], f"RV clipped count mismatch on {sid}"
        else:
            assert len(rv_mask) == 0 and r["n_rv_used"] == 0, f"Unexpected RV mask on AL-only {sid}"

        with np.load(data_dir / "posterior_draws" / f"{sid}.npz") as npz_fh:
            npz = {k: npz_fh[k].copy() for k in npz_fh.files}
        oc, olp = npz["ordered_chains"], npz["ordered_lp"]
        assert oc.shape[0] == 2 and oc.shape[2] == 32 and olp.shape[:3] == oc.shape[:3], f"Bad ordered chain shape on {sid}"
        for ei in range(2):
            gap = float(np.max(olp[ei]) - np.min(np.median(olp[ei], axis=0)))
            assert gap < 5.5, f"Stuck walker in {sid} ens {ei}: gap={gap:.3f}"

        m2_d = npz["m2"]
        assert len(m2_d) == 4000 and float(np.median(m2_d)) > 0.5, f"Corrupt/zeroed m2 array on {sid}"
        m2_q_d = [float(x) for x in np.percentile(m2_d, [16.0, 50.0, 84.0])]
        assert max(abs(a - b) for a, b in zip(m2_q_d, r["m2_q"])) < 1e-6, f"NPZ m2_q != JSON on {sid}"
        assert abs(float(np.mean(m2_d > 1.40)) - r["P_gt_1p40"]) < 1e-4, f"NPZ P>1.40 != JSON on {sid}"
        assert abs(float(np.mean(m2_d > 2.00)) - r["P_gt_2p00"]) < 1e-4, f"NPZ P>2.00 != JSON on {sid}"

        check_draw_identities(sid, npz)

        pq_d = [float(x) for x in np.percentile(npz["plx_zp"], [16.0, 50.0, 84.0])]
        assert max(abs(a - b) for a, b in zip(pq_d, r["plx_zp_q"])) < 1e-6, f"NPZ plx_zp_q != JSON on {sid}"
        exact_plx_snr[sid] = float(2.0 * pq_d[1] / max(1e-9, pq_d[2] - pq_d[0]))

        k1_arr = npz["K1"] if sid in JOINT_SIDS else npz["K1_pred"]
        k1_q_d = [float(x) for x in np.percentile(k1_arr, [16.0, 50.0, 84.0])]
        assert max(abs(a - b) for a, b in zip(k1_q_d, r["K1_kms_q"])) < 1e-6, f"NPZ K1_q != JSON on {sid}"

        if sid in JOINT_SIDS:
            l_d = npz["l_zp"]
            l95_s = float(np.percentile(l_d, 95.0))
            l95_nn = float(np.percentile(l_d[l_d >= 0.0], 95.0))
            assert abs(l95_s - r["fluxratio_l_95upper_signed"]) < 1e-4, f"NPZ l95_signed mismatch on {sid}"
            assert abs(l95_nn - r["fluxratio_l_95upper_nonneg"]) < 1e-4, f"NPZ l95_nonneg mismatch on {sid}"

        # Independent recomputation of AL mask identity (ESA K35 + coupled MAP chi2)
        t_al, w_al, sig_al, psi_rad, pf_al, _, _, _, _ = pipe29.load_raw_astro_weighted(int(sid))
        assert len(t_al) == len(al_mask), f"Raw transit count mismatch on {sid}"
        tc, wc, sc, psic, pfc = t_al[al_mask], w_al[al_mask], sig_al[al_mask], psi_rad[al_mask], pf_al[al_mask]
        dtc = (tc - pipe29.T_REF) / 365.25
        X5 = np.column_stack([np.sin(psic), np.cos(psic), dtc * np.sin(psic), dtc * np.cos(psic), pfc])
        Xk35 = np.column_stack([X5, np.sin(3 * psic), np.cos(3 * psic), np.sin(5 * psic), np.cos(5 * psic)])
        assert np.linalg.matrix_rank(Xk35) == 9, f"ESA K35 not full rank on {sid}"
        bk = np.linalg.lstsq(Xk35 / sc[:, None], wc / sc, rcond=None)[0]
        chi2_k35 = float(np.sum(((wc - Xk35 @ bk) / sc) ** 2))
        assert abs(chi2_k35 - r["chi2_5p_k35_esa"]) < 0.05, f"ESA K35 chi2 mismatch on {sid}"

        th = npz["map_th"]
        P_m, e_m = float(th[0]), float(th[1] ** 2 + th[2] ** 2)
        om_m, lam0_m, a0_m, inc_m, Om_m = math.atan2(float(th[2]), float(th[1])), float(th[3]), math.exp(float(th[4])), math.acos(float(th[5])), float(th[6])
        A_m, B_m, F_m, G_m = pipe29.campbell_to_thiele_innes(a0_m, inc_m, om_m, Om_m)
        Ea_m = pipe29.solve_kepler((lam0_m - om_m) + 2.0 * math.pi * (tc - pipe29.T_REF) / P_m, e_m)
        Xo_m, Yo_m = np.cos(Ea_m) - e_m, math.sqrt(max(0.0, 1.0 - e_m * e_m)) * np.sin(Ea_m)
        w_orb_m = (A_m * Xo_m + F_m * Yo_m) * np.cos(psic) + (B_m * Xo_m + G_m * Yo_m) * np.sin(psic)
        chi2_map = float(np.sum(((wc - (X5 @ npz["b5_map"] + w_orb_m)) / sc) ** 2))
        assert abs(chi2_map - r["chi2_al_coupled_map"]) < 0.05, f"AL mask epoch-identity chi2 mismatch on {sid}"
        unrounded_k35[sid] = chi2_k35 - chi2_map

        # Independent recomputation of RV mask epoch identity (catches swapped accepted/clipped RV epochs!)
        if sid in JOINT_SIDS:
            rt, rv, re_rv = pipe29.load_raw_rv(int(sid))
            assert len(rt) == len(rv_mask), f"Raw RV epoch count mismatch on {sid}"
            rt_c, rv_c, re_c = rt[rv_mask], rv[rv_mask], re_rv[rv_mask]
            K1_m = math.exp(float(th[7]))
            Er_m = pipe29.solve_kepler((lam0_m - om_m) + 2.0 * math.pi * (rt_c - pipe29.T_REF) / P_m, e_m)
            nu_m = 2.0 * np.arctan2(math.sqrt(1.0 + e_m) * np.sin(0.5 * Er_m), math.sqrt(1.0 - e_m) * np.cos(0.5 * Er_m))
            v_orb_m = K1_m * (np.cos(nu_m + om_m) + e_m * math.cos(om_m))
            iv_r = 1.0 / (re_c * re_c)
            gam_m = float(np.sum((rv_c - v_orb_m) * iv_r) / np.sum(iv_r))
            res_rv_m = rv_c - (v_orb_m + gam_m)
            chi2_rv_m = float(np.sum((res_rv_m / re_c) ** 2))
            rms_rv_m = float(np.sqrt(np.mean(res_rv_m ** 2)))
            assert abs(chi2_rv_m - r["chi2_rv_coupled_map"]) < 0.05, (
                f"RV mask epoch-identity chi2 mismatch on {sid}: {chi2_rv_m:.2f} != {r['chi2_rv_coupled_map']:.2f}"
            )
            assert abs(rms_rv_m - r["rms_rv_coupled_kms"]) < 1e-3, (
                f"RV mask epoch-identity RMS mismatch on {sid}: {rms_rv_m:.4f} != {r['rms_rv_coupled_kms']:.4f}"
            )

        a_out, r_p, a_in, P_in_d, P_in_h, t_gw = pipe29.mardling_aarseth(r["P_q"][1], r["e_q"][1], r["m1_prior"][0], r["m2_q"][1])
        assert abs(P_in_d - r["P_in_max_days"]) < 1e-3, f"P_in_max_days mismatch on {sid}"
        assert abs(P_in_h - r["P_in_max_hr"]) < 1e-2, f"P_in_max_hr mismatch on {sid}"
        assert abs(a_in * 215.032 - r["a_in_max_rsun"]) < 1e-2, f"a_in_max mismatch on {sid}"
        if r["t_gw_gyr_at_amax"] is not None:
            assert abs(t_gw - r["t_gw_gyr_at_amax"]) < 0.1, f"t_gw mismatch on {sid}"

        mg0 = r["G_mag"] + 5.0 * math.log10(r["plx_zp_q"][1]) - 10.0 - r["A_G_used"]
        m2_lo = r["m2_q"][0]
        f_ms = 10.0 ** (-0.4 * (float(np.interp(m2_lo, PM_M, PM_MG)) - mg0))
        f_msms = 2.0 * (10.0 ** (-0.4 * (float(np.interp(0.5 * m2_lo, PM_M, PM_MG)) - mg0)))
        f_wd09 = 10.0 ** (-0.4 * (float(np.interp(max(0.08, m2_lo - 0.90), PM_M, PM_MG)) - mg0)) if m2_lo > 0.98 else 0.0
        f_wd11 = 10.0 ** (-0.4 * (float(np.interp(max(0.08, m2_lo - 1.10), PM_M, PM_MG)) - mg0)) if m2_lo > 1.18 else 0.0
        imp = r["impostor_f_comp_over_total_at_m2_16pct"]
        for k_f, v_f in [("MS", f_ms), ("MSMS", f_msms), ("WD09_MS", f_wd09), ("WD11_MS", f_wd11)]:
            assert abs(v_f - imp[k_f]) <= max(1e-3, 5e-3 * v_f), f"Mamajek {k_f} flux mismatch on {sid}"

        tp_check = pipe29.per_draw_next_periastron_utc(npz["T0"], npz["P"], "2027-01-01T00:00:00")
        assert tp_check == r["next_periastron_utc_q"], f"UTC date mismatch on {sid}: {tp_check} != {r['next_periastron_utc_q']}"

    # 3. Verify selection_ledger.json counts, audited ID-role provenance, AND exact normalized-text Table 1 derivation!
    tr = LED["tracks"]
    assert LED["metadata"]["gaia_dr4_main_two_body_rows"] == 5901111
    assert tr["track_C2_high_snr_fgk"]["post_filter_hits"] == 24, "Track C2 post_filter_hits altered!"
    for (trk_name, sid_k), expected_role in AUDITED_LEDGER_ROLES.items():
        ids_map = tr[trk_name]["ids"]
        assert sid_k in ids_map, f"Ledger provenance missing {sid_k} in {trk_name}!"
        assert expected_role in ids_map[sid_k], (
            f"Ledger provenance role mismatch for {sid_k} in {trk_name}: got '{ids_map[sid_k]}', expected '{expected_role}'"
        )
    expected_tab1 = mod30.render_tab1_tex(LED)
    actual_tab1 = (paper_dir / "tab1_selection.tex").read_text(encoding="utf-8")
    assert actual_tab1 == expected_tab1, "Tab1 exact normalized-text derivation mismatch against selection_ledger.json!"

    # 4. Parse & validate ALL COLUMNS (text + numeric + date) of tab2..tab5 with comment-aware,
    #    multi-row-per-line, first-cell-ID, and duplicate-ID rejection, PLUS full-source normalized-text match!
    t2_txt = (paper_dir / "tab2_orbits.tex").read_text(encoding="utf-8")
    t3_txt = (paper_dir / "tab3_diagnostics.tex").read_text(encoding="utf-8")
    t4_txt = (paper_dir / "tab4_impostor.tex").read_text(encoding="utf-8")
    t5_txt = (paper_dir / "tab5_followup.tex").read_text(encoding="utf-8")
    t2 = parse_table_rows(t2_txt, "Tab2")
    t3 = parse_table_rows(t3_txt, "Tab3")
    t4 = parse_table_rows(t4_txt, "Tab4")
    t5 = parse_table_rows(t5_txt, "Tab5")
    assert len(t2) == len(ALL11) and set(t2.keys()) == set(ALL11), "Table 2 row count/ID mismatch!"
    assert len(t3) == len(ALL11) and set(t3.keys()) == set(ALL11), "Table 3 row count/ID mismatch!"
    assert len(t4) == len(PRIMARY_SIDS) and set(t4.keys()) == set(PRIMARY_SIDS), "Table 4 row count/ID mismatch!"
    assert len(t5) == len(PRIMARY_SIDS) and set(t5.keys()) == set(PRIMARY_SIDS), "Table 5 row count/ID mismatch!"

    for sid in ALL11:
        r = J[sid]
        p_dec = 2 if r["P_q"][1] < 200 else 1
        # Table 2: ALL 13 columns!
        assert len(t2[sid]) == 13, f"Tab2 column count mismatch on {sid}"
        assert t2[sid][1] == r["class_label"], f"Tab2 Class mismatch on {sid}: {t2[sid][1]} != {r['class_label']}"
        assert t2[sid][2] == f"{r['G_mag']:.2f}", f"Tab2 G mismatch on {sid}"
        assert t2[sid][3] == f"{r['M_G0']:.2f}", f"Tab2 M_G0 mismatch on {sid}"
        assert t2[sid][4] == f"${r['m1_prior'][0]:.2f}\\pm{r['m1_prior'][1]:.2f}$", f"Tab2 m1 mismatch on {sid}"
        assert t2[sid][5] == fmt_pm(r["P_q"], p_dec), f"Tab2 P mismatch on {sid}"
        assert t2[sid][6] == fmt_pm(r["e_q"], 3), f"Tab2 e mismatch on {sid}"
        assert t2[sid][7] == f"${r['inc_q'][1]:.1f}$", f"Tab2 inc mismatch on {sid}: {t2[sid][7]}"
        assert t2[sid][8] == f"${r['a0_q'][1]:.2f}$", f"Tab2 a0 mismatch on {sid}: {t2[sid][8]}"
        assert t2[sid][9] == f"${r['plx_zp_q'][1]:.3f}$ ({exact_plx_snr[sid]:.1f}$\\sigma$)", f"Tab2 plx/SNR mismatch on {sid}: {t2[sid][9]}"
        assert t2[sid][10] == fmt_pm(r["m2_q"], 3), f"Tab2 m2 mismatch on {sid}: {t2[sid][10]}"
        assert t2[sid][11] == f"{100*r['P_gt_1p40']:.1f}", f"Tab2 P>1.4 mismatch on {sid}"
        assert t2[sid][12] == f"{100*r['P_gt_2p00']:.1f}", f"Tab2 P>2.0 mismatch on {sid}"

        # Table 3: ALL 12 columns!
        assert len(t3[sid]) == 12, f"Tab3 column count mismatch on {sid}"
        n_rv_exp = f"{r['n_rv_used']} ({r['n_rv_clipped']})" if r["n_rv_used"] > 0 else "---"
        assert t3[sid][1] == f"{r['n_astro_used']} ({r['n_astro_clipped']})", f"Tab3 N_AL mismatch on {sid}"
        assert t3[sid][2] == n_rv_exp, f"Tab3 N_RV mismatch on {sid}: {t3[sid][2]} != {n_rv_exp}"
        assert t3[sid][3] == f"{r['med_ccd_rchi2']:.2f}", f"Tab3 CCD rchi2 mismatch on {sid}"
        assert t3[sid][4] == f"{r['rchi2_al_coupled_map']:.2f}", f"Tab3 rchi2_AL mismatch on {sid}"
        k35_exp = f"{unrounded_k35[sid]:,.1f}"
        assert t3[sid][5] == k35_exp, f"Tab3 K35 cell mismatch on {sid}: {t3[sid][5]} != {k35_exp}"
        assert t3[sid][6] == f"{r['k2_scan']:.3f}", f"Tab3 k2 mismatch on {sid}"
        assert t3[sid][7] == f"{r['dOm_psi_deg']:.1f}", f"Tab3 dOm_psi mismatch on {sid}"
        assert t3[sid][8] == f"{r['ens_delta_m2_msun']:.4f}", f"Tab3 ens_delta_m2 mismatch on {sid}"
        assert t3[sid][9] == f"{r['max_walker_lp_gap']:.3f}", f"Tab3 gap cell mismatch on {sid}"
        assert t3[sid][10] == f"{r['n_tau_span']:.1f}", f"Tab3 span cell mismatch on {sid}"
        ipd_exp = f"{float(IPD[sid]['ipd_gof_harmonic_amplitude']):.3f}"
        assert t3[sid][11] == ipd_exp, f"Tab3 IPD cell mismatch on {sid}: {t3[sid][11]} != {ipd_exp}"

    for sid in PRIMARY_SIDS:
        r = J[sid]
        imp = r["impostor_f_comp_over_total_at_m2_16pct"]
        p_dec = 2 if r["P_q"][1] < 200 else 1
        # Table 4: ALL 9 columns (including reviewed per-ID alternatives text)!
        assert len(t4[sid]) == 9, f"Tab4 column count mismatch on {sid}"
        assert t4[sid][1] == f"{r['m2_q'][0]:.2f}", f"Tab4 m2_16 mismatch on {sid}"
        assert t4[sid][2] == f"{r['a_in_max_rsun']:.1f}", f"Tab4 a_in_max mismatch on {sid}"
        pin_exp = f"{r['P_in_max_hr']:.1f}\\,h" if r["P_in_max_days"] < 2.0 else f"{r['P_in_max_days']:.1f}\\,d"
        assert t4[sid][3] == pin_exp, f"Tab4 P_in_max mismatch on {sid}: {t4[sid][3]} != {pin_exp}"
        assert t4[sid][4] == fmt_ratio(imp["MS"]), f"Tab4 MS flux mismatch on {sid}"
        assert t4[sid][5] == fmt_ratio(imp["MSMS"]), f"Tab4 MSMS flux mismatch on {sid}"
        assert t4[sid][6] == fmt_ratio(imp["WD09_MS"]), f"Tab4 WD09 flux mismatch on {sid}"
        assert t4[sid][7] == fmt_ratio(imp["WD11_MS"]), f"Tab4 WD11 flux mismatch on {sid}"
        assert t4[sid][8] == mod30.VIABLE_NOTE[sid], f"Tab4 alternatives text mismatch on {sid}: {t4[sid][8]}"

        # Table 5: ALL 9 columns (including Class)!
        assert len(t5[sid]) == 9, f"Tab5 column count mismatch on {sid}"
        assert t5[sid][1] == r["class_label"], f"Tab5 Class mismatch on {sid}: {t5[sid][1]} != {r['class_label']}"
        assert t5[sid][2] == f"{r['ra_deg']:.5f}", f"Tab5 RA mismatch on {sid}"
        dec_exp = ("+" if r["dec_deg"] >= 0 else "$-$") + f"{abs(r['dec_deg']):.5f}"
        assert t5[sid][3] == dec_exp, f"Tab5 Dec mismatch on {sid}"
        assert t5[sid][4] == f"{r['G_mag']:.2f}", f"Tab5 G mismatch on {sid}"
        assert t5[sid][5] == f"{r['P_q'][1]:.{p_dec}f}", f"Tab5 P mismatch on {sid}: {t5[sid][5]}"
        assert t5[sid][6] == fmt_pm(r["K1_kms_q"], 1), f"Tab5 K1 mismatch on {sid}: {t5[sid][6]}"
        assert t5[sid][7] == f"{2.0 * r['K1_kms_q'][1]:.0f}", f"Tab5 2K1 mismatch on {sid}"
        tp = r["next_periastron_utc_q"]
        tp_exp = f"\\texttt{{{tp[1]} [{tp[0]}..{tp[2]}]}}"
        assert t5[sid][8] == tp_exp, f"Tab5 UTC cell mismatch on {sid}: {t5[sid][8]} != {tp_exp}"

    # 4b. Full normalized-text source verification of tab1..tab5 against fresh script-30 regeneration
    #     (prevents any TeX-comment smuggling, altered captions/footnotes, or extra non-matching rows!).
    with tempfile.TemporaryDirectory() as td_tbl:
        orig_paper_dir = mod30.PAPER_DIR
        try:
            mod30.PAPER_DIR = Path(td_tbl)
            mod30.build_tables_tex(ledger_override=LED)
            for tfn in ["tab1_selection.tex", "tab2_orbits.tex", "tab3_diagnostics.tex",
                        "tab4_impostor.tex", "tab5_followup.tex"]:
                exp_txt = (Path(td_tbl) / tfn).read_text(encoding="utf-8")
                act_txt = (paper_dir / tfn).read_text(encoding="utf-8")
                assert act_txt == exp_txt, f"Complete table normalized-text mismatch on {tfn}!"
        finally:
            mod30.PAPER_DIR = orig_paper_dir

    check_release_inventories(paper_dir / "figures", TI, J)

    # 7. Generic path-hygiene check (no hardcoded user-directory paths)
    abs_path_re = re.compile(r"([A-Za-z]:[/\\]Users[/\\]|/Users/[A-Za-z0-9_.-]+/|/home/[A-Za-z0-9_.-]+/)")
    for p in [paper_dir / "paper.tex", paper_dir / "README.md",
              paper_dir / "tab1_selection.tex", paper_dir / "tab2_orbits.tex",
              paper_dir / "tab3_diagnostics.tex", paper_dir / "tab4_impostor.tex", paper_dir / "tab5_followup.tex",
              root_dir / "29_unified_verified_pipeline.py", root_dir / "30_make_all_figures_and_tables.py",
              root_dir / "31_verify_paper_consistency.py"]:
        m = abs_path_re.search(p.read_text(encoding="utf-8"))
        assert m is None, f"Absolute user path detected in {p.name}: {m.group(0)}"


def _swap_rv_mask_flagship(d: Path):
    mp = d / "masks" / "1106573382943852032.json"
    info = json.loads(mp.read_text(encoding="utf-8"))
    rm = list(info["rv_mask"])
    i_acc = rm.index(True)
    i_clp = rm.index(False)
    rm[i_acc], rm[i_clp] = False, True
    info["rv_mask"] = rm
    mp.write_text(json.dumps(info), encoding="utf-8")


def _swap_trackb_dispositions(d: Path):
    lp = d / "selection_ledger.json"
    led = json.loads(lp.read_text(encoding="utf-8"))
    tb = led["tracks"]["track_B_white_dwarfs"]["ids"]
    tb["2909342818326298112"], tb["3431656505612377856"] = tb["3431656505612377856"], tb["2909342818326298112"]
    lp.write_text(json.dumps(led), encoding="utf-8")


def _insert_dup_tab2_row(p: Path):
    txt = (p / "tab2_orbits.tex").read_text(encoding="utf-8")
    lines = txt.splitlines()
    for i, ln in enumerate(lines):
        if "1106573382943852032" in ln:
            lines.insert(i, ln.replace("$106.1$", "$15.0$"))
            break
    (p / "tab2_orbits.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _comment_out_flagship_tab2(p: Path):
    txt = (p / "tab2_orbits.tex").read_text(encoding="utf-8")
    lines = [("% " + ln if "1106573382943852032" in ln else ln) for ln in txt.splitlines()]
    (p / "tab2_orbits.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _same_line_dup_tab2(p: Path):
    txt = (p / "tab2_orbits.tex").read_text(encoding="utf-8")
    lines = []
    for ln in txt.splitlines():
        if "1106573382943852032" in ln:
            lines.append(ln + " " + ln.replace("$106.1$", "$15.0$"))
        else:
            lines.append(ln)
    (p / "tab2_orbits.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _comment_spoof_id_tab2(p: Path):
    txt = (p / "tab2_orbits.tex").read_text(encoding="utf-8")
    lines = []
    for ln in txt.splitlines():
        if "1106573382943852032" in ln:
            lines.append(ln.replace("1106573382943852032", "3529448096281322368", 1) + r" % \texttt{1106573382943852032}")
        else:
            lines.append(ln)
    (p / "tab2_orbits.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_mutation_self_test():
    """Run 24 isolated adversarial mutations against a clean baseline and verify exact expected AssertionError messages."""
    def make_clean_copy(tdp: Path):
        d_cp, p_cp, r_cp = tdp / "data", tdp / "paper", tdp
        shutil.copytree(DATA / "masks", d_cp / "masks")
        shutil.copytree(DATA / "posterior_draws", d_cp / "posterior_draws")
        for fn in ["referee_hardened_campbell_mcmc.json", "finalists_metadata.json", "new6_highsnr_metadata.json",
                   "ipd_all_source_astrometry.json", "controlled_ti_vs_campbell.json", "selection_ledger.json",
                   "dpac_bh_two_body_orbit.json", "EEM_dwarf_UBVIJHK_colors_Teff.txt"]:
            shutil.copy2(DATA / fn, d_cp / fn)
        shutil.copytree(PAPER, p_cp)
        for py in ["29_unified_verified_pipeline.py", "30_make_all_figures_and_tables.py", "31_verify_paper_consistency.py"]:
            shutil.copy2(ROOT / py, r_cp / py)
        return d_cp, p_cp, r_cp

    mutants = [
        ("prod_node_fold", "Production conditional projection diverged", lambda d, p, r: (r / "29_unified_verified_pipeline.py").write_text(
            (r / "29_unified_verified_pipeline.py").read_text(encoding="utf-8").replace(
                "campbell_to_thiele_innes(a0_s[k], inc_rad_s[k], om_s[k], Om_rad_s[k])",
                "campbell_to_thiele_innes(a0_s[k], inc_rad_s[k], om_s[k], Om_rad_s[k] % math.pi)", 1
            ), encoding="utf-8")),
        ("zeroed_flagship_m2_npz", "Corrupt/zeroed m2 array", lambda d, p, r: (
            lambda npz_d: np.savez_compressed(d / "posterior_draws" / "1106573382943852032.npz", **{**npz_d, "m2": np.zeros_like(npz_d["m2"])})
        )(dict(np.load(d / "posterior_draws" / "1106573382943852032.npz")))),
        ("empty_flagship_rv_mask", "Missing/empty RV mask", lambda d, p, r: (d / "masks" / "1106573382943852032.json").write_text(
            json.dumps({**json.loads((d / "masks" / "1106573382943852032.json").read_text(encoding="utf-8")), "rv_mask": []}), encoding="utf-8")),
        ("swapped_flagship_rv_mask_epoch", "RV mask epoch-identity chi2 mismatch", lambda d, p, r: _swap_rv_mask_flagship(d)),
        ("swapped_trackb_ledger_roles", "Ledger provenance role mismatch", lambda d, p, r: _swap_trackb_dispositions(d)),
        ("tab1_zero_trackb_survivor", "Tab1 exact normalized-text derivation mismatch", lambda d, p, r: (p / "tab1_selection.tex").write_text(
            (p / "tab1_selection.tex").read_text(encoding="utf-8").replace(r"1 (\texttt{398578})", "0", 1), encoding="utf-8")),
        ("tab2_wrong_class_110657", "Tab2 Class mismatch", lambda d, p, r: (p / "tab2_orbits.tex").write_text(
            (p / "tab2_orbits.tex").read_text(encoding="utf-8").replace("G5V (ASB1)", "DA WD", 1), encoding="utf-8")),
        ("tab2_duplicate_row_110657", "Duplicate Tab2 row", lambda d, p, r: _insert_dup_tab2_row(p)),
        ("tab2_commented_out_flagship", "Table 2 row count/ID mismatch", lambda d, p, r: _comment_out_flagship_tab2(p)),
        ("tab2_same_line_dup_row", "Duplicate Tab2 row", lambda d, p, r: _same_line_dup_tab2(p)),
        ("tab2_comment_spoofed_id", "Duplicate Tab2 row", lambda d, p, r: _comment_spoof_id_tab2(p)),
        ("tab2_wrong_m2_352944", "Tab2 m2 mismatch", lambda d, p, r: (p / "tab2_orbits.tex").write_text(
            (p / "tab2_orbits.tex").read_text(encoding="utf-8").replace("2.467", "9.999", 1), encoding="utf-8")),
        ("tab2_wrong_inc_110657", "Tab2 inc mismatch", lambda d, p, r: (p / "tab2_orbits.tex").write_text(
            (p / "tab2_orbits.tex").read_text(encoding="utf-8").replace("$106.1$", "$15.0$", 1), encoding="utf-8")),
        ("tab3_wrong_ipd_0.001", "Tab3 IPD cell mismatch", lambda d, p, r: (p / "tab3_diagnostics.tex").write_text(
            (p / "tab3_diagnostics.tex").read_text(encoding="utf-8").replace("0.057", "0.056", 1), encoding="utf-8")),
        ("tab3_wrong_nrv_110657", "Tab3 N_RV mismatch", lambda d, p, r: (p / "tab3_diagnostics.tex").write_text(
            (p / "tab3_diagnostics.tex").read_text(encoding="utf-8").replace("76 (1)", "1 (76)", 1), encoding="utf-8")),
        ("tab4_wrong_msms_flux", "Tab4 MSMS flux mismatch", lambda d, p, r: (p / "tab4_impostor.tex").write_text(
            (p / "tab4_impostor.tex").read_text(encoding="utf-8").replace("0.244", "0.844", 1), encoding="utf-8")),
        ("tab4_fake_bh_claim_110657", "Tab4 alternatives text mismatch", lambda d, p, r: (p / "tab4_impostor.tex").write_text(
            (p / "tab4_impostor.tex").read_text(encoding="utf-8").replace(
                r"Single NS/massive WD; tight dark WD+WD or WD+cool-M ($P_{\rm in}\lesssim 1.7$\,d)",
                "Confirmed single black hole; WD+WD and WD+M excluded.", 1
            ), encoding="utf-8")),
        ("tab5_wrong_class_110657", "Tab5 Class mismatch", lambda d, p, r: (p / "tab5_followup.tex").write_text(
            (p / "tab5_followup.tex").read_text(encoding="utf-8").replace("G5V (ASB1)", "DA WD", 1), encoding="utf-8")),
        ("tab5_wrong_P_110657", "Tab5 P mismatch", lambda d, p, r: (p / "tab5_followup.tex").write_text(
            (p / "tab5_followup.tex").read_text(encoding="utf-8").replace("101.64", "999.99", 1), encoding="utf-8")),
        ("tab5_wrong_K1_398578", "Tab5 K1 mismatch", lambda d, p, r: (p / "tab5_followup.tex").write_text(
            (p / "tab5_followup.tex").read_text(encoding="utf-8").replace("23.2^{+1.2}", "93.2^{+1.2}", 1), encoding="utf-8")),
        ("tab5_wrong_upper_date", "Tab5 UTC cell mismatch", lambda d, p, r: (p / "tab5_followup.tex").write_text(
            (p / "tab5_followup.tex").read_text(encoding="utf-8").replace("2028-03-01", "2099-03-01", 1), encoding="utf-8")),
        ("tab5_median_only_date", "Tab5 UTC cell mismatch", lambda d, p, r: (p / "tab5_followup.tex").write_text(
            (p / "tab5_followup.tex").read_text(encoding="utf-8").replace("2027-01-06 [2027-01-05..2027-01-06]", "2027-01-19 [2027-01-05..2027-01-06]", 1), encoding="utf-8")),
        ("swapped_figure_pdf", "Figure SHA-256 mismatch", lambda d, p, r: shutil.copy2(
            p / "figures" / "fig1_cmd_and_orbits.pdf", p / "figures" / "fig2_flagship_joint_1106573382943852032.pdf")),
        ("emptied_c2_ledger", "Track C2 post_filter_hits altered", lambda d, p, r: (
            lambda led: (d / "selection_ledger.json").write_text(json.dumps(led), encoding="utf-8")
        )((lambda led: (led["tracks"]["track_C2_high_snr_fgk"].update({"post_filter_hits": 0, "ids": {}}), led)[1])(
            json.loads((d / "selection_ledger.json").read_text(encoding="utf-8"))))),
    ]

    for idx, (label, expected_msg, mutate_fn) in enumerate(mutants, 1):
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as td:
            d_cp, p_cp, r_cp = make_clean_copy(Path(td))
            if idx == 1:
                verify_all(d_cp, p_cp, r_cp)
            mutate_fn(d_cp, p_cp, r_cp)
            try:
                verify_all(d_cp, p_cp, r_cp)
            except AssertionError as exc:
                assert expected_msg in str(exc), (
                    f"MUTATION `{label}` raised wrong AssertionError: got '{exc}', expected substring '{expected_msg}'!"
                )
                continue
            raise AssertionError(f"MUTATION SELF-TEST FAILED: verifier did NOT catch `{label}`!")

    print(f"SELF-TEST PASSED: {len(mutants)}/{len(mutants)} isolated adversarial mutations matched expected AssertionError reasons!")


if __name__ == "__main__":
    verify_all()
    print("VERIFIED: production node projection, 12/12 NPZ draws & AL/RV epoch-identity masks, ESA K35, keyed IPD, Mamajek v2022.04.16, MA/Peters, UTC triples, 100% of all columns across all 5 tables (duplicate-row rejection + normalized-text Tab1 match + audited ledger roles), SHA-256 figure manifest, 5-seed TI support, and path hygiene!")
    if "--self-test" in sys.argv:
        run_mutation_self_test()
