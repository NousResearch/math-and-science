"""Generate ALL 5 verified publication figures AND ALL 5 auto-generated LaTeX tables
directly from the V3 verified archive (data/referee_hardened_campbell_mcmc.json,
data/selection_ledger.json, data/ipd_all_source_astrometry.json,
data/EEM_dwarf_UBVIJHK_colors_Teff.txt, data/posterior_draws/*.npz, data/masks/*.json)."""
import importlib.util
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.gridspec as gridspec
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image

ROOT_DIR = Path(__file__).resolve().parent
DATA_DIR = ROOT_DIR / "data"
MASKS_DIR = DATA_DIR / "masks"
CUT_DIR = DATA_DIR / "cutouts"
PAPER_DIR = ROOT_DIR / "paper"
FIG_DIR = PAPER_DIR / "figures"

spec = importlib.util.spec_from_file_location("pipe29", ROOT_DIR / "29_unified_verified_pipeline.py")
pipe29 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pipe29)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.2,
    "axes.labelsize": 9.8,
    "axes.titlesize": 10.2,
    "legend.fontsize": 7.7,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "axes.linewidth": 0.9,
})

PRIMARY_SIDS = [
    "1106573382943852032",
    "3529448096281322368",
    "2820326936759269760",
    "3953192181044704896",
    "3985781052856829440",
    "3723361785181985280",
    "3715719801411960320",
    "5382685703794320768",
    "5400670862165771008",
]
BORDER_SIDS = ["1635907555050148992", "4621487687849776768"]
ALL11 = PRIMARY_SIDS + BORDER_SIDS

VIABLE_NOTE = {
    "1106573382943852032": "Single NS/massive WD; tight dark WD+WD or WD+cool-M ($P_{\\rm in}\\lesssim 1.7$\\,d)",
    "3529448096281322368": "Single BH/NS (Eddington tail) or ancient WD+WD; LS-DR10 opt. neighbor at $2.65''$",
    "2820326936759269760": "Single NS, ancient WD+WD, or massive WD+M ($f_{\\rm tot}=0.78$ at $1.1\\,M_\\odot$ WD)",
    "3953192181044704896": "Single NS, ancient WD+WD, or massive WD+M ($f_{\\rm tot}=0.22$ at $1.1\\,M_\\odot$ WD)",
    "3985781052856829440": "Single NS or dark ancient WD+WD (e.g. $l_G\\approx 0.06$ at $m_1=0.62, m_2=2.0$); $i\\approx 90^\\circ$",
    "3723361785181985280": "Single NS, WD+M ($f_{\\rm tot}\\approx 0.05$--$0.26$), or WD+WD",
    "3715719801411960320": "Single NS, WD+M ($f_{\\rm tot}\\approx 0.01$--$0.06$), or WD+WD; $\\mathrm{IPD}=0.154$",
    "5382685703794320768": "Single NS, WD+M ($f_{\\rm tot}\\approx 0.008$--$0.04$), or tight WD+WD ($P_{\\rm in}\\lesssim 12$\\,d)",
    "5400670862165771008": "Single NS, WD+M ($f_{\\rm tot}\\approx 0.009$--$0.05$), or WD+WD",
}

COL = {
    "TIER1_ASB1": "#c0392b",
    "MDWARF": "#d35400",
    "WD": "#1f618d",
    "HISNR_FGK": "#16807c",
    "BORDER_ASB1": "#7f8c8d",
    "BORDER_NBR": "#7f8c8d",
}
MRK = {
    "TIER1_ASB1": "*",
    "MDWARF": "o",
    "WD": "D",
    "HISNR_FGK": "s",
    "BORDER_ASB1": "^",
    "BORDER_NBR": "v",
}


def _read_json(data_dir: Path, filename: str):
    return json.loads((data_dir / filename).read_text(encoding="utf-8"))


def fmt_pm(q, dec=2):
    med, hi, lo = q[1], q[2] - q[1], q[1] - q[0]
    return f"${med:.{dec}f}^{{+{hi:.{dec}f}}}_{{-{lo:.{dec}f}}}$"


def fmt_ratio(x):
    if x >= 100:
        return f"${x:,.0f}\\times$"
    if x >= 10:
        return f"${x:.1f}\\times$"
    if x >= 1.0:
        return f"${x:.2f}\\times$"
    return f"${x:.3f}\\times$"


def eval_coupled_map_al(sid_s, *, data_dir: Path | None = None):
    data_dir = DATA_DIR if data_dir is None else data_dir
    sid = int(sid_s)
    t_al, w_al, sig_al, psi_rad, pf_al, _, _, _, _ = pipe29.load_raw_astro_weighted(
        sid, raw_dir=data_dir / "raw_epochs"
    )
    m_info = _read_json(data_dir / "masks", f"{sid}.json")
    al_mask = np.array(m_info["al_mask"], dtype=bool)
    npz = np.load(data_dir / "posterior_draws" / f"{sid}.npz")
    th = npz["map_th"]
    b5 = npz["b5_map"]
    P, sec, ses, lam0, lna0, ci, Om = th[:7]
    e = sec * sec + ses * ses
    om = math.atan2(ses, sec)
    a0, inc = math.exp(lna0), math.acos(ci)
    A, B, F, G = pipe29.campbell_to_thiele_innes(a0, inc, om, Om)

    dt_all = (t_al - pipe29.T_REF) / 365.25
    sp, cp = np.sin(psi_rad), np.cos(psi_rad)
    X5_all = np.column_stack([sp, cp, dt_all * sp, dt_all * cp, pf_al])
    M_all = (lam0 - om) + 2.0 * np.pi * (t_al - pipe29.T_REF) / P
    Ea_all = pipe29.solve_kepler(M_all, e)
    Xo_all = np.cos(Ea_all) - e
    Yo_all = math.sqrt(1.0 - e * e) * np.sin(Ea_all)
    w_orb_all = (A * Xo_all + F * Yo_all) * cp + (B * Xo_all + G * Yo_all) * sp
    w_5p_all = X5_all @ b5
    return {
        "t": t_al, "w_obs_orb": w_al - w_5p_all, "w_mod_orb": w_orb_all, "sig": sig_al,
        "res": w_al - (w_5p_all + w_orb_all), "mask": al_mask, "psi": psi_rad,
        "P": P, "e": e, "om": om, "Om": Om, "lam0": lam0, "a0": a0, "inc": inc,
        "A": A, "B": B, "F": F, "G": G, "th": th, "npz": npz,
    }


def compute_exact_unrounded_dchi2_k35(sid_s: str, *, data_dir: Path | None = None) -> float:
    """Recompute exact unrounded Delta_chi2_K35 = chi2(5p+3psi,5psi) - chi2(coupled MAP) on saved AL mask."""
    data_dir = DATA_DIR if data_dir is None else data_dir
    al = eval_coupled_map_al(sid_s, data_dir=data_dir)
    ok = al["mask"]
    tc, wc, sc, psic = al["t"][ok], al["w_obs_orb"][ok] + (al["res"][ok] * 0.0), al["sig"][ok], al["psi"][ok]
    # Reconstruct exact raw w_c and pf_c from raw loader to avoid any rounding
    t_al, w_al, sig_al, psi_rad, pf_al, _, _, _, _ = pipe29.load_raw_astro_weighted(
        int(sid_s), raw_dir=data_dir / "raw_epochs"
    )
    tc, wc, sc, psic, pfc = t_al[ok], w_al[ok], sig_al[ok], psi_rad[ok], pf_al[ok]
    dtc = (tc - pipe29.T_REF) / 365.25
    X5 = np.column_stack([np.sin(psic), np.cos(psic), dtc * np.sin(psic), dtc * np.cos(psic), pfc])
    Xk35 = np.column_stack([X5, np.sin(3 * psic), np.cos(3 * psic), np.sin(5 * psic), np.cos(5 * psic)])
    bk = np.linalg.lstsq(Xk35 / sc[:, None], wc / sc, rcond=None)[0]
    chi2_k35 = float(np.sum(((wc - Xk35 @ bk) / sc) ** 2))
    chi2_map = float(np.sum((al["res"][ok] / sc) ** 2))
    return chi2_k35 - chi2_map


def render_tab1_tex(led: dict) -> str:
    """Render Table 1 dynamically from ledger role records with zero hardcoded source IDs."""
    tr = led["tracks"]

    def fmt_ids(id_list, tag_map=None):
        tag_map = tag_map or {}
        if not id_list:
            return "---"
        return ", ".join(f"\\texttt{{{s[:6]}}}{tag_map.get(s, '')}" for s in id_list)

    # Track A
    ta = tr["track_A_asb1_dwarfs"]
    ta_ids = ta["ids"]
    ta_surv = [k for k, v in ta_ids.items() if "primary_survivor" in v]
    ta_subg = [k for k, v in ta_ids.items() if "subgiant" in v]
    ta_demo = [k for k, v in ta_ids.items() if "demoted" in v]
    ta_rel = [k for k, v in ta_ids.items() if "relaxed" in v]
    assert ta["query_hits"] + ta["relaxed_triage_additions"] == len(ta_ids), "Track A ledger count mismatch!"
    assert len(ta_surv) + len(ta_subg) + len(ta_demo) + len(ta_rel) == len(ta_ids), "Track A role partition mismatch!"
    ta_hits_s = f"{ta['query_hits']} (+{ta['relaxed_triage_additions']} relaxed)"
    ta_surv_s = f"{len(ta_surv)} ({fmt_ids(ta_surv)})" if ta_surv else "0"
    ta_parts = []
    if ta_subg:
        ta_parts.append(f"{fmt_ids(ta_subg)} passed catalog cut ($M_{{G,0}}=3.67, T_{{\\rm eff}}=5928\\,$K, $\\log g=3.89$) and was excluded by evolved-subgiant triage")
    if ta_demo:
        ta_parts.append(f"{fmt_ids(ta_demo)} demoted (outliers/WD+MS)")
    if ta_rel:
        ta_parts.append(f"{fmt_ids(ta_rel)} (\\texttt{{fluxratio\\_upper}}=0.108) separated as borderline")
    ta_disp = "; ".join(ta_parts) + ("." if ta_parts else "---")

    # Track B
    tb = tr["track_B_white_dwarfs"]
    tb_ids = tb["ids"]
    tb_surv = [k for k, v in tb_ids.items() if "primary_survivor" in v]
    tb_dr3 = [k for k, v in tb_ids.items() if "in_dr3" in v]
    tb_blend = [k for k, v in tb_ids.items() if "blend_jitter" in v]
    tb_dwd = [k for k, v in tb_ids.items() if "Yan2024" in v]
    assert tb["query_hits"] == len(tb_ids), "Track B ledger count mismatch!"
    assert len(tb_surv) + len(tb_dr3) + len(tb_blend) + len(tb_dwd) == len(tb_ids), "Track B role partition mismatch!"
    tb_parts = []
    if tb_dr3:
        tb_parts.append(f"{fmt_ids(tb_dr3)} in DR3 NSS")
    if tb_blend:
        tb_parts.append(f"{fmt_ids(tb_blend)} killed (Galactic-plane blend/jitter)")
    if tb_dwd:
        tb_parts.append(f"{fmt_ids(tb_dwd)} demoted (\\citealt{{Yan2024}} DWD cand., GF21 $m_1=0.530\\pm 0.077\\,M_\\odot$)")
    tb_disp = "; ".join(tb_parts) + ("." if tb_parts else "---")

    # Track C1
    tc1 = tr["track_C1_mdwarfs"]
    tc1_ids = tc1["ids"]
    tc1_surv = [k for k, v in tc1_ids.items() if "primary_survivor" in v]
    tc1_bright = [k for k, v in tc1_ids.items() if "excluded_bright" in v]
    tc1_ext = [k for k, v in tc1_ids.items() if "extinction_triage" in v]
    assert tc1["query_hits"] == len(tc1_ids), "Track C1 ledger count mismatch!"
    assert len(tc1_surv) + len(tc1_bright) + len(tc1_ext) == len(tc1_ids), "Track C1 role partition mismatch!"
    tc1_parts = []
    if tc1_bright:
        tc1_parts.append(f"{len(tc1_bright)} bright targets ($G=7.4\\text{{--}}11.4$) dropped in dwarf/extinction triage")
    if tc1_ext:
        tc1_parts.append(f"{fmt_ids(tc1_ext)} raw-vetted and dropped in low-$|b|$ extinction triage")
    tc1_disp = "; ".join(tc1_parts) + ("." if tc1_parts else "---")

    # Track C2 (ZERO hardcoded IDs — every single role selected from ledger!)
    tc2 = tr["track_C2_high_snr_fgk"]
    tc2_ids = tc2["ids"]
    tc2_surv = [k for k, v in tc2_ids.items() if "primary_survivor" in v]
    tc2_wd_ov = [k for k, v in tc2_ids.items() if "overlap_with_track_B" in v]
    tc2_prior_ov = [k for k, v in tc2_ids.items() if "earlier_vetted_overlap" in v]
    tc2_new6 = [k for k, v in tc2_ids.items() if "new6_batch" in v]
    tc2_new6_surv = [k for k in tc2_new6 if "primary_survivor" in tc2_ids[k]]
    tc2_new6_blend = [k for k in tc2_new6 if "LS10_blend" in tc2_ids[k]]
    tc2_new6_bord = [k for k in tc2_new6 if "borderline" in tc2_ids[k]]
    tc2_new6_lowb = [k for k in tc2_new6 if "low_lat_triage" in tc2_ids[k]]
    tc2_unshort = [k for k, v in tc2_ids.items() if "not_shortlisted" in v]
    assert tc2["post_filter_hits"] == len(tc2_ids), "Track C2 ledger count mismatch!"
    assert len(tc2_wd_ov) + len(tc2_prior_ov) + len(tc2_new6) + len(tc2_unshort) == len(tc2_ids), "Track C2 partition mismatch!"
    assert len(tc2_new6_surv) + len(tc2_new6_blend) + len(tc2_new6_bord) + len(tc2_new6_lowb) == len(tc2_new6), "Track C2 new6 role partition mismatch!"
    tc2_sol_s = "/".join(f"\\texttt{{{s}}}" for s in tc2["query_solution_types"])
    tc2_hits_s = f"{tc2['post_filter_hits']} (all \\texttt{{{tc2['all_24_solution_type']}}})" if tc2["post_filter_hits"] > 0 else "0"
    prior_tag = {k: r"$^\dagger$" for k in tc2_prior_ov}
    tc2_surv_s = f"{len(tc2_surv)} ({fmt_ids(tc2_surv, prior_tag)})" if tc2_surv else "0"
    tc2_parts = []
    if tc2_wd_ov:
        tc2_parts.append(f"{len(tc2_wd_ov)} Track-B WD overlaps ({fmt_ids(tc2_wd_ov)})")
    if tc2_prior_ov:
        tc2_parts.append(f"{len(tc2_prior_ov)} prior-vetted overlap ({fmt_ids(tc2_prior_ov, prior_tag)})")
    if tc2_new6:
        sub_n6 = [f"{len(tc2_new6_surv)} survivors"]
        if tc2_new6_blend:
            sub_n6.append(f"{fmt_ids(tc2_new6_blend)} LS-DR10 blend")
        if tc2_new6_bord:
            sub_n6.append(f"{fmt_ids(tc2_new6_bord)} $4.48''$ borderline")
        if tc2_new6_lowb:
            sub_n6.append(f"{fmt_ids(tc2_new6_lowb)} 85 raw rows, discretionary low-$|b|$ triage")
        tc2_parts.append(f"{len(tc2_new6)} newly raw-vetted dwarfs ({' + '.join(sub_n6)})")
    if tc2_unshort:
        tc2_parts.append(f"{len(tc2_unshort)} unshortlisted hits logged by ID")
    tc2_disp = "; ".join(tc2_parts) + ("." if tc2_parts else "---")

    # Earlier FG comparison target
    tfg = tr["earlier_fg_comparison_pool"]
    tfg_ids = tfg["ids"]
    tfg_surv = [k for k, v in tfg_ids.items() if "primary_survivor" in v]
    tfg_disp = (
        f"{fmt_ids(list(tfg_ids.keys()))} ($m_1=1.15\\,M_\\odot$ FG dwarf, not a C1 M-dwarf) "
        r"rejected as high-risk $P=730.7$\,d near-2-yr alias aligned with $\bar{\psi}$."
    ) if tfg_ids else "---"

    # Exploratory multiple orbits
    tmu = tr["exploratory_multiple_orbits"]
    tmu_ids = tmu["ids"]
    tmu_surv = [k for k, v in tmu_ids.items() if "primary_survivor" in v]
    tmu_rej = [k for k, v in tmu_ids.items() if "rejected_in_rejection_log" in v]
    assert tmu["query_hits"] == len(tmu_ids), "Exploratory multiples ledger count mismatch!"
    sol_parts = " + ".join(f"{cnt} \\texttt{{{nm}}}" for nm, cnt in tmu["solution_types"].items())
    tmu_parts = [sol_parts] if sol_parts else []
    if tmu_rej:
        tmu_parts.append(f"{fmt_ids(tmu_rej)} logged for uninformative projected $f_{{\\rm spec}}=3.7\\times 10^{{-4}}\\,M_\\odot$")
    tmu_disp = "; ".join(tmu_parts) + ("." if tmu_parts else "---")

    return "\n".join([
        r"\begin{table*}[!htbp]",
        r"\centering",
        r"\caption{ID-level selection-flow accounting derived programmatically from \texttt{data/selection\_ledger.json}, separating catalog query hits, prior overlaps, raw-epoch downloads, and discretionary triage cuts.}",
        r"\label{tab:selection}",
        r"\footnotesize",
        r"\setlength{\tabcolsep}{3.8pt}",
        r"\resizebox{\textwidth}{!}{%",
        r"\begin{tabular}{@{}lcc >{\raggedright\arraybackslash}p{8.6cm}@{}}",
        r"\toprule",
        r"Discovery Track & Query Hits & Primary Survivors & Exact ID-Level Disposition (see \texttt{selection\_ledger.json}) \\",
        r"\midrule",
        f"Track A: Joint \\texttt{{AstroSpectroSB1}} dwarfs & {ta_hits_s} & {ta_surv_s} & {ta_disp} \\\\",
        f"Track B: White-dwarf orbits & {tb['query_hits']} & {len(tb_surv)} ({fmt_ids(tb_surv)}) & {tb_disp} \\\\",
        f"Track C1: M-dwarfs ($m_1\\le 0.55\\,M_\\odot$) & {tc1['query_hits']} & {len(tc1_surv)} ({fmt_ids(tc1_surv)}) & {tc1_disp} \\\\",
        f"Track C2: High-SNR ({tc2_sol_s}) & {tc2_hits_s} & {tc2_surv_s} & {tc2_disp} \\\\",
        f"Earlier FG comparison target & {len(tfg_ids)} & {len(tfg_surv)} & {tfg_disp} \\\\",
        f"Exploratory multiple orbits & {tmu['query_hits']} & {len(tmu_surv)} & {tmu_disp} \\\\",
        r"\bottomrule",
        r"\end{tabular}}",
        r"\end{table*}",
        "",
    ])


def build_tables_tex(ledger_override=None, *, data_dir: Path | None = None, paper_dir: Path | None = None):
    data_dir = DATA_DIR if data_dir is None else data_dir
    paper_dir = PAPER_DIR if paper_dir is None else paper_dir
    J = _read_json(data_dir, "referee_hardened_campbell_mcmc.json")
    IPD_MAP = _read_json(data_dir, "ipd_all_source_astrometry.json")
    PM_M, PM_MG, _ = pipe29.load_mamajek_v20220416(data_dir=data_dir)
    # TABLE 1: ID-exact Selection-Flow Ledger DERIVED DYNAMICALLY from selection_ledger.json (R6 COMPLETE!)
    led = ledger_override if ledger_override is not None else _read_json(data_dir, "selection_ledger.json")
    t1 = render_tab1_tex(led)

    # TABLE 2: Orbital & Mass Posteriors (single-rounded plx_snr from exact draws!)
    t2_lines = [r"""\begin{table*}[!htbp]
\centering
\caption{Campbell-prior MCMC orbital and mass posteriors (16th/50th/84th percentiles across two independently initialized seeded ensembles, $2\times 32\times 10{,}000$ post-burn production steps after two-stage burn-in) for our 9 primary Gaia DR4 targets and 2 separated borderline systems. Parallax $\varpi_{\rm zp}=\varpi_{\rm obs}-Z$ adds a $0.015$\,mas floor in quadrature.}
\label{tab:orbits}
\footnotesize
\setlength{\tabcolsep}{3.0pt}
\resizebox{\textwidth}{!}{%
\begin{tabular}{@{}llccccccccccc@{}}
\toprule
Gaia DR4 \texttt{source\_id} & Class & $G$ & $M_{G,0}$ & $m_1$ & $P$ & $e$ & $i$ & $a_0$ & $\varpi_{\rm zp}$ (SNR) & $m_2$ & $P_{>1.4}$ & $P_{>2.0}$ \\
 & & (mag) & (mag) & ($M_\odot$) & (d) & & (deg) & (mas) & (mas) & ($M_\odot$) & (\%) & (\%) \\
\midrule"""]
    for idx, sid_s in enumerate(ALL11):
        if idx == len(PRIMARY_SIDS):
            t2_lines.append(r"\midrule")
            t2_lines.append(r"\multicolumn{13}{l}{\textit{Borderline / separated systems (excluded from primary 9; shown for transparency)}} \\")
        r = J[sid_s]
        npz_s = np.load(data_dir / "posterior_draws" / f"{sid_s}.npz")
        pq_exact = np.percentile(npz_s["plx_zp"], [16.0, 50.0, 84.0])
        plx_snr_exact = float(2.0 * pq_exact[1] / max(1e-9, pq_exact[2] - pq_exact[0]))
        p_dec = 2 if r["P_q"][1] < 200 else 1
        t2_lines.append(
            f"\\texttt{{{sid_s}}} & {r['class_label']} & {r['G_mag']:.2f} & {r['M_G0']:.2f} & "
            f"${r['m1_prior'][0]:.2f}\\pm{r['m1_prior'][1]:.2f}$ & {fmt_pm(r['P_q'], p_dec)} & "
            f"{fmt_pm(r['e_q'], 3)} & ${r['inc_q'][1]:.1f}$ & ${r['a0_q'][1]:.2f}$ & "
            f"${r['plx_zp_q'][1]:.3f}$ ({plx_snr_exact:.1f}$\\sigma$) & {fmt_pm(r['m2_q'], 3)} & "
            f"{100*r['P_gt_1p40']:.1f} & {100*r['P_gt_2p00']:.1f} \\\\"
        )
    r16 = J["1635907555050148992"]
    l16 = r16["fluxratio_l_zp_q"]
    t2_lines.append(r"""\bottomrule
\end{tabular}}
\begin{flushleft}\footnotesize
\textit{Notes:} Auto-generated directly from \texttt{referee\_hardened\_campbell\_mcmc.json} and archived posterior draws. Borderline systems: \texttt{1635907555050148992} shows a descriptive companion-light excess $l_{\rm zp}=""" +
        f"+{l16[1]:.3f}^{{+{l16[2]-l16[1]:.3f}}}_{{-{l16[1]-l16[0]:.3f}}}$" +
        r""" ($\sim 1.9$ half-widths above zero); \texttt{4621487687849776768} has a catalogued Gaia DR4 neighbor at $4.48''$.
\end{flushleft}
\end{table*}
""")
    t2 = "\n".join(t2_lines)

    # TABLE 3: Fit Quality, Exact Unrounded ESA K35, Exact ESA IPD & Single-Rounded Ensemble Diagnostics!
    t3_lines = [r"""\begin{table*}[!htbp]
\centering
\caption{Raw-epoch fit diagnostics, exact ESA DR4 \S15.19.3.6 K3/K5 scan-harmonic contrasts ($\Delta\chi^2_{\rm K35}\equiv\chi^2_{\rm 5p+3\psi,5\psi}-\chi^2_{\rm AL,MAP}$ computed from unrounded formal-error operands on the saved AL mask), keyed \texttt{gaiadr4.all\_source\_astrometry} IPD amplitudes, and ensemble-aware mixing diagnostics across the two independent 32-walker ensembles.}
\label{tab:diagnostics}
\footnotesize
\setlength{\tabcolsep}{3.3pt}
\resizebox{\textwidth}{!}{%
\begin{tabular}{@{}lccccccccccc@{}}
\toprule
Gaia DR4 \texttt{source\_id} & $N_{\rm AL}$ (clip) & $N_{\rm RV}$ (clip) & CCD $\chi^2_\nu$ & $\chi^2_{\nu,\rm AL}$ & $\Delta\chi^2_{\rm K35}$ & $k_2$ & $|\Omega_{\rm ax}-\bar{\psi}|$ & $\Delta_{\rm ens} m_2$ & $\Delta\ln\mathcal{L}_{\rm w}$ & $N_{\rm prod}/\tau$ & $\mathrm{IPD}_{\rm amp}$ \\
 & & & & & (ESA $m=3,5$) & & (deg) & ($M_\odot$) & (max gap) & & (ESA) \\
\midrule"""]
    for idx, sid_s in enumerate(ALL11):
        if idx == len(PRIMARY_SIDS):
            t3_lines.append(r"\midrule")
        r = J[sid_s]
        if sid_s not in IPD_MAP:
            raise KeyError(f"Missing keyed IPD entry for {sid_s}")
        ipd_val = float(IPD_MAP[sid_s]["ipd_gof_harmonic_amplitude"])
        dchi2_k35 = compute_exact_unrounded_dchi2_k35(sid_s, data_dir=data_dir)
        n_rv_s = f"{r['n_rv_used']} ({r['n_rv_clipped']})" if r["n_rv_used"] > 0 else "---"
        t3_lines.append(
            f"\\texttt{{{sid_s}}} & {r['n_astro_used']} ({r['n_astro_clipped']}) & {n_rv_s} & "
            f"{r['med_ccd_rchi2']:.2f} & {r['rchi2_al_coupled_map']:.2f} & {dchi2_k35:,.1f} & "
            f"{r['k2_scan']:.3f} & {r['dOm_psi_deg']:.1f} & {r['ens_delta_m2_msun']:.4f} & "
            f"{r['max_walker_lp_gap']:.3f} & {r['n_tau_span']:.1f} & {ipd_val:.3f} \\\\"
        )
    t3_lines.append(r"""\bottomrule
\end{tabular}}
\begin{flushleft}\footnotesize
\textit{Notes:} $\Delta_{\rm ens} m_2 \equiv |\mathrm{med}(m_2)_{\rm ens\,0}-\mathrm{med}(m_2)_{\rm ens\,1}|$ measures Monte Carlo agreement between the two independent ensembles; $\Delta\ln\mathcal{L}_{\rm w} \equiv \max\ln p - \min_w \mathrm{med}_t\ln p_{w,t}$ (per-target maximum across the two ensembles, spanning $3.131\text{--}5.326$ across all 12 modeled targets and $3.093\text{--}5.326$ across all 24 individual ensembles) confirms zero trapped outlier walkers. All 9 primary systems have zero Gaia DR4 neighbors within $5''$; \texttt{4621487687849776768} has one at $4.48''$. For \texttt{110657} (\texttt{163590}), formal-error joint $\chi^2_{\nu,\rm joint}=1.05$ ($1.05$).
\end{flushleft}
\end{table*}
""")
    t3 = "\n".join(t3_lines)

    # TABLE 4: Stability & Real Mamajek v2022.04.16 Companion-to-Observed-Total Flux Ratios
    t4_lines = [r"""\begin{table*}[!htbp]
\centering
\caption{Coplanar prograde Mardling--Aarseth inner-orbit stability ceilings (computed at adopted $m_1$ center and final medians $P,e,m_2$) and companion-to-observed-total $G$-band flux ratios $f_{\rm tot}\equiv F_{\rm model}/F_{\rm obs,tot}$ interpolated directly from the published Mamajek v2022.04.16 dwarf sequence (\texttt{EEM\_dwarf\_UBVIJHK\_colors\_Teff.txt}) at $m_{2,16\%}$ (omitting WD flux in WD+MS entries).}
\label{tab:impostor}
\footnotesize
\setlength{\tabcolsep}{3.0pt}
\resizebox{\textwidth}{!}{%
\begin{tabular}{@{}lccccccc >{\raggedright\arraybackslash}p{4.8cm}@{}}
\toprule
Gaia DR4 \texttt{source\_id} & $m_{2,16\%}$ & $a_{\rm in,max}$ & $P_{\rm in,max}$ & $f_{\rm tot}$(MS) & $f_{\rm tot}$(MS+MS) & $f_{\rm tot}$(0.90\,WD & $f_{\rm tot}$(1.10\,WD & Viable dark / faint alternatives \\
 & ($M_\odot$) & ($R_\odot$) & & & & +MS) & +MS) & \\
\midrule"""]
    for sid_s in PRIMARY_SIDS:
        r = J[sid_s]
        imp = r["impostor_f_comp_over_total_at_m2_16pct"]
        pin_s = f"{r['P_in_max_hr']:.1f}\\,h" if r["P_in_max_days"] < 2.0 else f"{r['P_in_max_days']:.1f}\\,d"
        t4_lines.append(
            f"\\texttt{{{sid_s}}} & {r['m2_q'][0]:.2f} & {r['a_in_max_rsun']:.1f} & {pin_s} & "
            f"{fmt_ratio(imp['MS'])} & {fmt_ratio(imp['MSMS'])} & {fmt_ratio(imp['WD09_MS'])} & "
            f"{fmt_ratio(imp['WD11_MS'])} & {VIABLE_NOTE[sid_s]} \\\\"
        )
    # Exact separate near-median-total-mass example for 110657 (0.90 WD + 0.45 MS)
    r11 = J["1106573382943852032"]
    mg0_11 = r11["G_mag"] + 5.0 * math.log10(r11["plx_zp_q"][1]) - 10.0 - r11["A_G_used"]
    f_09_045 = 10.0 ** (-0.4 * (float(np.interp(0.45, PM_M, PM_MG)) - mg0_11))
    t4_lines.append(
        r"\bottomrule" + "\n" +
        r"\end{tabular}}" + "\n" +
        r"\begin{flushleft}\footnotesize" + "\n" +
        r"\textit{Notes:} Table columns evaluate splits at each system's 16th-percentile companion mass $m_{2,16\%}$ (for \texttt{1106573382943852032}, $m_{2,16\%}=1.281\,M_\odot$ gives a $0.381\,M_\odot$ residual dwarf at $f_{\rm tot}=0.014$). "
        f"As a separate near-median-total-mass example ($1.35\\,M_\\odot$) discussed in \\S\\ref{{sec:results}}, a $0.90\\,M_\\odot$ WD + $0.45\\,M_\\odot$ M-dwarf gives $f_{{\\rm tot}}={f_09_045:.4f}$ omitting WD light. "
        r"The Mamajek v2022.04.16 dwarf sequence is an empirical Gaia DR2 mean locus whose intrinsic metallicity/age scatter is unpropagated (for the $0.45\,M_\odot$ example, brightening the dwarf by only $0.27\,$mag reaches \texttt{110657}'s conditional $f_{95\%,l\ge 0}=0.0352$ line before adding WD light); these ratios are deterministic photometric benchmarks rather than SED-fit exclusion probabilities." + "\n" +
        r"\end{flushleft}" + "\n" +
        r"\end{table*}" + "\n"
    )
    t4 = "\n".join(t4_lines)

    # TABLE 5: Exact J2017.5 Coordinates & 2027-2030 UTC Periastron Windows
    t5_lines = [r"""\begin{table*}[!htbp]
\centering
\caption{Exact Gaia DR4 J2017.5 coordinates, $G$ magnitudes, predicted (or measured, for \texttt{1106573382943852032}) RV semi-amplitudes $K_1$ assuming a dark companion, and posterior BJD(TCB)$\to$UTC next-periastron windows (first passage after 2027-01-01; 16th--84th percentile range) for our 9 primary targets.}
\label{tab:followup}
\footnotesize
\setlength{\tabcolsep}{3.5pt}
\resizebox{\textwidth}{!}{%
\begin{tabular}{@{}llccccccc@{}}
\toprule
Gaia DR4 \texttt{source\_id} & Class & RA (J2017.5) & Dec (J2017.5) & $G$ & $P$ & $K_1$ & $2K_1$ & Next $T_p$ (UTC) \\
 & & (deg) & (deg) & (mag) & (d) & ($\mathrm{km\,s^{-1}}$) & ($\mathrm{km\,s^{-1}}$) & median [16th--84th] \\
\midrule"""]
    for sid_s in PRIMARY_SIDS:
        r = J[sid_s]
        K = r["K1_kms_q"]
        tp = r["next_periastron_utc_q"]
        tp_str = f"{tp[1]} [{tp[0]}..{tp[2]}]" if tp[0] != tp[2] else f"{tp[1]} [$\\pm 1$\\,d]"
        dec_sign = "+" if r["dec_deg"] >= 0 else "$-$"
        p_s = f"{r['P_q'][1]:.2f}" if r["P_q"][1] < 200 else f"{r['P_q'][1]:.1f}"
        t5_lines.append(
            f"\\texttt{{{sid_s}}} & {r['class_label']} & {r['ra_deg']:.5f} & {dec_sign}{abs(r['dec_deg']):.5f} & "
            f"{r['G_mag']:.2f} & {p_s} & {fmt_pm(K, 1)} & {2*K[1]:.0f} & \\texttt{{{tp_str}}} \\\\"
        )
    t5_lines.append(r"""\bottomrule
\end{tabular}}
\begin{flushleft}\footnotesize
\textit{Notes:} Coordinates are rounded once from unrounded \texttt{gaia\_source} J2017.5 positions. For astrometry-only targets, RV sign depends on the unresolved $180^\circ$ $(\omega,\Omega)$ node branch, and near-circular systems (\texttt{395319}, \texttt{398578}) exhibit broad periastron-phase windows where quadrature sampling is more informative than periastron alone.
\end{flushleft}
\end{table*}
""")
    t5 = "\n".join(t5_lines)

    for fn, content in [
        ("tab1_selection.tex", t1), ("tab2_orbits.tex", t2), ("tab3_diagnostics.tex", t3),
        ("tab4_impostor.tex", t4), ("tab5_followup.tex", t5),
    ]:
        (paper_dir / fn).write_text(content, encoding="utf-8")
    (paper_dir / "tables_auto.tex").write_text("\n".join([t1, t2, t3, t4, t5]), encoding="utf-8")
    print("Generated all 5 auto-tables (tab1_selection..tab5_followup) cleanly!")


def make_fig0_hero():
    J = _read_json(DATA_DIR, "referee_hardened_campbell_mcmc.json")
    DPAC_BH = _read_json(DATA_DIR, "dpac_bh_two_body_orbit.json")
    fig = plt.figure(figsize=(11.6, 4.35))
    outer = gridspec.GridSpec(1, 2, width_ratios=[1.22, 1.0], wspace=0.14)
    ax_mp = fig.add_subplot(outer[0])

    c1 = [(x["period"], x["m2"]) for x in DPAC_BH if x.get("m2") is not None and x.get("period") is not None and x.get("confidence_level") == 1]
    c2 = [(x["period"], x["m2"]) for x in DPAC_BH if x.get("m2") is not None and x.get("period") is not None and x.get("confidence_level") == 2]
    c3 = [(x["period"], x["m2"]) for x in DPAC_BH if x.get("m2") is not None and x.get("period") is not None and x.get("confidence_level") == 3]
    ax_mp.scatter([p for p, _ in c3], [m for _, m in c3], s=14, c="#c5c5c5", alpha=0.65, edgecolors="none", zorder=1, label=f"DPAC Refuted/unrel. ({len(c3)}/71 w/ $m_2$)")
    ax_mp.scatter([p for p, _ in c2], [m for _, m in c2], s=22, c="#7f8c8d", marker="d", alpha=0.80, edgecolors="none", zorder=2, label=f"DPAC Uncertain ({len(c2)}/29 w/ $m_2$)")
    ax_mp.scatter([p for p, _ in c1], [m for _, m in c1], s=26, c="#34495e", marker="s", alpha=0.88, edgecolors="white", lw=0.35, zorder=3, label=f"DPAC Solid BH ({len(c1)}/26)")

    ax_mp.axhspan(2.2, 5.0, color="#f7e6c4", alpha=0.45, zorder=0)
    ax_mp.axhline(1.40, color="#666666", ls="--", lw=0.95, zorder=1)
    ax_mp.text(1.5, 1.43, r"Chandrasekhar ($1.40\,M_\odot$)", fontsize=7.1, color="#444444", va="bottom")
    ax_mp.text(1.5, 3.65, r"Lower mass gap ($2.2\text{–}5\,M_\odot$)", fontsize=7.1, color="#8a5a00", va="center")

    offsets = {
        "1106573382943852032": (0.86, 0.72),
        "3529448096281322368": (0.88, 1.44),
        "2820326936759269760": (1.85, 0.58),
        "3953192181044704896": (1.72, 1.42),
        "3985781052856829440": (0.98, 0.66),
    }
    seen_grp = set()
    grp_lbl = {
        "TIER1_ASB1": "Tier-1 Joint Astro+RV (1)",
        "MDWARF": "High-$|b|$ M-dwarfs (3)",
        "WD": "146-pc DA White Dwarf (1)",
        "HISNR_FGK": "High-SNR FGK dwarfs (4)",
        "BORDER_ASB1": "Borderline (2, open)",
        "BORDER_NBR": "Borderline (2, open)",
    }
    for sid_s in ALL11:
        r = J[sid_s]
        grp = r["group"]
        is_b = grp.startswith("BORDER")
        P = r["P_q"][1]
        m2_lo, m2_m, m2_hi = r["m2_q"]
        lbl_key = "BORDER" if is_b else grp
        lbl = grp_lbl[grp] if lbl_key not in seen_grp else None
        seen_grp.add(lbl_key)
        ax_mp.errorbar(
            P, m2_m, yerr=[[m2_m - m2_lo], [m2_hi - m2_m]],
            fmt=MRK[grp], color=COL[grp], mfc="white" if is_b else COL[grp],
            ms=9.5 if grp == "TIER1_ASB1" else 6.0, lw=1.25, capsize=2.2,
            mec="#111111" if not is_b else "#666666", mew=0.65, zorder=7 if not is_b else 4, label=lbl,
        )
        if sid_s in offsets:
            fx, fy = offsets[sid_s]
            ax_mp.annotate(
                sid_s[:6], xy=(P, m2_m), xytext=(P * fx, m2_m * fy),
                fontsize=7.3, fontweight="bold", color=COL[grp],
                arrowprops=dict(arrowstyle="-", color=COL[grp], lw=0.65, alpha=0.8),
                ha="center", va="center", zorder=8,
            )

    ax_mp.set_xscale("log")
    ax_mp.set_yscale("log")
    ax_mp.set_xlim(1.2, 5500)
    ax_mp.set_ylim(0.75, 45)
    ax_mp.set_xlabel(r"Orbital Period $P$ (days)")
    ax_mp.set_ylabel(r"Companion Mass $m_2$ ($M_\odot$, Campbell MCMC)")
    ax_mp.set_title(r"(a) Our 9 Brand-New Candidates vs. All 86 Point-$m_2$ DPAC BH Rows", fontsize=9.2)
    ax_mp.grid(alpha=0.20, which="both")
    ax_mp.legend(loc="upper left", fontsize=6.4, frameon=True, framealpha=0.93, ncol=1)

    inner = gridspec.GridSpecFromSubplotSpec(2, 2, subplot_spec=outer[1], wspace=0.06, hspace=0.08)
    hero_cuts = [
        ("1106573382943852032", CUT_DIR / "ps1_1106573382943852032.jpg", 0.250, "PS1",  "G5V (ASB1)"),
        ("3529448096281322368", CUT_DIR / "lsdr10_3529448096281322368.jpg", 0.262, "LS10", "M1V (2.65\" nbr)"),
        ("3985781052856829440", CUT_DIR / "lsdr10_3985781052856829440.jpg", 0.262, "LS10", "146-pc DA WD"),
        ("2820326936759269760", CUT_DIR / "lsdr10_2820326936759269760.jpg", 0.262, "LS10", "M3V"),
    ]
    for ci_idx, (sid_s, path, pxsc, surv, tag) in enumerate(hero_cuts):
        ax_c = fig.add_subplot(inner[ci_idx // 2, ci_idx % 2])
        img = np.array(Image.open(path))
        ny, nx = img.shape[:2]
        ax_c.imshow(img, origin="upper")
        cx, cy = nx / 2.0, ny / 2.0
        col = COL[J[sid_s]["group"]]
        gap, arm = 6.5, 15.0
        for (x0, x1, y0, y1) in [(cx - arm, cx - gap, cy, cy), (cx + gap, cx + arm, cy, cy),
                                 (cx, cx, cy - arm, cy - gap), (cx, cx, cy + gap, cy + arm)]:
            ax_c.plot([x0, x1], [y0, y1], color=col, lw=1.35)
        bar_px = 5.0 / pxsc
        bx0, by0 = nx - bar_px - 8, ny - 10
        ax_c.plot([bx0, bx0 + bar_px], [by0, by0], color="white", lw=1.8)
        ax_c.text(bx0 + 0.5 * bar_px, by0 - 3.5, r'$5^{\prime\prime}$', color="white", fontsize=7.0, ha="center", va="bottom", fontweight="bold")
        m2_m = J[sid_s]["m2_q"][1]
        ax_c.text(4, 9, f"{sid_s[:6]} · {tag}\n$m_2={m2_m:.2f}\\,M_\\odot$ ({surv})",
                  color="white", fontsize=6.7, fontweight="bold", va="top", ha="left",
                  bbox=dict(boxstyle="round,pad=0.20", facecolor="black", alpha=0.62, edgecolor="none"))
        ax_c.set_xticks([])
        ax_c.set_yticks([])
        for sp in ax_c.spines.values():
            sp.set_edgecolor(col)
            sp.set_linewidth(1.35)
        if ci_idx == 0:
            ax_c.set_title(r"(b) Real Optical Cutouts ($33.5'' \times 33.5''$)", fontsize=9.2, loc="left", pad=4)

    fig.subplots_adjust(left=0.065, right=0.985, top=0.91, bottom=0.125)
    fig.savefig(FIG_DIR / "fig0_page1_hero.pdf")
    fig.savefig(FIG_DIR / "fig0_page1_hero.png", dpi=180)
    plt.close(fig)


def make_fig1_cmd_and_orbits():
    J = _read_json(DATA_DIR, "referee_hardened_campbell_mcmc.json")
    ALL_META = {
        **_read_json(DATA_DIR, "finalists_metadata.json"),
        **_read_json(DATA_DIR, "new6_highsnr_metadata.json"),
    }
    _, PM_MG, PM_BR = pipe29.load_mamajek_v20220416(data_dir=DATA_DIR)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), gridspec_kw={"width_ratios": [1.05, 1.05]})

    # R1 FIX: Plot ACTUAL Mamajek v2022.04.16 (Bp-Rp, M_G) sequence directly from archived file!
    mask_ms = (PM_BR >= -0.3) & (PM_BR <= 3.15) & (PM_MG >= 2.5) & (PM_MG <= 15.0)
    ax1.plot(PM_BR[mask_ms], PM_MG[mask_ms], "-", color="#888888", lw=2.3, alpha=0.65, label="Mamajek v2022.04.16 MS locus")
    # Schematic WD cooling guide (explicitly labeled schematic!)
    wd_bprp = np.array([-0.30, 0.00, 0.30, 0.60, 0.90, 1.25])
    wd_mg   = np.array([10.30, 11.35, 12.30, 13.15, 14.00, 14.85])
    ax1.plot(wd_bprp, wd_mg, ":", color="#5d8aa8", lw=1.7, alpha=0.75, label="Schematic DA WD cooling guide")

    cmd_off = {
        "1106573382943852032": (-0.42, -0.35),
        "3529448096281322368": (-0.44, -0.55),
        "2820326936759269760": (-0.48, -0.45),
        "3953192181044704896": (0.28, -0.55),
        "3985781052856829440": (0.45, -0.15),
        "3723361785181985280": (0.45, 0.35),
        "3715719801411960320": (0.42, -0.60),
        "5382685703794320768": (0.44, -0.05),
        "5400670862165771008": (-0.46, 0.55),
    }
    for sid_s in ALL11:
        r = J[sid_s]
        grp = r["group"]
        is_b = grp.startswith("BORDER")
        gs = ALL_META[sid_s]["gaia_source"]
        bprp_raw = float(gs.get("bp_rp") or 0.8)
        bprp0 = bprp_raw - 0.50 * r["A_G_used"]
        mg0 = r["M_G0"]
        ax1.scatter(bprp0, mg0, s=115 if grp == "TIER1_ASB1" else 48,
                    marker=MRK[grp], c="white" if is_b else COL[grp],
                    edgecolors="#111111" if not is_b else "#666666", lw=0.8, zorder=6 if not is_b else 4)
        if sid_s in cmd_off:
            dx, dy = cmd_off[sid_s]
            ax1.annotate(sid_s[:6], xy=(bprp0, mg0), xytext=(bprp0 + dx, mg0 + dy),
                         fontsize=7.0, color=COL[grp], fontweight="bold" if grp != "HISNR_FGK" else "normal",
                         arrowprops=dict(arrowstyle="-", color=COL[grp], lw=0.55, alpha=0.7),
                         ha="center", va="center")
    ax1.invert_yaxis()
    ax1.set_xlim(-0.35, 3.10)
    ax1.set_ylim(15.2, 2.8)
    ax1.set_xlabel(r"Dereddened Gaia Color $(G_{\rm BP} - G_{\rm RP})_0$ (mag)")
    ax1.set_ylabel(r"Absolute Magnitude $M_{G,0}$ (mag)")
    ax1.set_title("(a) Dereddened Gaia DR4 Color–Magnitude Diagram")
    ax1.grid(alpha=0.22)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.2)

    E_grid = np.linspace(0.0, 2.0 * np.pi, 400)
    orb_sids = [
        ("3985781052856829440", "#1f618d", "-",  "398578 (DA WD)"),
        ("2820326936759269760", "#d35400", "-",  "282032 (M3V)"),
        ("3953192181044704896", "#e67e22", "--", "395319 (M2V)"),
        ("3529448096281322368", "#a04000", "-.", "352944 (M1V)"),
        ("1106573382943852032", "#c0392b", "-",  "110657 (G5V, ASB1)"),
    ]
    for sid_s, col, ls, lbl in orb_sids:
        mp = J[sid_s]["map_params"]
        A, B, F, G = pipe29.campbell_to_thiele_innes(mp["a0"], math.radians(mp["inc_deg"]), math.radians(mp["om_deg"]), math.radians(mp["Om_deg"]))
        e = mp["e"]
        Xo = np.cos(E_grid) - e
        Yo = math.sqrt(1.0 - e * e) * np.sin(E_grid)
        d_dec = A * Xo + F * Yo
        d_ra  = B * Xo + G * Yo
        ax2.plot(d_ra, d_dec, ls=ls, color=col, lw=2.0 if sid_s in ("3985781052856829440", "1106573382943852032") else 1.55,
                 label=f"{lbl}: $a_0={mp['a0']:.2f}$ mas")
        ax2.scatter([B * (1 - e)], [A * (1 - e)], s=22, color=col, zorder=6)

    ax2.scatter([0], [0], s=42, marker="+", color="#111111", lw=1.2, zorder=7)
    ax2.set_aspect("equal", "box")
    ax2.set_xlim(13.5, -13.5)
    ax2.set_ylim(-12.5, 13.5)
    ax2.set_xlabel(r"$\Delta\alpha^*$ East (mas)")
    ax2.set_ylabel(r"$\Delta\delta$ North (mas)")
    ax2.set_title(r"(b) Posterior MAP Sky-Projected Photocenter Orbits")
    ax2.grid(alpha=0.22)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=6.9)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_cmd_and_orbits.pdf")
    fig.savefig(FIG_DIR / "fig1_cmd_and_orbits.png", dpi=180)
    plt.close(fig)


def make_fig2_flagship_joint():
    J = _read_json(DATA_DIR, "referee_hardened_campbell_mcmc.json")
    PM_M, PM_MG, _ = pipe29.load_mamajek_v20220416(data_dir=DATA_DIR)
    sid_s = "1106573382943852032"
    r = J[sid_s]
    al = eval_coupled_map_al(sid_s)
    rv_t, rv_v, rv_e = pipe29.load_raw_rv(int(sid_s))
    m_info = json.loads((MASKS_DIR / f"{sid_s}.json").read_text(encoding="utf-8"))
    rv_mask = np.array(m_info["rv_mask"], dtype=bool)
    gam = float(al["npz"]["gam_map"][0])
    K1_map = float(math.exp(al["th"][7]))
    P, e, om, lam0 = al["P"], al["e"], al["om"], al["lam0"]

    fig = plt.figure(figsize=(11.4, 7.5))
    outer_gs = gridspec.GridSpec(2, 1, height_ratios=[1.65, 1.0], hspace=0.34)
    top_gs = gridspec.GridSpecFromSubplotSpec(2, 2, subplot_spec=outer_gs[0], height_ratios=[2.3, 0.9], hspace=0.07, wspace=0.23)
    bot_gs = gridspec.GridSpecFromSubplotSpec(1, 2, subplot_spec=outer_gs[1], wspace=0.23)

    ax_al = fig.add_subplot(top_gs[0, 0])
    ax_al_r = fig.add_subplot(top_gs[1, 0], sharex=ax_al)
    ok = al["mask"]
    ax_al.errorbar(al["t"][ok], al["w_obs_orb"][ok], yerr=al["sig"][ok], fmt="o", ms=3.0, color="#204a87", alpha=0.85, lw=0.7, label=f"Accepted AL ({ok.sum()} transits)")
    if (~ok).any():
        ax_al.errorbar(al["t"][~ok], al["w_obs_orb"][~ok], yerr=al["sig"][~ok], fmt="x", ms=5.0, color="#c0392b", lw=0.8, label=f"Clipped $>3.5\\sigma$ ({(~ok).sum()})")
    ax_al.scatter(al["t"][ok], al["w_mod_orb"][ok], s=14, marker="_", color="#d35400", lw=1.5, zorder=5, label=f"Coupled MAP ($a_0={al['a0']:.3f}$ mas)")
    ax_al.set_ylabel(r"Orbital AL Signal $w_{\rm orb}$ (mas)")
    ax_al.set_title(r"(a) Raw 1D Along-Scan Astrometry (Highest Sampled Posterior)")
    ax_al.legend(loc="upper right", fontsize=7.0, frameon=True, framealpha=0.92)
    ax_al.grid(alpha=0.20)
    plt.setp(ax_al.get_xticklabels(), visible=False)

    ax_al_r.axhline(0.0, color="#333333", lw=0.8)
    ax_al_r.errorbar(al["t"][ok], al["res"][ok], yerr=al["sig"][ok], fmt="o", ms=2.5, color="#204a87", alpha=0.8, lw=0.6)
    ax_al_r.set_xlabel(r"Barycentric Time $t - \mathrm{J2010.0}$ (days)")
    ax_al_r.set_ylabel("Resid.\n(mas)")
    ax_al_r.text(0.02, 0.90, f"AL RMS = {r['rms_al_coupled_mas']:.3f} mas · formal $\\chi^2_{{\\nu,\\rm AL}}={r['rchi2_al_coupled_map']:.2f}$",
                 transform=ax_al_r.transAxes, fontsize=7.1, va="top",
                 bbox=dict(boxstyle="round,pad=0.15", facecolor="white", alpha=0.85, edgecolor="none"))
    ax_al_r.grid(alpha=0.20)

    ax_rv = fig.add_subplot(top_gs[0, 1])
    ax_rv_r = fig.add_subplot(top_gs[1, 1], sharex=ax_rv)
    M_rv = (lam0 - om) + 2.0 * np.pi * (rv_t - pipe29.T_REF) / P
    ph_rv = (M_rv / (2.0 * np.pi)) % 1.0
    Er_all = pipe29.solve_kepler(M_rv, e)
    nu_all = 2.0 * np.arctan2(math.sqrt(1.0 + e) * np.sin(0.5 * Er_all), math.sqrt(1.0 - e) * np.cos(0.5 * Er_all))
    v_mod_all = gam + K1_map * (np.cos(nu_all + om) + e * math.cos(om))
    res_rv = rv_v - v_mod_all

    ph_grid = np.linspace(0.0, 1.0, 500)
    Eg = pipe29.solve_kepler(2.0 * np.pi * ph_grid, e)
    nug = 2.0 * np.arctan2(math.sqrt(1.0 + e) * np.sin(0.5 * Eg), math.sqrt(1.0 - e) * np.cos(0.5 * Eg))
    vg = gam + K1_map * (np.cos(nug + om) + e * math.cos(om))

    ax_rv.plot(ph_grid, vg, "-", color="#c0392b", lw=1.8, label=f"Coupled MAP ($K_1={K1_map:.2f}\\,\\mathrm{{km\\,s^{{-1}}}}$)")
    ax_rv.errorbar(ph_rv[rv_mask], rv_v[rv_mask], yerr=rv_e[rv_mask], fmt="o", ms=3.3, color="#16807c", alpha=0.88, lw=0.7, label=f"Accepted RVS ({rv_mask.sum()} epochs)")
    if (~rv_mask).any():
        ax_rv.errorbar(ph_rv[~rv_mask], rv_v[~rv_mask], yerr=rv_e[~rv_mask], fmt="x", ms=5.5, color="#c0392b", lw=0.9, label=f"Clipped $>3.5\\sigma$ ({(~rv_mask).sum()})")
    ax_rv.set_ylabel(r"Radial Velocity ($\mathrm{km\,s^{-1}}$)")
    ax_rv.set_title(r"(b) Phase-Folded RVS Velocities ($\omega_{\rm RV}\equiv\omega_{\rm astro}$)")
    ax_rv.legend(loc="lower right", fontsize=7.0, frameon=True, framealpha=0.92)
    ax_rv.grid(alpha=0.20)
    plt.setp(ax_rv.get_xticklabels(), visible=False)

    ax_rv_r.axhline(0.0, color="#333333", lw=0.8)
    ax_rv_r.errorbar(ph_rv[rv_mask], res_rv[rv_mask], yerr=rv_e[rv_mask], fmt="o", ms=2.6, color="#16807c", alpha=0.82, lw=0.6)
    ax_rv_r.set_xlabel(r"Orbital Mean-Anomaly Phase $\phi$ (Periastron at $\phi=0$)")
    ax_rv_r.set_ylabel("Resid.\n(km/s)")
    ax_rv_r.text(0.02, 0.90, f"RV RMS = {r['rms_rv_coupled_kms']:.2f} km/s · formal $\\chi^2_{{\\nu,\\rm joint}}={r['rchi2_joint_coupled_map']:.2f}$",
                 transform=ax_rv_r.transAxes, fontsize=7.1, va="top",
                 bbox=dict(boxstyle="round,pad=0.15", facecolor="white", alpha=0.85, edgecolor="none"))
    ax_rv_r.grid(alpha=0.20)

    ax_m2 = fig.add_subplot(bot_gs[0, 0])
    m2_s = al["npz"]["m2"]
    ax_m2.hist(m2_s, bins=42, density=True, color="#c0392b", alpha=0.55, edgecolor="#7b241c", lw=0.5)
    ax_m2.axvline(r["m2_q"][1], color="#111111", lw=1.4, label=f"Median $m_2 = {r['m2_q'][1]:.3f}^{{+{r['m2_q'][2]-r['m2_q'][1]:.3f}}}_{{-{r['m2_q'][1]-r['m2_q'][0]:.3f}}}\\,M_\\odot$")
    ax_m2.axvline(1.40, color="#555555", ls="--", lw=1.1, label=f"Chandrasekhar $1.40\\,M_\\odot$ ($P>1.40={100*r['P_gt_1p40']:.1f}\\%$)")
    ax_m2.set_xlabel(r"Companion Mass $m_2$ ($M_\odot$)")
    ax_m2.set_ylabel("Posterior Density")
    ax_m2.set_title(r"(c) Coupled Campbell-Prior Companion Mass Posterior")
    ax_m2.legend(loc="upper right", fontsize=7.0, frameon=True, framealpha=0.92)
    ax_m2.grid(alpha=0.20)

    # R1 FIX: Exact unrounded Mamajek v2022.04.16 companion / primary l = f / (1 - f)!
    mg0_11 = r["G_mag"] + 5.0 * math.log10(r["plx_zp_q"][1]) - 10.0 - r["A_G_used"]
    f_msms = 2.0 * (10.0 ** (-0.4 * (float(np.interp(0.5 * r["m2_q"][0], PM_M, PM_MG)) - mg0_11)))
    l_msms = f_msms / (1.0 - f_msms)
    ax_l = fig.add_subplot(bot_gs[0, 1])
    l_s = al["npz"]["l_zp"]
    ax_l.hist(l_s, bins=42, density=True, color="#204a87", alpha=0.55, edgecolor="#15325c", lw=0.5)
    ax_l.axvline(0.0, color="#333333", ls=":", lw=1.1)
    ax_l.axvline(r["fluxratio_l_95upper_signed"], color="#d35400", ls="--", lw=1.3, label=f"Signed $q_{{95}}(l)={r['fluxratio_l_95upper_signed']:.4f}$")
    ax_l.axvline(r["fluxratio_l_95upper_nonneg"], color="#c0392b", ls="-", lw=1.4, label=f"Cond. $q_{{95}}(l\\mid l\\geq 0)={r['fluxratio_l_95upper_nonneg']:.4f}$")
    ax_l.axvline(l_msms, color="#16807c", ls="-.", lw=1.2, label=f"Equal MS+MS (PM22): $l={l_msms:.3f}$")
    ax_l.set_xlim(-0.08, 0.42)
    ax_l.set_xlabel(r"Companion-to-Primary Flux Ratio $l_{\rm zp} = F_2 / F_1$")
    ax_l.set_ylabel("Posterior Density")
    ax_l.set_title(r"(d) Companion Light Constraint ($\varepsilon_{\rm zp} = a_0 / a_{1,\rm zp}$)")
    ax_l.legend(loc="upper right", fontsize=6.8, frameon=True, framealpha=0.92)
    ax_l.grid(alpha=0.20)

    fig.suptitle(r"Gaia DR4 1106573382943852032: Tier-1 Joint Astrometry + RVS Dark Companion ($P=101.64$ d, $e=0.705$)", fontsize=10.6, fontweight="bold", y=0.985)
    fig.subplots_adjust(left=0.075, right=0.98, top=0.92, bottom=0.075)
    fig.savefig(FIG_DIR / "fig2_flagship_joint_1106573382943852032.pdf")
    fig.savefig(FIG_DIR / "fig2_flagship_joint_1106573382943852032.png", dpi=180)
    plt.close(fig)


def make_fig3_flagship_astrometry():
    J = _read_json(DATA_DIR, "referee_hardened_campbell_mcmc.json")
    fig, axes = plt.subplots(2, 2, figsize=(11.2, 6.2))
    panels = [
        ("3529448096281322368", "(a) 352944 (M1V, $b=+50.7^\\circ$)"),
        ("2820326936759269760", "(b) 282032 (M3V, $b=-42.2^\\circ$)"),
        ("3985781052856829440", "(c) 398578 (146-pc DA WD, $i=90.0^\\circ$)"),
        ("3723361785181985280", "(d) 372336 (K1V, $44\\sigma$ $\\varpi_{\\rm zp}$)"),
    ]
    for ax, (sid_s, title) in zip(axes.ravel(), panels):
        r = J[sid_s]
        al = eval_coupled_map_al(sid_s)
        ok = al["mask"]
        col = COL[r["group"]]
        ax.errorbar(al["t"][ok], al["w_obs_orb"][ok], yerr=al["sig"][ok], fmt="o", ms=3.2, color=col, alpha=0.86, lw=0.75, label=f"Accepted AL ($N={ok.sum()}$)")
        if (~ok).any():
            ax.errorbar(al["t"][~ok], al["w_obs_orb"][~ok], yerr=al["sig"][~ok], fmt="x", ms=5.5, color="#c0392b", lw=0.9, label=f"Clipped ({(~ok).sum()})")
        ax.scatter(al["t"][ok], al["w_mod_orb"][ok], s=16, marker="_", color="#111111", lw=1.45, zorder=5, label="Campbell MAP")
        ax.axhline(0.0, color="#888888", ls=":", lw=0.7)
        ax.set_title(title, fontsize=9.4)
        ax.set_xlabel(r"Barycentric Time $t - \mathrm{J2010.0}$ (days)")
        ax.set_ylabel(r"$w_{\rm orb}$ (mas)")
        ax.grid(alpha=0.20)
        ymin, ymax = ax.get_ylim()
        span = ymax - ymin
        ax.set_ylim(ymin - 0.08 * span, ymax + 0.30 * span)
        info = (f"$P={r['P_q'][1]:.1f}$ d, $e={r['e_q'][1]:.2f}$, $a_0={r['a0_q'][1]:.2f}$ mas\n"
                f"$m_2={r['m2_q'][1]:.2f}^{{+{r['m2_q'][2]-r['m2_q'][1]:.2f}}}_{{-{r['m2_q'][1]-r['m2_q'][0]:.2f}}}\\,M_\\odot$ · formal $\\chi^2_\\nu={r['rchi2_al_coupled_map']:.2f}$")
        ax.text(0.02, 0.96, info, transform=ax.transAxes, va="top", ha="left", fontsize=7.2,
                bbox=dict(boxstyle="round,pad=0.22", facecolor="white", alpha=0.88, edgecolor="#cccccc", lw=0.6))
        ax.legend(loc="lower right", fontsize=6.9, frameon=True, framealpha=0.90)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_flagship_astrometry_four.pdf")
    fig.savefig(FIG_DIR / "fig3_flagship_astrometry_four.png", dpi=180)
    plt.close(fig)


def make_fig4_highsnr_and_impostors():
    J = _read_json(DATA_DIR, "referee_hardened_campbell_mcmc.json")
    fig = plt.figure(figsize=(11.4, 5.2))
    gs = gridspec.GridSpec(2, 3, width_ratios=[1.0, 1.0, 1.38], wspace=0.28, hspace=0.38)
    fgk_panels = [
        (0, 0, "3953192181044704896", "(a) 395319 (M2V, $b=+81^\\circ$)"),
        (0, 1, "3715719801411960320", "(b) 371571 (G5V, $28\\sigma$ $\\varpi$)"),
        (1, 0, "5382685703794320768", "(c) 538268 (G5V, $K_1\\approx 33$)"),
        (1, 1, "5400670862165771008", "(d) 540067 (K1V, $17\\sigma$ $\\varpi$)"),
    ]
    for ri, ci, sid_s, title in fgk_panels:
        ax = fig.add_subplot(gs[ri, ci])
        r = J[sid_s]
        al = eval_coupled_map_al(sid_s)
        ok = al["mask"]
        col = COL[r["group"]]
        ax.errorbar(al["t"][ok], al["w_obs_orb"][ok], yerr=al["sig"][ok], fmt="o", ms=2.6, color=col, alpha=0.85, lw=0.65)
        ax.scatter(al["t"][ok], al["w_mod_orb"][ok], s=13, marker="_", color="#111111", lw=1.35, zorder=5)
        ax.axhline(0.0, color="#888888", ls=":", lw=0.65)
        ax.set_title(title, fontsize=8.8)
        ax.set_ylabel(r"$w_{\rm orb}$ (mas)", fontsize=8.4)
        if ri == 1:
            ax.set_xlabel(r"$t - \mathrm{J2010.0}$ (d)", fontsize=8.4)
        ax.text(0.03, 0.94, f"$N={ok.sum()}$, $m_2={r['m2_q'][1]:.2f}\\,M_\\odot$, $\\chi^2_\\nu={r['rchi2_al_coupled_map']:.2f}$",
                transform=ax.transAxes, va="top", ha="left", fontsize=6.8,
                bbox=dict(boxstyle="round,pad=0.18", facecolor="white", alpha=0.86, edgecolor="#cccccc", lw=0.5))
        ax.grid(alpha=0.20)

    # R1 FIX: Companion-to-observed-total flux ratio f_tot = F_model / F_obs_tot (SAME denominator for 110657 line!)
    ax_i = fig.add_subplot(gs[:, 2])
    bar_sids = PRIMARY_SIDS + ["1635907555050148992"]
    y = np.arange(len(bar_sids))
    h = 0.25
    f_ms   = [max(1e-3, J[s]["impostor_f_comp_over_total_at_m2_16pct"]["MS"]) for s in bar_sids]
    f_msms = [max(1e-3, J[s]["impostor_f_comp_over_total_at_m2_16pct"]["MSMS"]) for s in bar_sids]
    f_wd09 = [max(1e-3, J[s]["impostor_f_comp_over_total_at_m2_16pct"]["WD09_MS"]) for s in bar_sids]
    f95_110657 = J["1106573382943852032"]["fluxratio_f_95upper_nonneg"]

    ax_i.barh(y - h, f_ms, height=h, color="#c0392b", alpha=0.88, label=r"Single MS ($m_{2,16\%}$, PM22)")
    ax_i.barh(y,     f_msms, height=h, color="#d35400", alpha=0.85, label=r"Equal MS+MS (PM22)")
    ax_i.barh(y + h, f_wd09, height=h, color="#204a87", alpha=0.85, label=r"$0.90\,M_\odot$ WD + MS (no WD flux)")
    ax_i.axvline(1.0, color="#111111", ls="--", lw=1.0, label=r"$f_{\rm tot} = 1$ (100% of obs. flux)")
    ax_i.axvline(f95_110657, color="#16807c", ls=":", lw=1.2, label=f"110657 $f_{{\\rm 95\\%,l\\geq 0}}={f95_110657:.4f}$")
    ax_i.set_xscale("log")
    ax_i.set_xlim(2e-3, 5e4)
    ax_i.set_yticks(y)
    ax_i.set_yticklabels([f"{s[:6]}*" if s == "1635907555050148992" else s[:6] for s in bar_sids], fontsize=7.8)
    ax_i.invert_yaxis()
    ax_i.set_xlabel(r"Companion-to-Observed-Total Flux Ratio $f_{\rm tot} = F_{\rm model}/F_{\rm obs,tot}$")
    ax_i.set_title(r"(e) Mamajek v2022.04.16 Impostor Audit (* = Borderline)")
    ax_i.grid(alpha=0.22, axis="x")
    ax_i.legend(loc="lower right", fontsize=6.5, frameon=True, framealpha=0.93)

    fig.subplots_adjust(left=0.065, right=0.985, top=0.92, bottom=0.11)
    fig.savefig(FIG_DIR / "fig4_highsnr_and_impostors.pdf")
    fig.savefig(FIG_DIR / "fig4_highsnr_and_impostors.png", dpi=180)
    plt.close(fig)


def write_figures_manifest():
    import hashlib
    manifest = {}
    for fn in [
        "fig0_page1_hero.pdf", "fig0_page1_hero.png",
        "fig1_cmd_and_orbits.pdf", "fig1_cmd_and_orbits.png",
        "fig2_flagship_joint_1106573382943852032.pdf", "fig2_flagship_joint_1106573382943852032.png",
        "fig3_flagship_astrometry_four.pdf", "fig3_flagship_astrometry_four.png",
        "fig4_highsnr_and_impostors.pdf", "fig4_highsnr_and_impostors.png",
    ]:
        fp = FIG_DIR / fn
        data = fp.read_bytes()
        manifest[fn] = {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
    (FIG_DIR / "figures_manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")


if __name__ == "__main__":
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    build_tables_tex()
    make_fig0_hero()
    make_fig1_cmd_and_orbits()
    make_fig2_flagship_joint()
    make_fig3_flagship_astrometry()
    make_fig4_highsnr_and_impostors()
    write_figures_manifest()
    print("ALL 5 TABLES, ALL 5 FIGURES, AND SHA-256 MANIFEST REGENERATED CLEANLY (V4)!")
