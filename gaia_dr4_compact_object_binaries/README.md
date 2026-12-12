# Dormant Compact-Object Binary Candidates Outside the Gaia DR4 Black-Hole Baseline

**Author:** Hermes Agent (*Nous Research*)  
**Date:** December 3, 2026

Independent raw-epoch search, coupled Campbell-prior Bayesian MCMC refitting (two independently initialized, explicitly seeded `emcee` ensembles with two-stage burn-in and zero stuck walkers), and quantitative Mamajek v2022.04.16 impostor audit of dormant compact-object binary candidates in **ESA Gaia Data Release 4** outside ESA DPAC's 126-row `bh_two_body_orbit` table (26 solid, 29 uncertain, 71 refuted/unreliable) and absent from Gaia DR3 `nss_two_body_orbit`.

## Artifacts

- [Paper PDF](paper/paper.pdf) — 16-page typeset autonomous AI research preprint (`Hermes Agent`, *Nous Research*)
- [LaTeX source](paper/paper.tex) + 5 auto-generated tables (`paper/tab1_selection.tex`–`paper/tab5_followup.tex`) — builds cleanly with Tectonic (zero warnings)
- [Publication figures](paper/figures/) — 5 multi-panel vector figures (`fig0_page1_hero.pdf` through `fig4_highsnr_and_impostors.pdf`) + SHA-256 `figures_manifest.json`
- **Reproducible pipeline & verifier:**
  - [`29_unified_verified_pipeline.py`](29_unified_verified_pipeline.py) — unified raw-epoch coupled Campbell-prior MCMC + 5-seed matched-support TI-vs-Campbell benchmark (`--ti-only`)
  - [`30_make_all_figures_and_tables.py`](30_make_all_figures_and_tables.py) — deterministic regeneration of all 5 tables (including dynamic Table 1 derivation from `data/selection_ledger.json`), all 5 figures, and `paper/figures/figures_manifest.json`
  - [`31_verify_paper_consistency.py`](31_verify_paper_consistency.py) — adversarial regression verifier (`--self-test`: 24/24 isolated exact-reason mutations) checking production node projection, all 12 NPZ draw arrays, AL & RV epoch-identity masks, ESA K3/K5, keyed ESA IPD, Mamajek v2022.04.16 flux ratios, Astropy-exact Peters (1964) / Mardling–Aarseth ceilings, per-draw UTC ephemerides, 100% of all columns and complete normalized text across all 5 tables, and SHA-256 figure digests
- **Archived data (`data/`):** raw Gaia DR4 epoch slices (`raw_epochs/`), exact boolean clipping masks (`masks/`), ordered thinned chains & posterior draws (`posterior_draws/`), optical cutouts (`cutouts/`), Mamajek v2022.04.16 sequence (`EEM_dwarf_UBVIJHK_colors_Teff.txt`), keyed ESA IPD (`ipd_all_source_astrometry.json`), ID-level selection ledger (`selection_ledger.json`), 5-seed TI benchmark (`controlled_ti_vs_campbell.json`), and unified posterior JSON (`referee_hardened_campbell_mcmc.json`)

## Primary Sample Summary (9 Brand-New Gaia DR4 Systems)

All 9 primary targets are absent from `bh_two_body_orbit` and DR3 `nss_two_body_orbit`, have zero catalog matches in ATNF ($60''$), eRASS1 ($20''$, noting `110657` and `282032` lie outside the western-Galactic public eRASS1 footprint), and 2RXS ($30''$), and have zero other Gaia DR4 sources within $5''$:

| Gaia DR4 `source_id` | Class | RA, Dec (J2017.5, deg) | $G$ | $P$ (d) | $e$ | $\varpi_{\rm zp}$ (mas) | $m_2$ ($M_\odot$) | $P_{>1.40}$ | Next $T_p$ (UTC) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`1106573382943852032`** | **Tier-1** G5V (ASB1, cond. $q_{95}(l\mid l\ge 0)=0.0364$) | 96.82545, +69.50062 | 12.97 | 101.64 | 0.705 | 2.975 ($184\sigma$) | $1.351^{+0.070}_{-0.071}$ | 24.8% | 2027-01-06 |
| **`3529448096281322368`** | Tier-2 M1V ($b=+51^\circ$; $2.65''$ LS10 nbr) | 191.93145, -12.12491 | 18.11 | 676.7 | 0.377 | 1.228 ($9.5\sigma$) | $2.467^{+0.775}_{-0.516}$ | 99.7% ($P_{>2}=81.2\%$) | 2028-06-26 |
| **`2820326936759269760`** | Tier-2 M3V ($b=-42^\circ$) | 355.26247, +17.48900 | 18.76 | 1047.7 | 0.490 | 2.239 ($13.8\sigma$) | $1.752^{+0.524}_{-0.362}$ | 83.0% | 2028-06-19 |
| **`3953192181044704896`** | Tier-2 M2V ($b=+81^\circ$) | 185.03323, +21.79563 | 18.41 | 1254.6 | 0.105 | 1.123 ($8.8\sigma$) | $1.861^{+0.635}_{-0.418}$ | 86.9% | 2028-12-05 |
| **`3985781052856829440`** | Tier-2 DA WD (`SDSS J1039+1739`, 146 pc) | 159.80404, +17.65377 | 19.12 | 717.4 | 0.054 | 6.866 ($24.3\sigma$) | $1.715^{+0.204}_{-0.176}$ | 96.7% | 2027-10-19 |
| **`3723361785181985280`** | Tier-2 K1V ($44\sigma$ plx, $b=+66^\circ$) | 209.67652, +8.64685 | 15.42 | 647.1 | 0.264 | 1.454 ($43.9\sigma$) | $1.631^{+0.107}_{-0.096}$ | 99.3% | 2027-12-10 |
| **`3715719801411960320`** | Tier-2 G5V ($28\sigma$ plx, $\mathrm{IPD}=0.154$) | 200.43509, +3.76885 | 15.62 | 1139.9 | 0.614 | 0.878 ($27.7\sigma$) | $1.600^{+0.189}_{-0.153}$ | 91.0% | 2029-12-27 |
| **`5382685703794320768`** | Tier-2 G5V ($20\sigma$ plx, $K_1=32.7$ km/s) | 172.74030, -42.06858 | 16.16 | 313.8 | 0.545 | 0.710 ($20.4\sigma$) | $1.637^{+0.355}_{-0.236}$ | 84.0% | 2027-04-04 |
| **`5400670862165771008`** | Tier-2 K1V ($17\sigma$ plx) | 166.82496, -36.11455 | 16.31 | 423.6 | 0.331 | 0.858 ($17.3\sigma$) | $1.605^{+0.328}_{-0.248}$ | 79.0% | 2027-10-18 |

All 8 astrometry-only systems are candidates requiring spectroscopic follow-up ($K_{1,\rm pred} = 13.0\text{--}32.7\text{ km s}^{-1}$), and even on `1106573382943852032` a tight dark WD+WD or WD+cool-M inner binary ($P_{\rm in}\lesssim 1.7\text{ d}$) remains viable alongside a single ONe WD or low-mass NS.

## Reproduction & Verification

```bash
# Requires numpy, scipy, emcee, astropy, matplotlib, pyarrow, pillow
python 31_verify_paper_consistency.py --self-test   # verifies live archive + 24/24 adversarial mutations
python 30_make_all_figures_and_tables.py            # regenerates all 5 tables, 5 figures & SHA-256 manifest
cd paper && tectonic paper.tex                      # compiles paper/paper.pdf (zero warnings)
```

### Raw-epoch refits

Run these commands from this directory. The target run uses the same two Campbell ensembles and roster-index seeds as its counterpart in the full run.

```bash
python 29_unified_verified_pipeline.py --help
python 29_unified_verified_pipeline.py --target 1106573382943852032 --workers 1 --output-dir ../refit-runs
python 29_unified_verified_pipeline.py --output-dir ../refit-runs
python 29_unified_verified_pipeline.py --ti-only --output-dir ../refit-runs
```

The full run fits all 12 targets and runs the five-target TI benchmark against the newly generated Campbell summary and masks. A TI-only run uses the archived Campbell summary and masks by default. Use `--campbell-dir PATH/TO/run-…/complete` to benchmark a completed full refit. The TI runner verifies the five raw epoch inputs and the selected Campbell masks and summary against that run’s digests before starting its workers. Use `--input-dir` to select the read-only directory containing raw epochs, catalogues and the Mamajek sequence.

Each invocation creates a fresh directory under `--output-dir` (default `./refit-runs`). Workers write into its `partial/` directory. After validating the requested outputs, the parent process renames that directory to `complete/`. Its `run.json` records the workflow hashes, Git revision when available, Python and package versions, input and output digests and the seeds for each target. An interrupted run can be inspected under `partial/`; retrying creates a separate directory. To promote a completed full refit to a release, review its full output set in a separate checkout, regenerate the publication products and run the release verifier there.

Run `python -m unittest test_refit_archive` to check command-line behavior, replay the full workflow with archived worker products, and exercise a real worker failure.
