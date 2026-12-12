"""Reweight the archived Campbell posterior on its support and compare mass shifts."""

import importlib.util
import json
from pathlib import Path

import numpy as np
from numpy.polynomial.hermite import hermgauss
from scipy.optimize import brentq
from scipy.special import ndtr


ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"


def load_pipeline():
    spec = importlib.util.spec_from_file_location("gaia_pipeline", ROOT / "29_unified_verified_pipeline.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def weighted_median(values, weights):
    order = np.argsort(values)
    weights = weights[order]
    positions = (np.cumsum(weights) - 0.5*weights) / np.sum(weights)
    return np.interp(0.5, positions, values[order])


def parallax_parameters(pipeline, source, record, rows):
    """Conditional Gaussian mean and SD after the published zero-point adjustment."""
    t, observed, error, psi, pf, *_ = pipeline.load_raw_astro_weighted(int(source))
    mask = np.array(json.loads((DATA / "masks" / f"{source}.json").read_text())["al_mask"])
    t, observed, error, psi, pf = (v[mask] for v in (t, observed, error, psi, pf))
    sin_psi, cos_psi = np.sin(psi), np.cos(psi)
    years = (t-pipeline.T_REF)/365.25
    design = np.column_stack((sin_psi, cos_psi, years*sin_psi, years*cos_psi, pf))
    means, deviations = [], []
    for batch in np.array_split(rows, 32):
        period, sec, ses, longitude, log_axis, cos_i, node, log_jitter = batch.T[:, :, None]
        ecc = sec**2 + ses**2
        omega = np.arctan2(ses, sec)
        mean_anomaly = longitude-omega + 2*np.pi*(t-pipeline.T_REF)/period
        E = pipeline.solve_kepler(mean_anomaly, ecc)
        x, y = np.cos(E)-ecc, np.sqrt(1-ecc**2)*np.sin(E)
        along = np.exp(log_axis)*(
            (np.cos(omega)*x-np.sin(omega)*y)*np.cos(psi-node)
            + cos_i*(np.sin(omega)*x+np.cos(omega)*y)*np.sin(psi-node)
        )
        precision = 1/(error**2+np.exp(2*log_jitter))
        covariance = np.linalg.inv(np.einsum("ti,bt,tj->bij", design, precision, design))
        conditional = np.einsum("bi,bt,ti->b", covariance[:, 4, :],
                                 (observed-along)*precision, design)
        means.append(conditional-record["zp_bias_mas"])
        deviations.append(np.sqrt(covariance[:, 4, 4]+0.015**2))
    return np.concatenate(means), np.concatenate(deviations)


def mass_medians(rows, record, parallax, parallax_sd, order):
    nodes, quadrature_weights = hermgauss(order)
    primary_mean, primary_sd = record["m1_prior"][:2]
    primary = np.clip(primary_mean + np.sqrt(2)*primary_sd*nodes, 0.15, 2.5)
    period, axis, cos_i = rows[:, 0], np.exp(rows[:, 4]), rows[:, 5]
    relative = axis**4*(1-cos_i**2)
    scale = axis/(period/365.25)**(2/3)

    def probability(mass):
        # Dark-companion mass <= mass iff corrected parallax >= this threshold.
        threshold = scale[:, None]*(primary+mass)**(2/3)/mass
        cdf = ndtr((parallax[:, None]-threshold)/parallax_sd[:, None])
        cdf = np.where(threshold <= 0.05, 1, cdf)
        return cdf @ (quadrature_weights/np.sqrt(np.pi))

    def median(weight):
        return brentq(lambda m: np.average(probability(m), weights=weight)-0.5, 0.1, 25)

    return median(np.ones_like(relative)), median(relative)


def main():
    pipeline = load_pipeline()
    comparison = json.loads((DATA / "controlled_ti_vs_campbell.json").read_text())
    records = json.loads((DATA / "referee_hardened_campbell_mcmc.json").read_text())
    print("source, original TI shift, paired-draw shift, integrated shift, ensemble 1, ensemble 2")
    for source, benchmark in comparison.items():
        record = records[source]
        with np.load(DATA / "posterior_draws" / f"{source}.npz") as draws:
            axis, cos_i = draws["a0"], np.cos(np.deg2rad(draws["inc_deg"]))
            paired = weighted_median(draws["m2"], axis**4*(1-cos_i**2)) - np.median(draws["m2"])
            ensembles = draws["ordered_chains"]
        rows = ensembles.reshape(-1, ensembles.shape[-1])
        means, deviations = parallax_parameters(pipeline, source, record, rows)
        sizes = [len(e.reshape(-1, rows.shape[1])) for e in ensembles]
        boundaries = np.cumsum([0] + sizes)
        slices = [slice(None)] + [slice(a, b) for a, b in zip(boundaries[:-1], boundaries[1:])]
        shifts = []
        for subset in slices:
            args = rows[subset], record, means[subset], deviations[subset]
            low = np.array(mass_medians(*args, order=12))
            high = np.array(mass_medians(*args, order=24))
            if np.max(np.abs(high-low)) > 1e-5:
                raise ValueError(f"Primary-mass quadrature needs refinement on {source}")
            shifts.append(high[1]-high[0])
        print(source, *(f"{x:.4f}" for x in [benchmark["delta_mean"], paired, *shifts]), sep=", ")


if __name__ == "__main__":
    main()
