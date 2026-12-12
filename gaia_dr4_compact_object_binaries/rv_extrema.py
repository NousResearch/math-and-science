"""Derive two-epoch RV contrasts from the released dark-companion posterior draws."""

import json
from pathlib import Path

import numpy as np
from astropy.time import Time

DATA = Path(__file__).resolve().parent / "data"
EPOCH = 2455197.5  # Same barycentric coordinate-time origin as the archived fits.
CUTOFF = "2027-01-01T00:00:00"
GROUPS = {"MDWARF", "WD", "HISNR_FGK"}


def day_label(epoch):
    return Time(EPOCH + epoch, format="jd", scale="tcb").utc.isot[:10]


def noon_epoch(day):
    return Time(day + "T12:00:00", scale="utc").tcb.jd - EPOCH


def extrema_after(period, eccentricity, omega, periastron, after):
    times = []
    for anomaly in (-omega, np.pi - omega):
        E = np.arctan2(np.sqrt(1-eccentricity**2) * np.sin(anomaly),
                       eccentricity + np.cos(anomaly))
        reference = periastron + period * (E - eccentricity*np.sin(E)) / (2*np.pi)
        cycles = np.floor((after - reference) / period) + 1
        times.append(reference + cycles*period)
    return np.sort(times, axis=0)


def velocity_factor(epoch, period, e, omega, periastron):
    mean = np.remainder((epoch-periastron) * (2*np.pi/period), 2*np.pi)
    # Kepler's equation is strictly increasing for these elliptic draws.
    lo, hi = mean-e, mean+e
    for _ in range(48):
        E = (lo+hi)/2
        below = E - e*np.sin(E) < mean
        lo, hi = np.where(below, E, lo), np.where(below, hi, E)
    E = (lo+hi)/2
    cos_nu = (np.cos(E)-e)/(1-e*np.cos(E))
    sin_nu = np.sqrt(1-e**2)*np.sin(E)/(1-e*np.cos(E))
    return (cos_nu+e)*np.cos(omega) - sin_nu*np.sin(omega)


def summarize(draws):
    period, e, omega, periastron, amp = (
        draws[k] for k in ("P", "e", "om", "T0", "K1_pred")
    )
    if (not all(np.isfinite(a).all() for a in (period, e, omega, periastron, amp))
            or not ((period > 0) & (e >= 0) & (e < 1) & (amp > 0)).all()):
        raise ValueError("Expected finite, positive periods and amplitudes and elliptic orbits")
    after = Time(CUTOFF, scale="utc").tcb.jd-EPOCH
    times = extrema_after(period, e, omega, periastron, after)
    quantiles = [16, 50, 84]
    windows = [[day_label(t) for t in np.percentile(row, quantiles)] for row in times]
    first, second = [noon_epoch(window[1]) for window in windows]
    contrast = np.abs(velocity_factor(first, period, e, omega, periastron)
                      - velocity_factor(second, period, e, omega, periastron))
    return windows, np.percentile(amp*contrast, quantiles), np.percentile(contrast/2, quantiles)


def main():
    records = json.loads((DATA / "referee_hardened_campbell_mcmc.json").read_text())
    for source, rec in records.items():
        if rec["group"] in GROUPS and rec["mode"] == "ASTRO_ONLY":
            with np.load(DATA / "posterior_draws" / f"{source}.npz") as draws:
                windows, speeds, fractions = summarize(draws)
            print(source, *[" / ".join(w) for w in windows],
                  " / ".join(f"{v:.1f}" for v in speeds),
                  " / ".join(f"{v:.3f}" for v in fractions), sep=" | ")


if __name__ == "__main__":
    main()
