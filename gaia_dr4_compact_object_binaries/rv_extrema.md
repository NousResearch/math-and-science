# Two-epoch radial-velocity contrasts for the eight astrometry-only candidates

Table 5 gives the radial-velocity semi-amplitude and the first periastron after 2027-01-01. The predicted velocity difference at two *fixed* dates is a different observable. For a nearly circular orbit the periastron direction can be poorly determined even when the velocity phase is informative. This supplement uses the same 4,000 paired posterior draws per source and the same dark-companion assumption as Table 5. [Paper's velocity law](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/gaia_dr4_compact_object_binaries/paper/paper.tex#L116-L121) · [Published ephemerides and node ambiguity](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/gaia_dr4_compact_object_binaries/paper/tab5_followup.tex#L3-L26)

For every draw, chronological order identifies the next two extrema of either sign after the cutoff. The two date columns give marginal 16th / 50th / 84th percentiles. For each source, fix both epochs at **12:00 UTC on the two median dates**. The speed column is the 16th / 50th / 84th percentile of the predicted magnitude of the change at those fixed epochs. The last column gives the same percentiles for the fraction of the full peak-to-peak velocity swing, calculated within each draw.

| Gaia DR4 source | First extremum (UTC dates) | Second extremum (UTC dates) | Velocity change (km/s) | Fraction of $2K_1$ |
|---|---|---|---|---|
| 3529448096281322368 | 2027-05-17 / 2027-07-10 / 2027-09-07 | 2028-05-12 / 2028-06-22 / 2028-07-31 | 26.3 / 37.4 / 46.5 | 0.655 / 0.904 / 0.983 |
| 2820326936759269760 | 2028-01-18 / 2028-02-26 / 2028-04-02 | 2028-08-16 / 2028-09-28 / 2028-11-13 | 16.5 / 25.2 / 33.0 | 0.860 / 0.958 / 0.991 |
| 3953192181044704896 | 2028-03-17 / 2028-06-10 / 2028-08-29 | 2029-10-11 / 2030-01-09 / 2030-04-08 | 25.3 / 31.2 / 37.1 | 0.833 / 0.948 / 0.988 |
| 3985781052856829440 | 2027-09-23 / 2027-10-19 / 2027-11-15 | 2028-09-15 / 2028-10-14 / 2028-11-12 | 42.7 / 45.4 / 47.8 | 0.944 / 0.983 / 0.997 |
| 3723361785181985280 | 2027-02-20 / 2027-03-13 / 2027-04-04 | 2027-12-16 / 2027-12-28 / 2028-01-09 | 44.1 / 45.7 / 47.3 | 0.974 / 0.991 / 0.998 |
| 3715719801411960320 | 2027-02-09 / 2027-03-18 / 2027-05-04 | 2029-10-09 / 2029-11-16 / 2029-12-25 | 17.6 / 23.3 / 28.0 | 0.747 / 0.942 / 0.988 |
| 5382685703794320768 | 2027-03-12 / 2027-04-03 / 2027-04-23 | 2027-08-12 / 2027-09-13 / 2027-10-10 | 29.2 / 48.9 / 62.5 | 0.383 / 0.774 / 0.969 |
| 5400670862165771008 | 2027-06-02 / 2027-06-21 / 2027-07-11 | 2027-10-26 / 2027-11-16 / 2027-12-07 | 36.5 / 43.6 / 49.7 | 0.857 / 0.958 / 0.991 |

For source 3985781052856829440 the central 68% periastron window in Table 5 runs from May 2027 to March 2028. Its first velocity extremum has a 53-day central interval. The two fixed dates yield a median change of 45.4 km/s. For 5382685703794320768 the predicted fraction of the full swing has a wider 0.383–0.969 interval. The posterior dates describe orbital phase. A site's visibility, weather, signal-to-noise ratio, instrumental precision, alternative orbital aliases and companion light would enter an actual observing plan. Dark inner binaries of the same total mass can share the outer velocity curve.

## Calculation

Write $v(t)=\gamma+K_1[\cos(\nu+\omega)+e\cos\omega]$. For elliptic motion true anomaly $\nu$ increases monotonically, so the extrema occur at $\nu=-\omega$ and $\nu=\pi-\omega$ modulo $2\pi$. For each of these true anomalies compute

$$
E=\operatorname{atan2}(\sqrt{1-e^2}\sin\nu,e+\cos\nu),\qquad M=E-e\sin E .
$$

Advance $T_0+PM/(2\pi)$ by whole periods to its first occurrence strictly after the cutoff and sort the two events. Swapping the unresolved ascending node sends $\omega\mapsto\omega+\pi$ and exchanges which extremum is a maximum. The sorted dates and $|v(t_2)-v(t_1)|$ are invariant. The same node choice applies at both dates for each orbit.

Run `python3 rv_extrema.py` in this directory with NumPy and Astropy installed. The script solves Kepler's equation at the two fixed times for every original draw, preserves pairing of amplitude, eccentricity, orientation and phase, and computes percentiles of the resulting contrasts. Dates follow the release's barycentric coordinate-time to UTC calendar convention. Propagated statistical intervals are conditional on the archived fit; future leap seconds and observatory-specific light travel times are outside this day-level convention.
