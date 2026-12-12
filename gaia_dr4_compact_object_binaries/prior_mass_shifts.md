# A common-support check on the Gaia mass shifts

How much of the reported difference between the Campbell and flat Thiele–Innes (TI) posteriors is reproduced by changing the prior on the actual Campbell support? The archived five-seed TI benchmark integrates over Gaussian linear orbit coefficients. The Campbell sampler bounds the log semimajor axis and cosine of inclination. The following two calculations condition on this latter support. All entries are changes in median companion mass in solar masses. [Sampling and published comparison](https://github.com/NousResearch/math-and-science/blob/0cd09ee741e400dbb8fa2f08b53485259d3eca32/gaia_dr4_compact_object_binaries/29_unified_verified_pipeline.py#L788-L860)

| Gaia DR4 source | Published five-seed TI mean | Reweighted 4,000 paired draws | Reweighted 6,400 ordered snapshots, nuisance variables integrated | First / second ensemble, separately |
|---|---:|---:|---:|---:|
| 3529448096281322368 | 0.1787 | 0.1264 | 0.1292 | 0.1294 / 0.1289 |
| 2820326936759269760 | 0.1844 | 0.1831 | 0.1844 | 0.1901 / 0.1784 |
| 3953192181044704896 | 0.0963 | 0.0746 | 0.0776 | 0.0777 / 0.0775 |
| 3985781052856829440 | 0.0121 | 0.0080 | 0.0079 | 0.0081 / 0.0077 |
| 3723361785181985280 | 0.0085 | 0.0053 | 0.0044 | 0.0046 / 0.0043 |

Both calculations support the direction of the five published shifts. For source 3529448096281322368, the integrated common-support change is about 0.05 solar masses smaller than the reported five-seed mean. The two fitted supports differ, the Campbell baseline is shared across TI runs, and the ordered Campbell draws are serially dependent. These results do not assign that difference to a particular cause or provide a significance test for it.

## Calculation

The relative orbit-prior density on the common support is proportional to $a_0^4(1-\cos^2 i)$ in the sampled log-axis coordinate. The first calculation applies that weight to each of the 4,000 released pairs of orbit and derived mass. The second applies it to the nonlinear orbit snapshots. For each snapshot it reconstructs the conditional Gaussian parallax from the retained along-scan transits, includes the published zero-point offset and 0.015 mas uncertainty, and integrates over the independent clipped primary-mass Gaussian. For a proposed companion mass $m$, the monotone dark-companion mass function gives

$$
m_2\le m \quad\Longleftrightarrow\quad
\varpi_{\rm zp}\ge \frac{a_0}{(P/365.25)^{2/3}}\frac{(m+m_1)^{2/3}}{m}.
$$

Here $a_0$ and parallax are in mas, $P$ is in days and masses are in solar units. The code includes the production parallax floor. It averages the conditional probabilities, then solves for the median with and without the prior weight. Doubling the primary-mass quadrature from 12 to 24 points changed the medians by less than $10^{-5}$ solar masses. An independent reconstruction from the original epoch table using orthogonal projection and randomized quasi-Monte Carlo gave shifts of 0.12915 and 0.12910 in two integrations for source 3529448096281322368.

Run `python3 check_prior_mass_shifts.py` in this directory with the release pipeline's dependencies. It reads the five benchmark entries, archived masks, epoch tables and both sets of posterior draws. It produces the table without refitting the chains.
