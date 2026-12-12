"""Certify uniqueness and transversality of the q=1 anti-periodic neutral points."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from certify_pd_exclusion import (
    LOW_END,
    LOW_INNER,
    HIGH_INNER,
    HIGH_START,
    NU,
    Roll,
    folded,
    inverse,
    low_roll,
    norm1,
    odd,
    read_rolls,
    require,
    roll_from_archive,
    verify,
)
from part2_affine_verifier import verify_roll_box_affine_q

ROOT = Path(__file__).resolve().parents[1]


def weighted_norm(a):
    return sum(abs(z) * NU**k for k, z in enumerate(a, 1))


def matvec(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def round_dyadic(x):
    return Q(round(x * (1 << 75)), 1 << 75)


def roll_diagonal(r, k):
    return k * k * ((k * k - 1) ** 2 - r)


def local_roll(lo, hi, archive):
    """Bound the continued steady roll and its derivative in weighted l1."""
    mid = (lo + hi) / 2
    n = 8
    ks = range(1, n + 1)
    if hi < Q(".01"):
        a = low_roll(mid, mid).center + [Q(0)] * (n - 3)
    else:
        row = next(b for b in archive if Q(b["q"][1]) == 1 and Q(b["r"][0]) <= mid <= Q(b["r"][1]))
        a = roll_from_archive(row, lo, hi).at(mid)[:n]

    def jac(a):
        return [
            [(roll_diagonal(mid, k) if k == j else 0) + k * (odd(a, k - j) - odd(a, k + j)) for j in ks]
            for k in ks
        ]

    def residual(a):
        return [
            roll_diagonal(mid, k) * a[k - 1]
            + Q(k, 2) * sum(odd(a, j) * odd(a, k - j) for j in range(-n, n + 1))
            for k in ks
        ]

    for _ in range(2):
        step = matvec(inverse(jac(a)), residual(a))
        a = [round_dyadic(x - y) for x, y in zip(a, step)]
    A = [[round_dyadic(z) for z in row] for row in inverse(jac(a))]
    b = list(map(round_dyadic, matvec(A, [k * k * a[k - 1] for k in ks])))
    zero = [Q(0)] * n
    roll = verify_roll_box_affine_q(Q(1), Q(1), lo, hi, NU, a, zero, b, A)
    require(roll["verified"], f"local roll failed: {roll.get('reason')}")
    roll_error = roll["r0"]
    z = roll["Z_tot"] + roll["Z2"] * roll_error
    require(z < 1, "roll derivative lacks an inverse bound")
    roll_box = Roll(lo, hi, a, b, roll_error, roll["r1"])

    # Weighted operator norm of the roll preconditioner times diag(k**p).
    # The diagonal tail k**p/lambda_k(r) decreases for k > n, p in {1,2}.
    def multiplier_norm(p):
        return max(
            (n + 1) ** p / roll_diagonal(hi, n + 1),
            *(j**p * weighted_norm([A[k - 1][j - 1] for k in ks]) / NU**j for j in ks),
        )

    y = Q(0)
    for r in (lo, hi):
        ac = roll_box.at(r)
        dr = [
            roll_diagonal(r, k) * odd(b, k)
            + k * sum(odd(ac, j) * odd(b, k - j) for j in range(-n, n + 1))
            - k * k * odd(ac, k)
            for k in range(1, 2 * n + 1)
        ]
        full = matvec(A, dr[:n]) + [dr[k - 1] / roll_diagonal(hi, k) for k in range(n + 1, 2 * n + 1)]
        y = max(y, weighted_norm(full))
    # ||a_prime-b|| <= ||A (DF(a)b - k^2 a)|| / (1 - ||I-A DF(a)||).
    # The odd convolution contributes a factor of two in the weighted norm.
    roll_tangent_error = (
        y + roll_error * (2 * multiplier_norm(1) * weighted_norm(b) + multiplier_norm(2))
    ) / (1 - z)
    return roll_box, b, roll_tangent_error


def folded_coefficient(a, n, j):
    return odd(a, n - j) - odd(a, n + j + 1)


def g(r, k):
    return -roll_diagonal(r, k)


def kappa(n):
    return Q(2 * n + 1, 2)


def weight(n):
    return Q(1) if n <= 1 else Q(1, 10)


def check_crossing(lo, hi, archive, continued_rolls):
    """Enclose S_r, |1+S_lambda| and the eigenvalue slope at any neutral point."""
    roll_box, b, roll_tangent_error = local_roll(lo, hi, archive)
    mid = (lo + hi) / 2
    a = roll_box.at(mid)
    roll_error = roll_box.err
    # A shared interior root identifies the continuous, locally unique rolls
    # throughout this connected bracket.
    if hi <= LOW_INNER:
        u = low_roll(mid, mid)
        # The explicit desingularized error is weighted. Bound inaccuracies
        # of the three stored center coordinates separately, conservatively.
        gap = weighted_norm([x - y for x, y in zip(a, u.center + [Q(0)] * (len(a) - 3))])
        require(gap + NU**3 * u.err < roll_box.unique, "lower roll misses the onset branch")
    else:
        reference = next(t for t in continued_rolls if t.lo <= mid <= t.hi)
        diff = weighted_norm(
            [x - y for x, y in zip(a + [Q(0)] * (len(reference.center) - len(a)), reference.at(mid))]
        )
        require(
            diff + roll_box.err < reference.unique or diff + reference.err < roll_box.unique,
            "upper roll misses the continued branch",
        )
    # Normalize u[0]=1 in the odd reflection sector and solve the remaining
    # rows of L u=0. The six-mode solves seed a uniform infinite-tail estimate.
    m = 6
    modes = len(a)
    ids = range(1, m + 1)
    ns = range(1, m + modes + 2)
    tail_matrix = [[folded(mid, a, -1, i, j) for j in ids] for i in ids]
    tail_inverse = inverse(tail_matrix)
    u = [Q(1)] + list(map(round_dyadic, matvec(tail_inverse, [-folded(mid, a, -1, i, 0) for i in ids])))

    def convu(a, u, n):
        return sum(folded_coefficient(a, n, j) * z for j, z in enumerate(u))

    def tangent(b, u, n):
        return kappa(n) ** 2 * (u[n] if n < len(u) else 0) - kappa(n) * convu(b, u, n)

    du = [Q(0)] + list(map(round_dyadic, matvec(tail_inverse, [-tangent(b, u, n) for n in ids])))
    maxu = max(map(abs, u))
    maxup = max(map(abs, du))
    # The norm is max |u[n]|/weight(n) over n>=1. The contraction splits off
    # g(k,r) on the diagonal. Errors in u[0] and u_prime[0] are zero.
    gamma = u_residual = Q(0)
    endpoints = [roll_box.at(r) for r in (lo, hi)]
    amax = max(map(norm1, endpoints))
    for r, ac in zip((lo, hi), endpoints):
        for n in ns:
            d = weight(n) * abs(g(hi, kappa(n)))
            norm = sum(abs(folded_coefficient(ac, n, j)) * weight(j) for j in range(1, n + modes + 1))
            gamma = max(gamma, kappa(n) * (norm + 2 * roll_error) / d)
            defect = g(r, kappa(n)) * (u[n] if n < len(u) else 0) - kappa(n) * convu(ac, u, n)
            u_residual = max(u_residual, (abs(defect) + 2 * kappa(n) * roll_error * maxu) / d)
    # Outside the finite convolution support use the first omitted k, since
    # k/|g| and k^2/|g| decrease and all these coordinates have weight 1/10.
    n = ns[-1] + 1
    d = weight(n) * abs(g(hi, kappa(n)))
    gamma = max(gamma, 2 * kappa(n) * (amax + roll_error) / d)
    u_residual = max(u_residual, 2 * kappa(n) * roll_error * maxu / d)
    contraction_limit = Q("0.053") if hi <= LOW_INNER else Q("0.321")
    require(gamma < contraction_limit, "anti-periodic tail exceeds the stated contraction bound")
    u_error = u_residual / (1 - gamma)
    # Differentiate the tail rows: L u_prime = -L_prime u there.
    # Include uncertainties in the roll, its derivative, and u itself.
    du_residual = Q(0)
    for r, ac in zip((lo, hi), endpoints):
        for n in ns:
            d = weight(n) * abs(g(hi, kappa(n)))
            residual = (
                g(r, kappa(n)) * (du[n] if n < len(du) else 0)
                - kappa(n) * convu(ac, du, n)
                + tangent(b, u, n)
            )
            rem = (
                2
                * kappa(n)
                * (roll_error * maxup + norm1(b) * u_error + roll_tangent_error * (maxu + u_error))
                + kappa(n) ** 2 * weight(n) * u_error
            )
            du_residual = max(du_residual, (abs(residual) + rem) / d)
    n = ns[-1] + 1
    d = weight(n) * abs(g(hi, kappa(n)))
    du_residual = max(
        du_residual,
        (
            2
            * kappa(n)
            * (roll_error * maxup + norm1(b) * u_error + roll_tangent_error * (maxu + u_error))
            + kappa(n) ** 2 * weight(n) * u_error
        )
        / d,
    )
    du_error = du_residual / (1 - gamma)
    central = [tangent(b, u, 0) - kappa(0) * convu(ac, du, 0) for ac in endpoints]
    err = (
        2
        * kappa(0)
        * (
            roll_tangent_error * (maxu + u_error)
            + norm1(b) * u_error
            + roll_error * (maxup + du_error)
            + amax * du_error
        )
    )
    fr = (min(central) - err, max(central) + err)
    # At lambda=0 the tail derivative solves L_CC u_lambda = u_C. The
    # normalized outer component is constant. For n>m, the approximate u
    # vanishes and the diagonal denominator increases with n.
    e_lambda = max(
        ((abs(u[n]) / weight(n) if n < len(u) else 0) + u_error) / abs(g(hi, kappa(n)))
        for n in range(1, m + 2)
    ) / (1 - gamma)
    disk = 2 * kappa(0) * (amax + roll_error) * e_lambda
    require(disk < 1, "lambda derivative of the scalar equation is not separated from zero")
    slopes = [v / d for v in fr for d in (1 - disk, 1 + disk)]
    return fr, disk, (min(slopes), max(slopes))


def replay_crossings(data, positive=None):
    require(__debug__, "use Python with assertions enabled")
    path = data / "part2_certificate.json"
    if positive is None:
        positive = data / "pd_q1_interval.json"
    verify(path, data / "pd_exclusion_bases.json", positive)
    archive = json.loads(path.read_text())["boxes"]
    continued = read_rolls(path)
    bounds = (
        (LOW_END, LOW_INNER, Q("19.34"), Q("21.22"), Q("0.014"), Q("19.08"), Q("21.52")),
        (HIGH_INNER, HIGH_START, Q("-3.62"), Q("-3.46"), Q("0.888"), Q("-32.05"), Q("-1.83")),
    )
    for lo, hi, a, b, max_disk, slope_lo, slope_hi in bounds:
        (lower, upper), disk, (left, right) = check_crossing(lo, hi, archive, continued)
        require(
            a < lower <= upper < b and disk < max_disk, f"Schur derivative bound failed on [{lo},{hi}]"
        )
        require(slope_lo < left <= right < slope_hi, f"eigenvalue slope bound failed on [{lo},{hi}]")
        print(
            f"Verified {float(slope_lo):.2f} < lambda'(r*) < {float(slope_hi):.2f} at the zero in [{lo}, {hi}]."
        )
    print("Verified one transverse neutral point in each bracket.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "data")
    args = parser.parse_args()
    replay_crossings(args.data)


if __name__ == "__main__":
    main()
