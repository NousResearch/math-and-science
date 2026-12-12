"""Exclude q=1, sigma=1/2 eigenvalues with nonnegative real part."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path

from part2_affine_verifier import q_sqrt_lb, q_sqrt_ub, verify_roll_box_affine_q

NU = Q(21, 20)
HALF = Q(1, 2)
LOW_END = Q("0.0029")
HIGH_START = Q("0.111")
LOW_INNER = Q("0.00295")
HIGH_INNER = Q("0.1107")
ROOT = Path(__file__).resolve().parents[1]
M = 5


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inverse(matrix):
    n = len(matrix)
    aug = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        require(pivot is not None, "singular basis")
        aug[j], aug[pivot] = aug[pivot], aug[j]
        scale = aug[j][j]
        aug[j] = [a / scale for a in aug[j]]
        for i in range(n):
            if i != j:
                scale = aug[i][j]
                aug[i] = [a - scale * b for a, b in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def odd(a, j):
    if 0 < abs(j) <= len(a):
        return a[abs(j) - 1] if j > 0 else -a[-j - 1]
    return Q(0)


def folded(r, a, sign, n, j):
    k = n + HALF
    g = k * k * (r - (1 - k * k) ** 2) if j == n else 0
    return g - k * (odd(a, n - j) + sign * odd(a, n + j + 1))


def mm(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def norm1(row):
    return sum(map(abs, row))


@dataclass
class Roll:
    lo: Q
    hi: Q
    center: list
    slope: list
    err: Q
    unique: Q

    def at(self, r):
        return [x + (r - (self.lo + self.hi) / 2) * d for x, d in zip(self.center, self.slope)]


def roll_from_archive(row, lo, hi):
    # Restrict a published affine center to q=1. The finite preconditioner is
    # reconstructed, so the archived verdict and radii need never be trusted.
    qa, qb = map(Q, row["q"])
    old_lo, old_hi = map(Q, row["r"])
    require(qb == 1 and qa < 1 and lo < hi, "incorrect q=1 box")
    shift = 1 - (qa + qb) / 2
    a = [Q(x) + shift * Q(y) for x, y in zip(row["a0"], row["aq"])]
    ar = list(map(Q, row["ar"]))
    a = [x + (lo + hi - old_lo - old_hi) * y / 2 for x, y in zip(a, ar)]
    n = len(a)
    require(n == len(ar) == 10, "roll center length")
    rc = (lo + hi) / 2

    def jacobian(a):
        return [
            [
                (k * k * ((k * k - 1) ** 2 - rc) if k == j else 0) + k * (odd(a, k - j) - odd(a, k + j))
                for j in range(1, n + 1)
            ]
            for k in range(1, n + 1)
        ]

    jac = jacobian(a)
    # Refine the slice center once; all norm and invertibility checks are exact.
    raw = inverse(jac)
    residual = [
        k * k * ((k * k - 1) ** 2 - rc) * a[k - 1]
        + Q(k, 2) * sum(odd(a, j) * odd(a, k - j) for j in range(-n, n + 1))
        for k in range(1, n + 1)
    ]
    scale = 1 << 80
    a = [
        Q(round((z - sum(t * y for t, y in zip(line, residual))) * scale), scale)
        for z, line in zip(a, raw)
    ]
    jac = jacobian(a)
    # Dyadic rounding controls denominator size; the verifier checks the defect.
    den = 1 << 48
    A = [[Q(round(x * den), den) for x in line] for line in inverse(jac)]
    ar = [
        Q(round(scale * sum(x * k * k * a[k - 1] for k, x in enumerate(line, 1))), scale) for line in A
    ]
    jr = [
        [(-k * k if k == j else 0) + k * (odd(ar, k - j) - odd(ar, k + j)) for j in range(1, n + 1)]
        for k in range(1, n + 1)
    ]
    Ar = [[Q(-round(x * den), den) for x in line] for line in mm(mm(A, jr), A)]
    zero = [Q(0)] * n
    Z = [zero] * n
    ans = verify_roll_box_affine_q(Q(1), Q(1), lo, hi, NU, a, zero, ar, A, Z, Ar)
    require(ans["verified"], f"reconstructed roll failed at {lo}: {ans.get('reason')}")
    return Roll(lo, hi, a, ar, ans["r0"], ans["r1"])


def join(left, right):
    r = left.hi
    require(r == right.lo, "roll boxes must touch")
    gap = sum(NU**k * abs(x - y) for k, (x, y) in enumerate(zip(left.at(r), right.at(r)), 1))
    require(gap + left.err < right.unique or gap + right.err < left.unique, "disjoint roll branches")


def anchor(first):
    # Compare with the explicit Part 1 center in the desingularized x norm.
    d = Q(1, 10)
    require(first.lo == d * d, "missing Part 1 anchor")
    x = [a / (d if k == 1 else d * d) for k, a in enumerate(first.at(d * d), 1)]
    a1 = 4 * (9 - d * d)
    a1lo, a1hi = q_sqrt_lb(a1), q_sqrt_ub(a1)
    factor = 3 * d / (9 * (64 - d * d))
    dist = NU * max(abs(x[0] - a1lo), abs(x[0] - a1hi)) + NU**2 * abs(x[1] + 1)
    dist += NU**3 * max(abs(x[2] - factor * a1lo), abs(x[2] - factor * a1hi))
    dist += sum(NU**k * abs(z) for k, z in enumerate(x[3:], 4))
    require(dist + first.err / (d * d) < Q(2, 5), "missed the Part 1 branch")


def low_roll(lo, hi):
    # Bound the Part 1 roll around an explicit three-mode constant on this
    # r interval. The desingularized error in a has l1 norm <= C_r delta^3.
    dl, dh = q_sqrt_lb(lo), q_sqrt_ub(hi)
    xlo, xhi = q_sqrt_lb(4 * (9 - hi)), q_sqrt_ub(4 * (9 - lo))
    left = [dl * xlo, -hi, 3 * lo * dl * xlo / (9 * (64 - lo))]
    right = [dh * xhi, -lo, 3 * hi * dh * xhi / (9 * (64 - hi))]
    a = [(x + y) / 2 for x, y in zip(left, right)]
    err = sum((y - x) / 2 for x, y in zip(left, right)) + Q(587, 5000) * dh**3
    return Roll(lo, hi, a, [Q(0)] * 3, err, Q(0))


def bounds(roll, lo, hi, sign, record, line=Q(0), isolated=None, ceiling=None):
    # Max norm over real scalars, Euclidean pairs (also valid for complex
    # vectors), and the individual tail coordinates. V is the identity on
    # the tail. Multiplication by a roll error has row sum <= 2*k*err.
    # A real centered scalar disk with both real extrema in (line,ceiling)
    # lies inside the circle having that interval as diameter.
    if ceiling is None:
        ceiling = -line
    require(isolated is None or ceiling > line, "invalid isolating contour")
    sizes = record["blocks"]
    require(all(s in (1, 2) for s in sizes) and sum(sizes) == M, "invalid block sizes")
    v = [list(map(Q, row)) for row in record["basis"]]
    require(len(v) == M and all(len(row) == M for row in v), "invalid basis")
    w = inverse(v)
    gain = max(Q(1), *(norm1(row) for row in v))
    require(
        isolated is None or isolated in [sum(sizes[:k]) for k in range(len(sizes))],
        "invalid scalar index",
    )
    ends = []
    for r in (lo, hi):
        a = roll.at(r)
        full = [[folded(r, a, sign, i, j) for j in range(M + len(a))] for i in range(M)]
        right = mm([row[:M] for row in full], v)
        transformed = mm(w, [r0 + row[M:] for r0, row in zip(right, full)])
        errors = [2 * roll.err * gain * sum(abs(x) * (k + HALF) for k, x in enumerate(row)) for row in w]
        row_bounds = []
        i = 0
        for size in sizes:
            if size == 1:
                inside = transformed[i][i]
            else:
                # Gershgorin upper bound for the Hermitian part of a real 2x2 block.
                inside = max(transformed[i][i], transformed[i + 1][i + 1])
                inside += abs(transformed[i][i + 1] + transformed[i + 1][i]) / 2
            outside = sum(
                errors[j] + norm1(transformed[j][:i]) + norm1(transformed[j][i + size :])
                for j in range(i, i + size)
            )
            if i == isolated:
                require(size == 1, "isolated block must be scalar")
                row_bounds.append(max(line - (inside - outside), inside + outside - ceiling))
            else:
                row_bounds.append(inside + outside - line)
            i += size
        # For k >= M+1/2 the magnitude -g(k)/k grows. All omitted rows
        # have convolution row norm <= 2*k*gain*(sum_k |a_k| + err).
        k = M + HALF
        tail = k * (k * (r - (1 - k * k) ** 2) + 2 * gain * (norm1(a) + roll.err))
        ends.append(max(tail - line, *row_bounds))
    # Every finite block log-norm estimate and tail bound above is convex
    # in the affine entries, so the two endpoint upper bounds suffice.
    return max(ends)


def read_rolls(archive):
    rows = [t for t in json.loads(archive.read_text())["boxes"] if Q(t["q"][1]) == 1]
    rows.sort(key=lambda t: Q(t["r"][0]))
    rolls = []
    for row in rows:
        lo, hi = map(Q, row["r"])
        cuts = [lo] + [x for x in (HIGH_START, HIGH_START + Q(1, 1000)) if lo < x < hi] + [hi]
        rolls.extend(roll_from_archive(row, a, b) for a, b in zip(cuts, cuts[1:]))
    require(rolls and rolls[-1].hi == Q(1, 4), "incomplete high-r roll cover")
    anchor(rolls[0])
    for left, right in zip(rolls, rolls[1:]):
        join(left, right)
    return rolls


def verify(archive, certificate, positive):
    from part1_exact_q_proof import certify_lemma_1_1
    from certify_pd_transect import check_box, replay as replay_positive

    require(__debug__, "use Python with assertions enabled")
    lemma = certify_lemma_1_1(Q(1, 10), NU)
    require(
        lemma["verified"] and lemma["C_r"] <= Q(587, 5000) and lemma["r1"] >= Q(2, 5),
        "Part 1 desingularized estimates failed",
    )
    rolls = read_rolls(archive)
    positive_data = positive if isinstance(positive, dict) else json.loads(positive.read_text())
    replay_positive(positive_data)
    first = check_box(positive_data["intervals"][0])
    last = check_box(positive_data["intervals"][-1])
    require(first.lo == LOW_INNER and last.hi == HIGH_INNER, "positive interval endpoints changed")
    # Check the lower positive endpoint against the Part 1 root. The explicit
    # center has three modes; the remaining l1_nu uncertainty in a is <= C_r*d^3.
    r = LOW_INNER
    dl, dh = q_sqrt_lb(r), q_sqrt_ub(r)
    xl, xh = q_sqrt_lb(4 * (9 - r)), q_sqrt_ub(4 * (9 - r))
    left = [dl * xl, -r, 3 * r * dl * xl / (9 * (64 - r))]
    right = [dh * xh, -r, 3 * r * dh * xh / (9 * (64 - r))]
    actual = first.roll_center(r)
    distance = sum(
        NU**k * max(abs(x - y), abs(x - z)) for k, (x, y, z) in enumerate(zip(actual, left, right), 1)
    )
    distance += sum(NU**k * abs(x) for k, x in enumerate(actual[3:], 4))
    require(distance + lemma["C_r"] * dh**3 < first.r1, "lower positive endpoint missed the Part 1 roll")
    upper = next(b for b in rolls if b.lo <= HIGH_INNER <= b.hi)
    a = last.roll_center(HIGH_INNER)
    b = upper.at(HIGH_INNER)
    a += [Q(0)] * (len(b) - len(a))
    distance = sum(NU**k * abs(x - y) for k, (x, y) in enumerate(zip(a, b), 1))
    require(
        distance + last.r0 < upper.unique or distance + upper.err < last.r1,
        "upper positive endpoint is on a different roll",
    )
    groups = [
        (Q(0), LOW_END, False),
        (HIGH_START, Q(1, 4), False),
        (LOW_END, LOW_INNER, True),
        (HIGH_INNER, HIGH_START, True),
    ]
    records = json.loads(certificate.read_text())
    checked = 0
    margins = []
    counts = []
    for start, stop, transition in groups:
        rows = [
            (Q(t["r"][0]), Q(t["r"][1]), t)
            for t in records
            if start <= Q(t["r"][0]) < Q(t["r"][1]) <= stop
        ]
        rows.sort(key=lambda z: z[0])
        edge = start
        worst = None
        for lo, hi, t in rows:
            require(edge == lo, "gap or overlap in spectral partition")
            edge = hi
            if hi <= LOW_INNER:
                roll = low_roll(lo, hi)
            else:
                roll = next((b for b in rolls if b.lo <= lo < hi <= b.hi), None)
                require(roll is not None, "missing high-r roll for spectral interval")
            idx = t["isolated"]
            require(
                (type(idx) is int and idx >= 0) if transition else idx is None,
                "invalid transition label",
            )
            require(len(t["parities"]) == 2, "both reflection sectors are required")
            line = -Q(1, 10) if transition else Q(0)
            val = max(
                bounds(roll, lo, hi, 1, t["parities"][0], line),
                bounds(roll, lo, hi, -1, t["parities"][1], line, idx),
            )
            require(val < 0, f"failed spectral bound for [{lo},{hi}]")
            worst = val if worst is None else max(worst, val)
        require(edge == stop and worst is not None, "missing spectral interval endpoint")
        margins.append(worst)
        counts.append(len(rows))
        checked += len(rows)
    require(checked == len(records), "extraneous spectral records")
    return len(rolls), counts, margins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cover", type=Path, default=ROOT / "data" / "part2_certificate.json")
    parser.add_argument("--bases", type=Path, default=ROOT / "data" / "pd_exclusion_bases.json")
    parser.add_argument("--positive", type=Path, default=ROOT / "data" / "pd_q1_interval.json")
    args = parser.parse_args()
    n, counts, margins = verify(args.cover, args.bases, args.positive)
    print(f"Verified {n} adjoining roll enclosures and both positive endpoint identities.")
    for title, count, bound in zip(
        ("lower exclusion", "upper exclusion", "lower transition", "upper transition"), counts, margins
    ):
        margin = (-bound * 10**9) // 1
        print(f"{title}: {count} interval(s), strict margin >= {margin} * 10^-9")


if __name__ == "__main__":
    main()
