"""Reconstruct witnesses and check the published Nikolaevskiy cover and point claims."""

import argparse
import hashlib
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path

from part2_affine_verifier import verify_bloch_box_affine_q, verify_roll_box_affine_q

ROOT = Path(__file__).resolve().parents[1]
NU = Q(21, 20)
DEN = 1 << 80
POINT_ARCHIVE_SHA256 = "9fd8fd996a1fa50cfc390f9f97f7169bced7d0f9f9819be2357fce91272e4592"
DISPLAYED_FIRST_MODES = {
    "pd_q1_r00032": "0.33935",
    "pd_q1_r00040": "0.37939",
    "pd_q1_r00050": "0.42415",
    "pd_q1_r00100": "0.59968",
    "pd_q1_r00200": "0.84763",
    "pd_q1_r00400": "1.19746",
    "pd_q1_r00500": "1.33808",
    "pd_q1_r00800": "1.68985",
    "pd_q1_r01050": "1.93338",
    "pd_q095_r0035": "0.78982",
    "pd_q105_r0075": "1.81295",
    "pd_q110_r0140": "2.60413",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Gaussian:
    re: Q
    im: Q

    def __add__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(self.re + other.re, self.im + other.im)
        return Gaussian(self.re + other, self.im)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(
                self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re
            )
        return Gaussian(self.re * other, self.im * other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Gaussian):
            mag = norm2(other)
            return (self * Gaussian(other.re, -other.im)) / mag
        return Gaussian(self.re / other, self.im / other)


def parts(x):
    return (x.re, x.im) if isinstance(x, Gaussian) else (x, Q(0))


def norm2(x):
    re, im = parts(x)
    return re * re + im * im


def dyadic(x):
    if isinstance(x, Gaussian):
        return Gaussian(dyadic(x.re), dyadic(x.im))
    return Q(round(x * DEN), DEN)


def dot(row, col):
    return sum(x * y for x, y in zip(row, col))


def matmul(a, b):
    cols = list(zip(*b))
    return [[dyadic(dot(row, col)) for col in cols] for row in a]


def div_round(n, d):
    quo, rem = divmod(n, d)
    twice = 2 * abs(rem)
    return quo + int(twice > abs(d) or (twice == abs(d) and quo % 2 == 1))


def real_inverse(matrix):
    # Work on fixed-point integers. No rounding error is trusted by the
    # subsequent verifier. Halfway ties are rounded to the even integer.
    n = len(matrix)
    aug = [
        [int(round(x * DEN)) for x in row] + [DEN if i == j else 0 for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(aug[i][j]))
        require(aug[p][j] != 0, "zero pivot during witness discovery")
        aug[j], aug[p] = aug[p], aug[j]
        scale = aug[j][j]
        aug[j] = [div_round(x * DEN, scale) for x in aug[j]]
        for i in range(n):
            scale = aug[i][j]
            if i != j and scale:
                aug[i] = [x - div_round(scale * y, DEN) for x, y in zip(aug[i], aug[j])]
    return [[Q(x, DEN) for x in row[n:]] for row in aug]


def inverse_hint(matrix):
    if not any(isinstance(x, Gaussian) for row in matrix for x in row):
        return real_inverse(matrix)
    # Real form of complex multiplication: [Re A, -Im A; Im A, Re A].
    re = [[parts(x)[0] for x in row] for row in matrix]
    im = [[parts(x)[1] for x in row] for row in matrix]
    expanded = [u + [-y for y in v] for u, v in zip(re, im)] + [v + u for u, v in zip(re, im)]
    inv = real_inverse(expanded)
    n = len(matrix)
    return [[Gaussian(inv[i][j], inv[n + i][j]) for j in range(n)] for i in range(n)]


def odd(a, k):
    if 0 < abs(k) <= len(a):
        return a[abs(k) - 1] if k > 0 else -a[-k - 1]
    return Q(0)


def roll_inverses(q, r, a, aq, ar):
    indices = range(1, len(a) + 1)
    jac = []
    jq = []
    jr = []
    for k in indices:
        v = k * q
        lam = v * v * ((v * v - 1) ** 2 - r)
        deriv = k * (6 * v**5 - 8 * v**3 + 2 * v * (1 - r))
        m = [odd(a, k - j) - odd(a, k + j) for j in indices]
        jac.append([(lam if j == k else 0) + v * t for j, t in zip(indices, m)])
        jq.append(
            [
                (deriv if j == k else 0) + k * t + v * (odd(aq, k - j) - odd(aq, k + j))
                for j, t in zip(indices, m)
            ]
        )
        jr.append([(-v * v if j == k else 0) + v * (odd(ar, k - j) - odd(ar, k + j)) for j in indices])
    A = inverse_hint(jac)

    def derivative(dj):
        return [[-x for x in row] for row in matmul(matmul(A, dj), A)]

    return A, derivative(jq), derivative(jr)


def bloch_witness(row, q, r, a, aq, ar, alternative=False):
    real = row["is_real"]
    require(type(real) is bool, "invalid real/complex classification")
    require(not real or Q(row["lam0"][1]) == 0, "expected a real seed")
    mode = row["sigma_mode"]
    require(mode in ("fixed", "half_q"), "unsupported Floquet mode")
    sig = Q(row["sigma_val"]) if mode == "fixed" else q / 2
    require(0 < sig <= q / 2, "frequency outside the Floquet zone")
    M = row["M"]
    indices = range(-M, M + 1)
    lr, li = map(Q, row["lam0"])
    lam = lr if real else Gaussian(lr, li)
    L = []
    Lq = []
    Lr = []
    for i in indices:
        k = i * q + sig
        dk = Q(i) if mode == "fixed" else i + Q(1, 2)
        g = k * k * (r - (1 - k * k) ** 2)
        gp = 2 * k * (r - 1) + 8 * k**3 - 6 * k**5
        L.append([(g - lam if i == j else 0) - k * odd(a, i - j) for j in indices])
        Lq.append(
            [(gp * dk if i == j else 0) - dk * odd(a, i - j) - k * odd(aq, i - j) for j in indices]
        )
        Lr.append([(k * k if i == j else 0) - k * odd(ar, i - j) for j in indices])
    # A dominant column of the shifted resolvent seeds an eigenvector. A
    # small fixed shift also permits an exact finite eigenvalue as input.
    shifted = [
        [x - (Q(1, 1 << 36) if i == j else 0) for j, x in enumerate(line)] for i, line in enumerate(L)
    ]
    hint = inverse_hint(shifted)
    star, col = max(
        ((i, j) for i in range(len(L)) for j in range(len(L))), key=lambda ij: norm2(hint[ij[0]][ij[1]])
    )
    if alternative:
        other = max((k for k in range(len(L)) if k != star), key=lambda k: norm2(hint[k][col]))
        require(4 * norm2(hint[other][col]) > norm2(hint[star][col]), "no comparable secondary pivot")
        star = other
    p = [dyadic(line[col] / hint[star][col]) for line in hint]

    def inv(lam_delta, vec):
        top = [Q(0)] + [Q(n == star) for n in range(len(vec))]
        return inverse_hint(
            [top]
            + [
                [-vec[i]] + [v - (lam_delta if i == j else 0) for j, v in enumerate(line)]
                for i, line in enumerate(L)
            ]
        )

    B = inv(Q(0), p)
    residual = [p[star] - 1] + [dot(line, p) for line in L]
    step = [dyadic(dot(line, residual)) for line in B]
    dl = -step[0]
    p = [z - x for z, x in zip(p, step[1:])]
    B = inv(dl, p)

    def tangent(dL):
        rhs = [Q(0)] + [dot(line, p) for line in dL]
        return [-dyadic(dot(line, rhs)) for line in B]

    tq, tr = tangent(Lq), tangent(Lr)
    l0, lq, lr = list(map(parts, [lam + dl, tq[0], tr[0]]))
    return (
        l0,
        lq,
        lr,
        list(map(parts, p)),
        list(map(parts, tq[1:])),
        list(map(parts, tr[1:])),
        star - M,
        [list(map(parts, line)) for line in B],
    )


def verify_box(row, alternative=False):
    qa, qb = map(Q, row["q"])
    ra, rb = map(Q, row["r"])
    q, r = (qa + qb) / 2, (ra + rb) / 2
    a, aq, ar = [list(map(Q, row[key])) for key in ("a0", "aq", "ar")]
    require(len(a) == len(aq) == len(ar) == row["N"], "inconsistent roll dimensions")
    roll = verify_roll_box_affine_q(qa, qb, ra, rb, NU, a, aq, ar, *roll_inverses(q, r, a, aq, ar))
    require(roll["verified"], f"roll failed: {roll.get('reason')}")
    witness = bloch_witness(row, q, r, a, aq, ar, alternative)
    l0, lq, lr = witness[:3]
    real = row["is_real"]
    bloch = verify_bloch_box_affine_q(
        qa, qb, ra, rb, NU, row["sigma_mode"], Q(row["sigma_val"]), a, aq, ar, roll["r0"], real, *witness
    )
    require(bloch["verified"], f"Bloch failed: {bloch.get('reason')}")
    if not real:
        imag_lower = l0[1] - abs(lq[1]) * (qb - qa) / 2 - abs(lr[1]) * (rb - ra) / 2 - bloch["r0"]
        require(imag_lower > 0, "imaginary part has no positive lower bound")
        bloch["im_lambda_lb"] = imag_lower
    return roll, bloch


def check_point(point):
    from certify_point_witnesses import verify_bloch_point_exact_q, verify_roll_point_exact_q

    q, r, sig = map(Q, [point["q"], point["r"], point["sigma"]])
    n = point["N"]
    ks = range(1, n + 1)
    lam = [(q * k) ** 2 * (((q * k) ** 2 - 1) ** 2 - r) for k in ks]
    a = [Q(point["a1_exact"]), lam[0] / q] + [Q(0)] * (n - 2)

    def system(a):
        f = [
            lam_k * z + q * k / 2 * sum(odd(a, j) * odd(a, k - j) for j in range(-n, n + 1))
            for k, (lam_k, z) in enumerate(zip(lam, a), 1)
        ]
        jac = [
            [(lam[k - 1] if k == j else 0) + q * k * (odd(a, k - j) - odd(a, k + j)) for j in ks]
            for k in ks
        ]
        return f, jac

    for step in range(9):
        f, jac = system(a)
        if step < 6:
            # Hold the archived a1 fixed; solve the first and k >= 3 equations.
            use = [0] + list(range(2, n))
            A = inverse_hint([jac[i][1:] for i in use])
            diff = [Q(0)] + [dyadic(dot(line, [f[i] for i in use])) for line in A]
        else:
            diff = [dyadic(dot(line, f)) for line in inverse_hint(jac)]
        a = [v - d for v, d in zip(a, diff)]
    A = inverse_hint(system(a)[1])
    roll = verify_roll_point_exact_q(q, r, NU, a, A)
    require(roll["verified"], f"roll {roll}")
    if point["tag"] in DISPLAYED_FIRST_MODES:
        display = Q(DISPLAYED_FIRST_MODES[point["tag"]])
        require(
            abs(a[0] - display) + roll["r0"] / NU < Q(1, 200000),
            "certified first mode rounds differently from the printed table",
        )
    seed = dict(
        M=point["M"],
        lam0=[point["lambda_re_exact"], point["lambda_im_exact"]],
        is_real=point["is_real"],
        sigma_mode="fixed",
        sigma_val=sig,
    )
    l0, _, _, p, _, _, star, B = bloch_witness(seed, q, r, a, [Q(0)] * n, [Q(0)] * n)
    b = verify_bloch_point_exact_q(q, r, NU, sig, a, roll["r0"], point["is_real"], l0, p, star, B)
    require(b["verified"], "point Bloch failed")
    require(point["is_real"] or l0[1] > b["r0"], "zero Im")
    # The manuscript quotes six-place downward growth bounds and upward
    # radii. Our radii describe the reconstructed centers.
    require(b["re_lambda_lb"] >= Q(point["re_lambda_lb_floor6"]), "published point growth floor missed")
    require(roll["r0"] <= Q(point["roll_r0_ceil"]), "published roll radius ceiling exceeded")
    require(b["r0"] <= Q(point["bloch_r0_ceil2"]), "published Bloch radius ceiling exceeded")
    return b["re_lambda_lb"], roll["r0"], b["r0"]


@contextmanager
def rational_backend(accelerate):
    # The verifier imports Fraction at module scope. Restore the original
    # arithmetic after this optional, single-process CLI run.
    global Q, NU
    from fractions import Fraction
    import certify_point_witnesses as point
    import part2_affine_verifier as affine

    arithmetic = Fraction
    if accelerate:
        try:
            from gmpy2 import mpq as arithmetic
        except ImportError as exc:
            raise SystemExit("--gmp requires gmpy2; omit the flag to use fractions.Fraction") from exc
    saved = Q, NU, point.Fraction, affine.Fraction
    try:
        Q = point.Fraction = affine.Fraction = arithmetic
        NU = Q(21, 20)
        yield
    finally:
        Q, NU, point.Fraction, affine.Fraction = saved


def category(row):
    if not row["is_real"]:
        return "oscillatory"
    return "period-doubling" if row["sigma_mode"] == "half_q" else "sideband"


def global_checks(strips, onset_path):
    from part1_exact_q_proof import certify_lemma_1_1
    from part2_run_full_cover import audit_tiling_and_gluing

    # Part 1 and the global audits use standard-library rationals internally.
    # The canonical strings crossing this boundary can be parsed identically
    # for either local arithmetic backend.
    with rational_backend(False):
        onset = certify_lemma_1_1(Q(1, 10))
        return audit_tiling_and_gluing(strips, onset_path, certified_onset=onset)


def replay(base, group="all", index=None, progress=False):

    require(__debug__, "use Python with assertions enabled")
    expected = {"period-doubling": 3160, "sideband": 49, "oscillatory": 4482}
    summary = {}
    if index is None and group in ("all", "points"):
        data = (base / "point_witnesses_certificate.json").read_bytes()
        require(
            hashlib.sha256(data).hexdigest() == POINT_ARCHIVE_SHA256,
            "point archive differs from the reviewed release",
        )
        points = json.loads(data)["points"]
        require(
            len(points) == 23 and len({b["tag"] for b in points}) == 23,
            "expected the 23 distinct point claims",
        )
        for b in points:
            try:
                check_point(b)
            except (ArithmeticError, ValueError) as exc:
                raise ValueError(f"point {b['tag']}: {exc}") from exc
        summary["points"] = len(points)
        if group == "points":
            return summary
    archive = json.loads((base / "part2_certificate.json").read_text())
    counts = {c: 0 for c in expected}
    growth = {}
    imag = None
    fallback = 0
    strips = {s["strip"]: {**s, "boxes": []} for s in archive["strips"]}
    digest = hashlib.sha256()
    for i, row in enumerate(archive["boxes"]):
        kind = category(row)
        if (group != "all" and group != kind) or (index is not None and index != i):
            continue
        try:
            try:
                roll, bloch = verify_box(row)
            except ValueError:
                roll, bloch = verify_box(row, alternative=True)
                fallback += 1
        except (ArithmeticError, ValueError) as exc:
            raise ValueError(f"box {i} ({kind}): {exc}") from exc
        g = bloch["re_lambda_lb"]
        growth[kind] = min(growth.get(kind, g), g)
        im = bloch.get("im_lambda_lb", Q(0))
        if kind == "oscillatory":
            imag = im if imag is None else min(imag, im)
        counts[kind] += 1
        fresh = dict(
            row,
            roll_r0=str(roll["r0"]),
            roll_r1=str(roll["r1"]),
            bloch_r0=str(bloch["r0"]),
            re_lambda_lb=str(g),
        )
        strips[row["strip"]]["boxes"].append(fresh)
        digest.update(f"{i} {g} {im} {roll['r0']} {roll['r1']}\n".encode("ascii"))
        if progress and sum(counts.values()) % 250 == 0:
            print(f"Checked {sum(counts.values())} local boxes.", flush=True)
    if index is None:
        required = expected if group == "all" else {group: expected[group]}
        require(all(counts[k] == n for k, n in required.items()), "incomplete local box coverage")
    else:
        require(sum(counts.values()) == 1, "indexed box missing from selection")
    if group == "all" and index is None:
        # The two possible containment directions use the uniqueness radius
        # and the desingularized error coefficient respectively.
        checks = global_checks(list(strips.values()), base / "part1_certificate.json")
        require(
            checks["tiling_verified"] and checks["total_boxes"] == sum(counts.values()),
            "global tiling failed",
        )
        summary["shared_edges"] = checks["internal_edges_checked"]
        summary["onset_segments"] = checks["part1_part2_segments_checked"]
    summary.update(
        boxes={k: v for k, v in counts.items() if v},
        alternate_pivots=fallback,
        min_growth={k: str(v) for k, v in growth.items()},
        sha256_local_bounds=digest.hexdigest(),
    )
    if imag is not None:
        summary["min_oscillation_frequency"] = str(imag)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--data",
        type=Path,
        default=ROOT / "data",
        help="directory containing the release certificate JSON files",
    )
    parser.add_argument(
        "--group", choices=("all", "points", "sideband", "period-doubling", "oscillatory"), default="all"
    )
    parser.add_argument("--box", type=int, metavar="INDEX", help="check one zero-based archive row")
    parser.add_argument("--gmp", action="store_true", help="use optional gmpy2 rational arithmetic")
    parser.add_argument("--progress", action="store_true", help="report each 250 completed boxes")
    args = parser.parse_args()
    if args.box is not None and args.group == "points":
        parser.error("--box applies to the 2D cover")
    with rational_backend(args.gmp):
        print(
            json.dumps(replay(args.data, args.group, args.box, args.progress), indent=2, sort_keys=True)
        )


if __name__ == "__main__":
    main()
