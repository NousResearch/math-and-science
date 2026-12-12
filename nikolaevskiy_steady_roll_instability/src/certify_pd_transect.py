"""Replay the q=1, sigma=1/2 interval proof using exact rational witnesses."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path

from part2_affine_verifier import q_sqrt_lb, q_sqrt_ub, verify_bloch_box_affine_q, verify_roll_box_affine_q


NU = Q(21, 20)
LOWER, ANCHOR, UPPER = Q("0.00295"), Q("0.01"), Q("0.1107")
CHECKPOINTS = (Q("0.04"), Q("0.042"))
CERTIFICATE = Path(__file__).resolve().parents[1] / "data" / "pd_q1_interval.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rationals(values):
    if isinstance(values, list):
        return [rationals(value) for value in values]
    return Q(values)


@dataclass
class Enclosure:
    lo: Q
    hi: Q
    a0: list
    ar: list
    r0: Q
    r1: Q
    eigen_lower: Q
    eigen_upper: Q

    def roll_center(self, r):
        shift = r - (self.lo + self.hi) / 2
        return [a + shift * slope for a, slope in zip(self.a0, self.ar)]


def check_box(record):
    lo, hi = rationals(record["r"])
    require(LOWER <= lo <= hi <= UPPER, "r outside the stated transect")
    a0, ar, inverse, inverse_r = (rationals(record[key]) for key in ("a0", "ar", "A", "Ar"))
    zeros = [Q(0)] * len(a0)
    require(len(a0) == len(ar) == 8, "expected eight roll modes")
    roll = verify_roll_box_affine_q(
        Q(1), Q(1), lo, hi, NU, a0, zeros, ar, inverse, [zeros for _ in zeros], inverse_r
    )
    require(roll["verified"], f"roll certification failed on [{lo}, {hi}]")
    # q is fixed, so all q slopes can be zero. Only the real Bloch branch is used.
    p0, pr = ([(Q(value), Q(0)) for value in record[key]] for key in ("p0", "pr"))
    require(len(p0) == len(pr) == 11, "expected eleven Bloch modes")
    lam, lam_r = (Q(record[key]) for key in ("lambda", "lambda_r"))
    matrix = [[(Q(value), Q(0)) for value in row] for row in record["B"]]
    star = record["n_star"]
    require(isinstance(star, int) and -5 <= star <= 5, "invalid normalizing mode")
    bloch = verify_bloch_box_affine_q(
        Q(1), Q(1), lo, hi, NU, "half_q", Q(0), a0, zeros, ar, roll["r0"], True,
        (lam, Q(0)), (Q(0), Q(0)), (lam_r, Q(0)), p0, [(Q(0), Q(0))] * len(p0),
        pr, star, matrix,
    )
    require(bloch["verified"], f"real period-doubling certification failed on [{lo}, {hi}]")
    upper = lam + abs(lam_r) * (hi - lo) / 2 + bloch["r0"]
    return Enclosure(lo, hi, a0, ar, roll["r0"], roll["r1"], bloch["re_lambda_lb"], upper)


def same_roll(left, right, r):
    require(left.lo <= r <= left.hi and right.lo <= r <= right.hi, "missing common parameter")
    error = sum(abs(a-b) * NU**k for k, (a,b) in
                enumerate(zip(left.roll_center(r), right.roll_center(r)), start=1))
    require(error + left.r0 < right.r1 or error + right.r0 < left.r1,
            f"shared roll at r={r} is not enclosed by either uniqueness ball")


def check_onset_anchor(box):
    # At q=1, r=1/100 the Part 1 root has a uniqueness radius 2/5 in x.
    delta = Q(1, 10)
    x = [a / (delta if k == 1 else delta**2) for k, a in enumerate(box.roll_center(ANCHOR), 1)]
    lambda2 = 4 * (9 - ANCHOR)
    lambda3 = 9 * (64 - ANCHOR)
    x1_low, x1_high = q_sqrt_lb(lambda2), q_sqrt_ub(lambda2)
    third = 3 * delta / lambda3
    deviation = NU * max(abs(x[0] - x1_low), abs(x[0] - x1_high)) + NU**2 * abs(x[1] + 1)
    deviation += NU**3 * max(abs(x[2] - third*x1_low), abs(x[2] - third*x1_high))
    deviation += sum(NU**k * abs(value) for k, value in enumerate(x[3:], 4))
    require(deviation + box.r0 / delta**2 < Q(2, 5), "transect missed the Part 1 branch")


def replay(records):
    boxes = [check_box(record) for record in records["intervals"]]
    require(boxes and boxes[0].lo == LOWER and boxes[-1].hi == UPPER, "missing endpoints")
    require(all(b.lo < b.hi for b in boxes), "degenerate interval")
    for left, right in zip(boxes, boxes[1:]):
        require(left.hi == right.lo, "intervals must meet exactly")
        same_roll(left, right, left.hi)
    anchor = next(box for box in boxes if box.lo <= ANCHOR <= box.hi)
    check_onset_anchor(anchor)
    witnesses = [check_box(record) for record in records["points"]]
    require([w.lo for w in witnesses] == list(CHECKPOINTS), "missing growth checkpoints")
    for point in witnesses:
        require(point.lo == point.hi, "checkpoint must be a singleton")
        same_roll(point, next(b for b in boxes if b.lo <= point.lo <= b.hi), point.lo)
    require(witnesses[0].eigen_upper < Q("0.172032") and witnesses[1].eigen_lower > Q("0.172298"),
            "growth checkpoints do not give the quoted separation")
    require(min(b.eigen_lower for b in boxes) > Q("0.00024"), "uniform growth margin missed")
    return len(boxes)


def make_witness(lo, hi):
    # Only this optional discovery step uses floating point and NumPy.
    from part2_affine_cover import gen_affine_bloch_witness, gen_affine_roll_witness
    center = float((lo + hi) / 2)
    a0, _, ar, inverse, _, inverse_r, a, a_q, a_r = gen_affine_roll_witness(1.0, center, N=8)
    b = gen_affine_bloch_witness(1.0, center, Q(1), a, a_q, a_r, M=5, force_half_q=True)
    require(b["is_real"] and b["sigma_mode"] == "half_q", "unexpected discovery branch")
    return dict(r=[lo, hi], a0=a0, ar=ar, A=inverse, Ar=inverse_r, n_star=b["n_star"],
                p0=[z[0] for z in b["p0"]], pr=[z[0] for z in b["pr"]],
                B=[[z[0] for z in row] for row in b["A_fin"]],
                **{"lambda": b["lam0"][0], "lambda_r": b["lam_r"][0]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", type=Path, default=CERTIFICATE)
    parser.add_argument("--regenerate", type=Path, metavar="NEW_FILE",
                        help="generate and check new witnesses for the same partition")
    args = parser.parse_args()
    if not __debug__:
        parser.error("the underlying interval verifiers require assertions enabled")
    records = json.loads(args.witnesses.read_text())
    if args.regenerate:
        records = {key: [make_witness(*rationals(row["r"])) for row in records[key]]
                   for key in ("intervals", "points")}
    count = replay(records)
    if args.regenerate:
        with args.regenerate.open("x") as output:
            json.dump(records, output, default=str, separators=(",", ":"))
            output.write("\n")
    print(f"Verified {count} adjoining intervals, Part 1 branch identity, and two growth checkpoints.")


if __name__ == "__main__":
    main()
