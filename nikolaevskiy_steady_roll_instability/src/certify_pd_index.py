"""Count unstable anti-periodic eigenvalues on the complete q=1 transect."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from certify_pd_crossings import replay_crossings
from certify_pd_exclusion import Roll, bounds, require
from certify_pd_transect import check_box

ROOT = Path(__file__).resolve().parents[1]


def check_index(positive, certificate):
    # The crossing replay already identified these rolls and established a
    # positive real eigenvalue in every interval. Recompute their enclosures
    # for use in the complementary spectrum and isolated-disk bounds.
    records = certificate["intervals"]
    require(len(records) == len(positive["intervals"]) == 40, "incomplete index interval list")
    matrices = certificate["matrices"]
    worst = None
    largest_upper = Q(0)
    for row, t in zip(positive["intervals"], records):
        require(row["r"] == t["r"], "index interval differs from the positive transect")
        idx = t["basis"]
        require(type(idx) is int and 0 <= idx < len(matrices), "invalid basis index")
        record = matrices[idx]
        require(len(record["parities"]) == 2, "missing reflection sector")
        star = record["isolated"]
        require(type(star) is int and star >= 0, "missing isolated odd-sector block")
        box = check_box(row)
        largest_upper = max(largest_upper, box.eigen_upper)
        roll = Roll(box.lo, box.hi, box.a0, box.ar, box.r0, box.r1)
        even, odd = record["parities"]
        left, right = -Q(1, 10), Q(1, 2)
        # There is no exceptional block in the even sector. The odd
        # scalar disk must lie inside the circle of diameter [left,right].
        upper = max(
            bounds(roll, box.lo, box.hi, 1, even, left, None, right),
            bounds(roll, box.lo, box.hi, -1, odd, left, star, right),
        )
        require(upper < 0, f"spectral separation failed on [{box.lo},{box.hi}]")
        worst = upper if worst is None else max(worst, upper)
    require(worst < -Q(8, 1000), "uniform central separation margin missed")
    require(largest_upper < Q("0.224902"), "central peak upper bound missed")
    return len(records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "data")
    args = parser.parse_args()
    require(__debug__, "use Python with assertions enabled")
    positive = json.loads((args.data / "pd_q1_interval.json").read_text())
    # Use these same parsed records for the complete partition, roll-identity,
    # and positive-eigenvalue checks and for the complementary sector bounds.
    replay_crossings(args.data, positive)
    certificate = json.loads((args.data / "pd_q1_index_bases.json").read_text())
    count = check_index(positive, certificate)
    print(
        f"Verified one simple positive real eigenvalue and Re(lambda)<-0.1 for the remaining spectrum on {count} central intervals."
    )
    print("Verified the anti-periodic right-half-plane index for 0<r<=0.25 at q=1.")


if __name__ == "__main__":
    main()
