"""Verify the individual historical growth floors against reconstructed eigenpairs."""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import replay_affine_archive as primary

ROOT = Path(__file__).resolve().parents[1]
PARENT_RECEIPT_SHA256 = "90ac4d1734f984683cb5073d321b2c5235c456972913b903d10c5d1d59700c68"


def q_halves(row):
    # Translating the affine roll center preserves its value at every point
    # in either closed child, including their common edge.
    lo, hi = map(Fraction, row["q"])
    mid = (lo + hi) / 2
    for left, right in ((lo, mid), (mid, hi)):
        shift = (left + right) / 2 - mid
        a0 = [str(Fraction(x) + shift * Fraction(y)) for x, y in zip(row["a0"], row["aq"])]
        yield dict(row, q=[str(left), str(right)], a0=a0)


def checked(row, alternative=False):
    roll, bloch = primary.verify_box(row, alternative)
    return roll, bloch["re_lambda_lb"], bloch.get("im_lambda_lb", primary.Q(0))


def verify_child(row, parent, floor):
    for alternate in (False, True):
        try:
            roll, growth, _ = checked(row, alternate)
        except ValueError:
            continue
        if growth >= floor:
            primary.require(
                roll["r0"] < parent["r1"] or parent["r0"] < roll["r1"],
                "child roll was not identified with the parent roll",
            )
            return growth
    raise ValueError("the child did not reach the historical growth floor")


def certify(data, receipt, progress=False):
    primary.require(__debug__, "use Python with assertions enabled")
    receipt_bytes = receipt.read_bytes()
    primary.require(
        hashlib.sha256(receipt_bytes).hexdigest() == PARENT_RECEIPT_SHA256,
        "parent receipt differs from the reviewed release",
    )
    base = json.loads(receipt_bytes)
    payload = data.read_bytes()
    primary.require(
        hashlib.sha256(payload).hexdigest() == base["inputs_sha256"]["data/part2_certificate.json"],
        "parent archive digest mismatch",
    )
    primary.require(
        hashlib.sha256(Path(primary.__file__).read_bytes()).hexdigest() == base["replay_source_sha256"],
        "parent verifier digest mismatch",
    )
    point_payload = data.with_name("point_witnesses_certificate.json").read_bytes()
    primary.require(
        hashlib.sha256(point_payload).hexdigest()
        == base["inputs_sha256"]["data/point_witnesses_certificate.json"],
        "parent point archive digest mismatch",
    )
    points = json.loads(point_payload)["points"]
    for point in points:
        growth, _, _ = primary.check_point(point)
        primary.require(
            growth >= primary.Q(point["re_lambda_lb_exact"]),
            f"historical point floor missed at {point['tag']}",
        )
    rows = json.loads(payload)["boxes"]
    primary.require(len(rows) == 7691, "expected the full published cover")
    baseline = hashlib.sha256()
    exact_floors = hashlib.sha256()
    split = []
    original = alternate_count = 0
    least_margin = None
    for i, row in enumerate(rows):
        floor = primary.Q(row["re_lambda_lb"])
        try:
            roll, g, im = checked(row)
            used_alternate = False
        except ValueError:
            roll, g, im = checked(row, True)
            used_alternate = True
        baseline.update(f"{i} {g} {im} {roll['r0']} {roll['r1']}\n".encode("ascii"))
        if g >= floor:
            original += 1
        else:
            if not used_alternate:
                try:
                    alt_roll, alternative, _ = checked(row, True)
                except ValueError:
                    alternative = None
                if alternative is not None:
                    primary.require(
                        alt_roll["r0"] == roll["r0"] and alt_roll["r1"] == roll["r1"],
                        "alternate roll mismatch",
                    )
                    g = max(g, alternative)
            if g >= floor:
                alternate_count += 1
            else:
                children = list(q_halves(row))
                try:
                    values = [verify_child(child, roll, floor) for child in children]
                except ValueError as exc:
                    raise ValueError(f"box {i}: {exc}") from exc
                g = min(values)
                split.append(
                    dict(
                        index=i,
                        q=row["q"],
                        r=row["r"],
                        q_mid=children[0]["q"][1],
                        sigma=row["sigma_val"],
                        M=row["M"],
                        N=row["N"],
                        historical=str(floor),
                        child_bounds=[str(v) for v in values],
                    )
                )
        primary.require(g >= floor, f"historical bound missed at box {i}")
        delta = g - floor
        least_margin = delta if least_margin is None else min(least_margin, delta)
        exact_floors.update(f"{i} {floor} {g}\n".encode("ascii"))
        if progress and (i + 1) % 250 == 0:
            print(f"Checked {i+1} historical growth floors.", flush=True)
    primary.require(
        baseline.hexdigest() == base["results"]["sha256_local_bounds"],
        "fresh parent bounds differ from the globally verified reconstruction",
    )
    return dict(
        verified=len(rows),
        exact_point_floors=len(points),
        primary_whole=original,
        additional_whole=alternate_count,
        q_bisections=split,
        minimum_margin=str(least_margin),
        primary_local_sha256=baseline.hexdigest(),
        historical_comparisons_sha256=exact_floors.hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cover", type=Path, default=ROOT / "data/part2_certificate.json")
    parser.add_argument(
        "--parent-receipt", type=Path, default=ROOT / "receipts/affine-archive-reconstruction.json"
    )
    parser.add_argument("--gmp", action="store_true", help="use optional gmpy2 rational arithmetic")
    parser.add_argument("--progress", action="store_true")
    args = parser.parse_args()
    with primary.rational_backend(args.gmp):
        print(
            json.dumps(certify(args.cover, args.parent_receipt, args.progress), sort_keys=True, indent=2)
        )


if __name__ == "__main__":
    main()
