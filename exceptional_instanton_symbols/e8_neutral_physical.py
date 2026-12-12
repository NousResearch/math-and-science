"""Reconstruct the neutral weight block independently from the split two-forms."""
import gzip
import json
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from e8_dimensions import PROJECT, SOURCE_HASHES, require
from e8_quartic import EXTRA_HASHES, MASKS, encode, extend_basis, make_forms


def weight(mask):
    return encode((mask >> j) & 1 for j in range(8))


def axis_of(mask):
    return mask // 2 if mask < 128 else (mask ^ 255) // 2 + 64


def literal_digest(rows, columns):
    # The frozen column labels order the generator and then the increasing index pair.
    labels = sorted((g, min(a, b), max(a, b)) for g, a, b in columns)
    positions = {label: j for j, label in enumerate(labels)}
    require(len(positions) == len(columns), "Repeated physical column label")
    triples = []
    for masks, row in rows.items():
        indices = [axis_of(mask) for mask in masks]
        row_sign = (-1) ** sum(a > b for a, b in combinations(indices, 2))
        key = sum(index << (7*j) for j, index in enumerate(sorted(indices)))
        for column, value in row.items():
            g, a, b = columns[column]
            index = positions[g, min(a, b), max(a, b)]
            column_sign = 1 if a < b else -1
            triples.append((key, index, row_sign * column_sign * value))
    raw = "".join(f"{key}\t{index}\t{value}\n" for key, index, value in sorted(triples)).encode()
    archive = Path(__file__).with_name("e8_neutral") / "coordinates.tsv.gz"
    require(raw == gzip.decompress(archive.read_bytes()), "Signed physical and exported coordinates differ")
    return sha256(raw).hexdigest()


def model_rows():
    forms = make_forms()
    weights = [set(weight(a) + weight(b) for a, b in form) for form in forms]
    require(all(len(group) == 1 for group in weights), "A generator mixes weights")
    by_weight = defaultdict(list)
    for g, group in enumerate(weights):
        by_weight[next(iter(group))].append(g)
    target = encode((2, 2, 2, 2, 2, 2, 1, 1))
    rows = defaultdict(dict)
    columns = []
    for a, b in combinations(MASKS, 2):
        for g in by_weight[target - weight(a) - weight(b)]:
            for (c, d), value in forms[g].items():
                if a in (c, d) or b in (c, d):
                    continue
                key = tuple(sorted((a, b, c, d)))
                sign = (-1) ** ((a > c) + (a > d) + (b > c) + (b > d))
                rows[key][len(columns)] = sign * value
            columns.append((g, axis_of(a), axis_of(b)))
    return rows, columns


def rank(rows):
    basis = {}
    # The existing elimination may update a row in place.
    extend_basis((row.copy() for row in rows), basis)
    return len(basis)


def run():
    for name, expected in {**SOURCE_HASHES, **EXTRA_HASHES}.items():
        require(sha256((PROJECT / name).read_bytes()).hexdigest() == expected, f"Source drift in {name}")
    rows, columns = model_rows()
    ranks = [None] * 128
    for mask in MASKS:
        axis = axis_of(mask)
        require(ranks[axis] is None, "Repeated physical axis")
        ranks[axis] = rank(row for key, row in rows.items() if mask not in key)
    result = dict(physical_columns=len(columns), physical_nonzero_rows=len(rows),
                  nonzero_entries=sum(map(len, rows.values())), intact_rank=rank(rows.values()),
                  physical_axis_ranks=ranks)
    require((len(columns), len(rows), result["nonzero_entries"]) == (816, 3872, 18912),
            "Physical matrix dimensions or support size differ")
    require(result["intact_rank"] == 765 and ranks == [730]*32 + [758]*32 + [764]*32 + [758]*32,
            "Physical rank profile differs")
    result["canonical_signed_coordinates_sha256"] = literal_digest(rows, columns)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    run()
