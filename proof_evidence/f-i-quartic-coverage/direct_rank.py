"""Rebuild the frozen F I generators and compute quartic ranks by rational elimination."""
import argparse
import ast
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re
import subprocess


BASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PREFIX = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas"
PINS = {
    "Literal": "2a5bd99e545918c5e304ccd43e0e70a20c87815a77316d4798a4ea1d469fd832",
    "SplitDefs": "db32fa02ce76fd9bfd20db59f2644ea8c3a8210ecbec756bd70112b2ea762579",
    "SplitSparseRestrict": "f2ca0ed07640b252c556dc259d525a9a5f2dca55b171c741237f7b11e0249784",
    "WeightCert": "0bd7882ed780795b56722a7d07dab231bea491383b74b6e00827b806536ced60",
    "SplitPairRows": "0fed4406f365bc66862c3946f3af26ba1bdd8f313c79a336bba01ff4058de980",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(repo, name):
    key = f"{BASE}:{PREFIX}/{name}.lean"
    raw = subprocess.check_output(["git", "-C", str(repo), "show", key])
    require(sha256(raw).hexdigest() == PINS[name], f"source hash mismatch for {name}")
    return raw.decode()


def literal(text, name):
    line = next(line for line in text.splitlines() if line.startswith(f"def {name} "))
    match = re.search(r"(\[.*\])", line.split(":=", 1)[1])
    require(match is not None, f"missing list in {name}")
    return ast.literal_eval(match[1])


def wedge(indices):
    if len(set(indices)) != len(indices):
        return (), 0
    sign = (-1) ** sum(i > j for i, j in combinations(indices, 2))
    return tuple(sorted(indices)), sign


def generators():
    # Elementary matrices in their complex three-by-three quaternionic blocks.
    # Only Re(M)+Im(M) is used by splitEntry, so each nonzero coefficient is ±1.
    for u in (0, 2, 4):
        v = u + 1
        yield {(u, u): 1, (v, v): -1}
        yield {(u, v): 1, (v, u): -1}
        yield {(u, v): 1, (v, u): 1}
    for u, v in combinations((0, 2, 4), 2):
        for a, b, c, d, sign2, transpose in (
            (u, v, u + 1, v + 1, 1, -1),
            (u, v, u + 1, v + 1, -1, 1),
            (u, v + 1, u + 1, v, -1, -1),
            (u, v + 1, u + 1, v, 1, 1),
        ):
            yield {(a, b): 1, (b, a): transpose, (c, d): sign2, (d, c): transpose * sign2}


def primitive_basis():
    for i, j, k in product((0, 1), (2, 3), (4, 5)):
        yield {(i, j, k): 1}
    for k in range(6):
        p, q = [i for i in (0, 2, 4) if i != 2 * (k // 2)]
        s, u = wedge((k, p, p + 1))
        t, v = wedge((k, q, q + 1))
        yield {s: u, t: -v}


def induced(generator, triple):
    out = Counter()
    for idx, col in enumerate(triple):
        for (row, basis_col), coeff in generator.items():
            if col == basis_col:
                target, sign = wedge(triple[:idx] + (row,) + triple[idx + 1:])
                out[target] += coeff * sign
    return out


def quaternionic(triple):
    target, sign = wedge(tuple(i ^ 1 for i in triple))
    return {target: sign * (-1) ** sum(i % 2 for i in triple)}


def restrict(action, basis):
    return [
        [sum(x * y * action(t).get(s, 0) for s, x in row.items() for t, y in column.items())
         for column in basis]
        for row in basis
    ]


def reconstruct(src):
    triples = list(combinations(range(6), 3))
    require(literal(src["Literal"], "triples20") == triples, "triple order")
    basis = list(primitive_basis())
    sparse = literal(src["SplitSparseRestrict"], "primSupport")
    require([{triples[t]: x for t, x in col} for col in sparse] == basis, "primitive column mismatch")
    sp = [restrict(lambda t: induced(gen, t), basis) for gen in generators()]
    quat = restrict(quaternionic, basis)
    require(len(sp) == 21, "symplectic generator count")

    def split(g, i, j):
        if g < 21:
            return sp[g][i][j - 14] if i < 14 <= j else 0
        if g == 21:
            return (1 if i < 8 else 2) if j == i + 14 else 0
        return quat[i % 14][j % 14] if (g == 22 and j < 14) or (g == 23 and i >= 14) else 0

    forms = []
    for g in range(24):
        form = {}
        for i, j in combinations(range(28), 2):
            value = split(g, i, j)
            if value:
                form[i, j] = value
        forms.append(form)
    return forms


def check_pair_data(text, forms):
    body = text.split("def pairData : Array (List ℤ) := #")[1].split("def decodePair")[0]
    packed = ast.literal_eval(body.strip())
    require(len(packed) == len(forms), "pair table length")
    for g, signed in enumerate(packed):
        recorded = {}
        for item in signed:
            magnitude, position = divmod(abs(item) - 1, 2048)
            i, j = divmod(position, 64)
            require(0 <= i < j < 28 and (i, j) not in recorded, "invalid pair coordinate")
            recorded[i, j] = (magnitude + 1) * (1 if item > 0 else -1)
        require(recorded == forms[g], f"pair table disagrees with the reconstructed form {g}")


def check_weight_pairs(src, forms):
    wt = literal(src["SplitDefs"], "wt")
    wt += [-x for x in wt]
    target = literal(src["WeightCert"], "whi")
    signs = literal(src["WeightCert"], "wsign")
    partners = literal(src["WeightCert"], "wpartner")
    count = reversed_sign_failures = 0
    for g, form in enumerate(forms):
        for i, j in combinations(range(28), 2):
            w = wt[i] + wt[j]
            value = form.get((i, j), 0)
            term = signs[g] * forms[partners[g]].get((i, j), 0)
            require(not value or abs(w) == abs(target[g]), f"weight support at {g}, {i}, {j}")
            lhs = 2 * value if w == target[g] else 0
            require(lhs == value + term, f"weight identity at {g}, {i}, {j}")
            reversed_sign_failures += lhs != value - term
            count += 1
    require(count == 9072 and reversed_sign_failures == 262, "weight control totals")
    return count, reversed_sign_failures


def quartic_rows(forms):
    for i, j in combinations(range(28), 2):
        for form in forms:
            row = {}
            for (a, b), coeff in form.items():
                word = (i, j, a, b)
                if len(set(word)) == 4:
                    inversions = sum(u > v for u, v in combinations(word, 2))
                    row[sum(1 << u for u in word)] = (-1)**inversions * coeff
            yield row


def primitive(row):
    divisor = reduce(gcd, row.values())
    return {k: value // divisor for k, value in row.items()} if divisor > 1 else row


def rational_rank(rows, erased=None):
    pivots = {}
    for original in rows:
        if erased is None:
            row = original
        else:
            row = {key: x for key, x in original.items() if not (key >> erased) & 1}
        while row:
            key = min(row)
            if key not in pivots:
                pivots[key] = primitive(row)
                break
            other = pivots[key]
            a, b = row[key], other[key]
            common = gcd(a, b)
            a, b = a // common, b // common
            new = {}
            for k in row.keys() | other.keys():
                value = b * row.get(k, 0) - a * other.get(k, 0)
                if value:
                    new[k] = value
            row = primitive(new) if new else {}
    return len(pivots)


def run(repo, all_erasures):
    src = {name: source(repo, name) for name in PINS}
    forms = reconstruct(src)
    check_pair_data(src["SplitPairRows"], forms)
    n_weight, negative = check_weight_pairs(src, forms)
    rows = list(quartic_rows(forms))
    entries = sum(map(len, rows))
    require(len(rows) == 9072 and entries == 85150, "quartic dimensions")
    rank = rational_rank(rows)
    require(rank == 8036, "quartic rank differs")
    erased = range(28) if all_erasures else [21, 27]
    erased_ranks = {slot: rational_rank(rows, slot) for slot in erased}
    require(set(erased_ranks.values()) == {7416}, "coordinate-erased quartic rank differs")
    print(f"Reconstructed {len(forms)} forms with {sum(map(len, forms))} signed entries.")
    print(f"Passed {n_weight} weight identities; reversing the partner signs fails {negative}.")
    print(f"{len(rows)} quartic rows, {entries} nonzero entries, rational rank {rank}.")
    print(f"Rank 7416 after independently erasing each coordinate in {list(erased)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--all-erasures", action="store_true", help="Check all 28 coordinate projections.")
    args = parser.parse_args()
    run(args.repo, args.all_erasures)
