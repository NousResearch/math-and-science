"""Verify the quartic identities and both span inclusions by exact integers."""

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
from prepare import source, BASE


def check(condition, message):
    if not condition:
        raise ValueError(message)


def two_forms(repo):
    text = source(repo, "SplitPairRows")
    rows = ast.literal_eval(
        text.split("def pairData : Array (List ℤ) := #")[1]
        .split("def decodePair")[0]
        .strip()
    )
    forms = []
    for signed in rows:
        g = {}
        for value in signed:
            v = abs(value) - 1
            a, b = (v % 2048) // 64, v % 64
            check(0 <= a < b < 28 and (a, b) not in g, "invalid frozen pair")
            g[a, b] = (1 if value > 0 else -1) * (v // 2048 + 1)
        forms.append(g)
    check(len(forms) == 24, "generator count")
    return forms


def reference(i, j, form):
    result = {}
    for (a, b), coef in form.items():
        indices = [i, j, a, b]
        if len(set(indices)) != 4:
            continue
        sign = (-1) ** sum(
            x > y for t, x in enumerate(indices) for y in indices[t + 1 :]
        )
        digits = sorted(indices)
        key = (int(21 in digits) + 2 * int(27 in digits)) << 20
        key += sum(z << (5 * (3 - n)) for n, z in enumerate(digits))
        check(key not in result, "nonunique fixed two-form contribution")
        result[key] = sign * coef
    return result


def decode(num, cap):
    row = {}
    while num:
        num, d = divmod(num, 1 << 34)
        idx, z = divmod(d, 4096)
        coef = (-1 if z % 2 else 1) * (z // 2)
        check(
            coef and idx not in row and (not row or idx > next(reversed(row))),
            "invalid packed row",
        )
        row[idx] = coef
    check(len(row) <= cap, "decoder fuel exhausted")
    return row


def digits(key):
    a = key % (1 << 20)
    return [(a >> shift) & 31 for shift in (15, 10, 5, 0)]


def read_tables(path):
    with path.open() as f:
        out = []
        for block, length in enumerate([8036, 8036, 9072, 9072, 8036]):
            check(f.readline().strip() == f"table {block} {length}", "table header")
            out.append([int(f.readline()) for _ in range(length)])
        check(f.readline() == "", "unexpected trailing data")
    return out


def verify(repo, tables):
    piv, encoded, den, factors, owners = tables
    b = [decode(x, 192) for x in encoded]
    links = [decode(x, 112) for x in factors]
    check(all(x < y for x, y in zip(piv, piv[1:])), "unsorted pivots")
    check(len(set(owners)) == 8036, "duplicate owner")
    hist = Counter()
    for j, (p, row) in enumerate(zip(piv, b)):
        check(row and min(row) == p and row[p], "bad echelon pivot")
        for key in row:
            v = digits(key)
            check(0 <= v[0] < v[1] < v[2] < v[3] < 28, "invalid exterior coordinate")
            check(key >> 20 == int(21 in v) + 2 * int(27 in v), "wrong filtration")
        d = digits(p)
        check(
            (21 in d) == (6820 <= j < 7416 or j >= 8012),
            "coordinate 21 pivot condition",
        )
        check((27 in d) == (j >= 7416), "coordinate 27 pivot condition")
        hist[p >> 20] += 1
        owner = owners[j]
        check(0 <= owner < 9072, "owner out of range")
        f = links[owner]
        check(f and max(f) == j and f[j], "missing nonzero triangular owner")
    forms = two_forms(repo)
    raw_nonzero = 0
    first_owners = [None] * 8036
    # Order is triangular pair index j*(j-1)/2+i, then the form index.
    for j in range(28):
        for i in range(j):
            for g, form in enumerate(forms):
                n = (j * (j - 1) // 2 + i) * 24 + g
                check(den[n] > 0, "nonpositive denominator")
                raw = reference(i, j, form)
                raw_nonzero += len(raw)
                lhs = {k: den[n] * z for k, z in raw.items()}
                rhs = Counter()
                for col, coef in links[n].items():
                    check(0 <= col < 8036, "basis index out of range")
                    for k, z in b[col].items():
                        rhs[k] += coef * z
                check(
                    lhs == {k: z for k, z in rhs.items() if z},
                    f"row identity failed at {n}",
                )
                if links[n]:
                    last = max(links[n])
                    if first_owners[last] is None:
                        first_owners[last] = n
    check(first_owners == owners, "owner lookup differs from first valid row")
    return {
        "row_identities": len(links),
        "basis_rows": len(b),
        "owner_witnesses": len(owners),
        "raw_nonzero_terms": raw_nonzero,
        "basis_nonzero_terms": sum(map(len, b)),
        "factor_nonzero_terms": sum(map(len, links)),
        "max_basis_length": max(map(len, b)),
        "max_factor_length": max(map(len, links)),
        "max_multiplier": max(den),
        "pivot_blocks": [hist[i] for i in range(4)],
        "coordinate_21_pivots": hist[1] + hist[3],
        "coordinate_27_pivots": hist[2] + hist[3],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("tables", type=Path)
    args = p.parse_args()
    result = verify(args.repo, read_tables(args.tables))
    result.update(
        source_commit=BASE,
        tables_sha256=hashlib.sha256(args.tables.read_bytes()).hexdigest(),
    )
    print(json.dumps(result, indent=2))
