"""Exact fixed-signature minimum for the six-variable GF(4) target (requires NumPy)."""
import ast
from collections import Counter
from pathlib import Path
import re

import numpy as np

PROJECT = Path(__file__).resolve().parents[1]
CHALLENGE = PROJECT / "lean/pdc-dual-parametric-gf2k/Challenge.lean"
ARCHIVE = PROJECT / "benchmarks/atq/multiplication_finite_fields_no_gadgets.npz"


def require(value, message):
    if not value:
        raise ValueError(message)


def evaluations(m, monomial):
    # Little-endian bit x-1 records the value at each nonzero point x.
    return sum(1 << (x - 1) for x in range(1, 1 << m) if x & monomial == monomial)


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def signature(subset, checks):
    return tuple((subset & row).bit_count() % 2 for row in checks)


def histogram(start, generators):
    counts = Counter()
    representatives = {}
    candidate = start
    for step in range(1 << len(generators)):
        if step:
            # Successive reflected Gray words differ at the trailing set bit of step.
            candidate ^= generators[(step & -step).bit_length() - 1]
        weight = candidate.bit_count()
        counts[weight] += 1
        if candidate != start:
            representatives.setdefault(weight, candidate)
    return counts, representatives


def main():
    match = re.search(r"def gf2p2_target\s*:\s*List Nat\s*:=\s*(\[[^\]]*\])", CHALLENGE.read_text())
    require(match, "Cannot find the frozen target")
    columns = ast.literal_eval(match.group(1))
    require(len(set(columns)) == len(columns) == 17 and all(1 <= c < 64 for c in columns),
            "Expected the released 17 distinct nonzero six-bit columns")
    target = sum(1 << (c - 1) for c in columns)
    checks = [evaluations(6, m) for m in range(1, 64) if m.bit_count() <= 3]
    generators = [evaluations(6, m) for m in range(64) if m.bit_count() <= 2]
    hypothesis = signature(target, checks)
    require(binary_rank(checks) == 41 and binary_rank(generators) == 22,
            "Signature rank or kernel dimension disagrees")
    require(all(not any(signature(g, checks)) for g in generators), "Generator changes signature")
    require(all((g & target).bit_count() % 2 == 0 for g in generators[1:]),
            "Target has a nonzero linear or quadratic moment")
    require(all(g.bit_count() % 4 == 0 for g in generators[1:]) and
            all((g & h).bit_count() % 2 == 0
                for i, g in enumerate(generators[1:], 1) for h in generators[1:i]),
            "Nonconstant generators must span a doubly even code")
    with np.load(ARCHIVE, allow_pickle=False) as data:
        matrices = data["gf_2pow2_mult_comp2"]
        require(matrices.dtype == np.bool_ and matrices.shape == (9, 17, 6), "Unexpected ATQ array")
        for matrix in matrices:
            subset = 0
            for row in matrix:
                mask = sum(int(bit) << i for i, bit in enumerate(row))
                if mask:
                    subset ^= 1 << (mask - 1)
            require(signature(subset, checks) == hypothesis, "ATQ target signature disagrees")

    counts, witnesses = histogram(target, generators)
    require(sum(counts.values()) == 2**22 and all(w % 4 in (1, 2) for w in counts),
            "Enumeration size or weight congruence disagrees")
    require(min(counts) == 17 and counts[17] == 1008, "Minimum weight or multiplicity disagrees")
    witness = witnesses[17]
    require(signature(witness, checks) == hypothesis, "Alternative witness has incorrect signature")
    print(f"Enumerated {sum(counts.values()):,} reduced lists; minimum 17 ({counts[17]:,} subsets).")
    print("A different optimal list:", [x for x in range(1, 64) if witness >> (x-1) & 1])


if __name__ == "__main__":
    main()
