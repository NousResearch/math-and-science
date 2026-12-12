"""Check complex symbol dimensions over Q using the manuscript's original quadrics."""

from itertools import combinations
from math import comb, gcd


def exterior_basis(n, degree):
    if degree < 0:
        return []
    return [sum(1 << i for i in indices) for indices in combinations(range(n), degree)]


def wedge(terms, mask):
    """Left multiply a basis wedge by a sparse one- or two-form."""
    result = {}
    for indices, coefficient in terms:
        slot = mask
        for i in reversed(indices):
            bit = 1 << i
            if slot & bit:
                break
            if (slot & (bit - 1)).bit_count() % 2:
                coefficient = -coefficient
            slot |= bit
        else:
            result[slot] = result.get(slot, 0) + coefficient
    return {row: value for row, value in result.items() if value}


def add_column(pivots, column):
    """Fraction-free column elimination; dictionary keys are exterior monomials."""
    while column:
        lead = max(column)
        if lead not in pivots:
            divisor = gcd(*column.values())
            pivots[lead] = {r: a // divisor for r, a in column.items()}
            return
        pivot = pivots[lead]
        a, b = column[lead], pivot[lead]
        common = gcd(a, b)
        a, b = a // common, b // common
        reduced = {}
        for row in column.keys() | pivot.keys():
            value = b * column.get(row, 0) - a * pivot.get(row, 0)
            if value:
                reduced[row] = value
        column = reduced


def quadrics(q):
    n = 2 * q
    for i in range(n):
        for j in range(i, n):
            yield [((i, n + j), 1), ((j, n + i), 1)]
    pairs = list(range(0, n, 2))
    yield [((i, i + 1), 1) for i in pairs]
    yield [((n + i, n + i + 1), 1) for i in pairs]
    yield [((i, n + i + 1), 1) for i in pairs] + [
        ((i + 1, n + i), -1) for i in pairs
    ]


def directions(q):
    n = 2 * q
    yield "zero control", [], 0
    yield "rank one", [(0, 1)], 1
    yield "mixed rank one", [(0, 1), (1, -2), (n, 3), (n + 1, -6)], 1
    yield "symplectic rank two", [(0, 1), (n + 1, 1)], 2
    if q > 1:
        yield "isotropic rank two", [(0, 1), (n + 2, 1)], 2


def binomial(n, k):
    return 0 if k < 0 else comb(n, k)


def expected(q, rank):
    p = [binomial(2*q, k) - binomial(2*q, k-2) for k in range(q+1)]
    if rank == 0:
        return [(k+1)*dim for k, dim in enumerate(p)]
    if rank == 2:
        return [0]*q + [(q+2)*comb(2*q, q)//(q+1)]
    incoming = [binomial(2*q, k-1) - binomial(2*q, k-2) for k in range(q+1)]
    return incoming[:q] + [(q+1)*p[q] - q*incoming[q]]


def check(q):
    cases = list(directions(q))
    dimensions = []
    incoming = {name: [] for name, _, _ in cases}
    for k in range(q + 2):
        ideal = {}
        for generator in quadrics(q):
            for monomial in exterior_basis(4*q, k-2):
                add_column(ideal, wedge(generator, monomial))
        dimensions.append(comb(4*q, k) - len(ideal))
        for name, terms, _ in cases:
            span = ideal.copy()
            for monomial in exterior_basis(4*q, k-1):
                add_column(span, wedge([((i,), a) for i, a in terms], monomial))
            incoming[name].append(len(span) - len(ideal))
    if dimensions[-1]:
        raise ValueError(f"Expected quotient collapse in degree {q+1}")
    for name, _, rank in cases:
        ranks = incoming[name]
        observed = [dimensions[k] - ranks[k] - ranks[k+1] for k in range(q+1)]
        if observed != expected(q, rank):
            raise ValueError((q, name, observed, expected(q, rank)))
        print(f"q={q}  {name:20s}  {observed}")


if __name__ == "__main__":
    for q in range(1, 5):
        check(q)
