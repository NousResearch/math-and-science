"""Check BD I symbol cohomology on small fibers by exact exterior elimination."""
from functools import reduce
from itertools import combinations
from math import comb, gcd


def monomials(dim, degree):
    return [sum(1 << i for i in subset) for subset in combinations(range(dim), degree)]


def wedge(monomial, form):
    terms = {}
    for word, coefficient in form.items():
        if monomial & word:
            continue
        swaps = sum((monomial >> i).bit_count() for i in range(word.bit_length()) if word & (1 << i))
        terms[monomial | word] = coefficient * (-1) ** swaps
    return terms


def add_column(pivots, col):
    """Fraction-free elimination over Q, keeping only primitive pivot columns."""
    while col:
        lead = max(col)
        if lead not in pivots:
            divisor = reduce(gcd, col.values())
            pivots[lead] = {r: v // divisor for r, v in col.items()}
            return
        pivot = pivots[lead]
        a, b = pivot[lead], col[lead]
        col = {r: a * col.get(r, 0) - b * pivot.get(r, 0) for r in col.keys() | pivot.keys()}
        col = {r: v for r, v in col.items() if v}


def fibers(q, covectors, *, real_basis=False):
    # In the complex coordinate basis x_i, Y_i=i y_i the original real
    # two-form generators have rational coefficients after scaling the trace.
    forms = [{(1 << i) | (1 << (q+i)): 1 for i in range(q)}]
    for i, j in combinations(range(q), 2):
        ij = (1 << i) | (1 << j)
        forms.append({ij: 1, ij << q: 1 if real_basis else -1})
    words = [monomials(2*q, k) for k in range(2*q+1)]
    ideals = []
    for k in range(2*q+1):
        basis = {}
        if k >= 2:
            for word in words[k-2]:
                for form in forms:
                    add_column(basis, wedge(word, form))
        ideals.append(basis)
    dims = [len(ambient)-len(ideal) for ambient, ideal in zip(words, ideals)]
    for label, coefficients in covectors.items():
        xi = {1 << i: n for i, n in enumerate(coefficients) if n}
        ranks = []
        for k in range(2*q):
            augmented = ideals[k+1].copy()
            for word in words[k]:
                add_column(augmented, wedge(word, xi))
            ranks.append(len(augmented)-len(ideals[k+1]))
        yield label, [d-a-b for d, a, b in zip(dims, [0]+ranks, ranks+[0])]


def check():
    # At q=2 the scalar-matrix step can fail. The equal-singular-value
    # covector in the original real basis has a one-dimensional H^1.
    edge = dict(fibers(2, {"boundary": [1, 0, 0, 1]}, real_basis=True))
    if edge["boundary"] != [0, 1, 2, 0, 0]:
        raise ValueError(("q=2 boundary", edge))
    for q in (3, 4, 5):
        e = [1]+[0]*(q-1)
        f = [0,1]+[0]*(q-2)
        dense = list(range(1,q+1))
        covectors = {"real axis": e+[0]*q, "two coordinate rows": e+f,
                     "pure plus": dense+dense, "pure minus": e+[-x for x in e],
                     "both weights": dense+f}
        for label, cohomology in fibers(q, covectors):
            expected = [0]*(2*q+1)
            expected[2] = comb(q+1, 2)-2
            if label.startswith("pure"):
                expected[2] += comb(q-1,2)
                for k in range(3, q+1):
                    expected[k] = comb(q,k)
            if cohomology != expected:
                raise ValueError((q, label, cohomology, expected))
        real = {"rank one": dense+[2*x for x in dense], "equal singular values": e+f,
                "unequal singular values": e+[2*x for x in f]}
        for label, cohomology in fibers(q, real, real_basis=True):
            expected = [0]*(2*q+1)
            expected[2] = comb(q+1, 2)-2
            if cohomology != expected:
                raise ValueError((q, label, cohomology, expected))
        print(f"q={q}: checked five complex and three real fibers through degree {2*q}.")


if __name__ == "__main__":
    check()
