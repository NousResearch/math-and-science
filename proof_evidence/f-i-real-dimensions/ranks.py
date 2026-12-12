"""Exact-rational exterior ranks for the pulled-back F I matrices, using only integers."""

from itertools import combinations
from math import comb, gcd


def require(test, message):
    if not test:
        raise ValueError(message)


def read_entries(data):
    matrices = [{} for _ in range(24)]
    for line in data.splitlines():
        g, i, j, value = map(int, line.split())
        require(0 <= g < 24 and 0 <= i < 28 and 0 <= j < 28, "bad matrix index")
        require(value and (i,j) not in matrices[g], "zero or duplicate entry")
        matrices[g][i,j] = value
    return matrices


def scale2(i):
    return 1 if i % 14 < 8 else 2


def product(a, b, metric):
    # Returns 2 A G^{-1} B using only integers.
    out = {}
    for (i,j), v in a.items():
        for (k,h), w in b.items():
            if j == k:
                out[i,h] = out.get((i,h), 0) + v * (2 // metric[j]) * w
    return {k:v for k,v in out.items() if v}


def scaled(a, c):
    return {k:v*c for k,v in a.items()}


def check_conventions(matrices, metric):
    for a in matrices:
        require(all(v == -a.get((j,i), 0) for (i,j),v in a.items()),
                "literal matrix is not skew")
    ident = {(i,i):d for i,d in enumerate(metric)}
    for q in matrices[21:]:
        require(product(q,q,metric) == scaled(ident, -2),
                "quaternion square is inconsistent with the metric")
        for a in matrices[:21]:
            require(product(a,q,metric) == product(q,a,metric),
                    "the two isotropy summands do not commute")
    for i,j,k in ((21,22,23), (22,23,21), (23,21,22)):
        require(product(matrices[i],matrices[j],metric) == scaled(matrices[k],2),
                "quaternion orientation differs")
    norms = []
    for g,a in enumerate(matrices):
        for h,b in enumerate(matrices[:g+1]):
            # Four times the original Euclidean inner product on two-forms.
            gram4 = sum((4 // (metric[i]*metric[j])) * v * b.get((i,j),0)
                        for (i,j),v in a.items() if i < j)
            if g == h:
                require(gram4 > 0 and gram4 % 4 == 0, "unexpected squared norm")
                norms.append(gram4 // 4)
            else:
                require(gram4 == 0, "off-diagonal Gram matrix entry")
    return norms


def insert(basis, row):
    """Integer elimination, preserving the row span over Q and R."""
    while row:
        p = min(row)
        pivot = basis.get(p)
        if pivot is None:
            basis[p] = row
            return
        common = gcd(pivot[p], row[p])
        a, b = pivot[p] // common, row[p] // common
        row = {k:v*a for k,v in row.items()}
        for k,v in pivot.items():
            row[k] = row.get(k,0) - b*v
        row = {k:v for k,v in row.items() if v}
        divisor = gcd(*row.values()) if row else 1
        if divisor > 1:
            row = {k:v//divisor for k,v in row.items()}


def wedge(eta, form):
    """Exterior product by a covector on the left, with increasing index order."""
    out = {}
    for i,v in eta.items():
        bit = 1 << i
        for mask,w in form.items():
            if not mask & bit:
                sign = -1 if ((bit-1) & mask).bit_count() % 2 else 1
                k = bit | mask
                out[k] = out.get(k,0) + sign*v*w
    return {k:v for k,v in out.items() if v}


def quotient_increment(basis, eta, k):
    new = dict(basis)
    for indices in combinations(range(28), k):
        mask = sum(1 << i for i in indices)
        insert(new, wedge(eta, {mask:1}))
    return len(new)-len(basis)


def restricted_rank(forms, p):
    """For a coordinate covector, projecting mod e_p deletes rows with that index."""
    basis = {}
    for form in forms:
        insert(basis, {m:v for m,v in form.items() if not m & (1 << p)})
    return len(basis)


def exterior_spans(matrices):
    forms, full_wedges, b2, b3 = [], [], {}, {}
    dimensions = {}
    for g,a in enumerate(matrices):
        f = {(1<<i)|(1<<j):v for (i,j),v in a.items() if i<j}
        insert(b2, f)
        forms.append(f)
        for i in range(28):
            w = wedge({i:1}, f)
            full_wedges.append(w)
            insert(b3, w)
        if g==20:
            dimensions.update(sp3Subspace=len(b2), W3_sp3=len(b3))
    dimensions.update(sp3sp1Subspace=len(b2), Q2=comb(28,2)-len(b2),
                      W3=len(b3), Q3=comb(28,3)-len(b3))
    return dimensions, forms, full_wedges, b2, b3


def compute(matrices):
    norms = check_conventions(matrices, [scale2(i) for i in range(28)])
    dimensions, forms, full_wedges, b2, b3 = exterior_spans(matrices)
    require(dimensions == dict(sp3Subspace=21, W3_sp3=588, sp3sp1Subspace=24,
                               Q2=354, W3=644, Q3=2632), "six dimensions differ")

    selected = [{i:1} for i in range(28)]
    selected.extend([{0:1,1:1}, {0:2,14:-3}, {8:1,22:1}, {0:1,8:1,14:1,22:-1},
                     {1:2,6:-1,9:3,15:1,21:-2,25:1}])
    def endpoint(eta):
        return [int(any(eta.values())), quotient_increment(b2,eta,1),
                quotient_increment(b3,eta,2)]
    sparse_samples = selected[28:]
    selected.extend([{i:1 for i in range(28)},
                     {i:i%5-2 for i in range(28) if i%5!=2}])
    ranks = [endpoint(eta) for eta in selected]
    require(all(r == [1,27,327] for r in ranks), "nonzero sample ranks differ")
    for p in range(28):
        restricted = [restricted_rank(forms,p), restricted_rank(full_wedges,p)]
        require(restricted == [24,620], "independent coordinate restriction ranks differ")
        require(ranks[p][1:] == [27+restricted[0]-len(b2),
                                  comb(27,2)+restricted[1]-len(b3)],
                "coordinate quotient rank check differs")
    zero = endpoint({})
    require(zero == [0,0,0], "zero covector check differs")
    return {"dimensions":dimensions, "weighted_squared_norms_in_generator_order":norms,
            "nonzero_matrix_entries":[len(a) for a in matrices],
            "coordinate_covectors":28, "mixed_sparse_covectors_in_scaled_coordinates":sparse_samples,
            "mixed_dense_covector_formulas":["1", "(i mod 5) - 2"],
            "number_of_nonzero_samples":len(selected),
            "ranks_at_every_selected_nonzero_covector":ranks[0],
            "coordinate_quotient_W2_W3_ranks":[24,620], "zero_covector_ranks":zero}
