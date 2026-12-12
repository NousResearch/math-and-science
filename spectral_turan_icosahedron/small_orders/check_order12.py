"""Exact order-12 spectral Turán certificate. Run with Python 3.10+."""
from collections import defaultdict
from itertools import combinations

N = 12
PAIR = list(combinations(range(N), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add_edge(graph, a, b):
    rows = list(graph)
    rows[a] |= 1 << b
    rows[b] |= 1 << a
    return tuple(rows)


def complement(graph):
    full = (1 << len(graph)) - 1
    return tuple(full ^ (1 << i) ^ row for i, row in enumerate(graph))


def ico_edge(u, v):
    """The five clauses of the released icosaAdj, for u < v."""
    return (u == 0 and 1 <= v <= 5
            or 1 <= u < v <= 5 and v - u in (1, 4)
            or 6 <= u <= 10 and v == 11
            or 6 <= u < v <= 10 and v - u in (1, 4)
            or 1 <= u <= 5 and 6 <= v <= 10 and v in (u + 5, u % 5 + 6))


def from_edges(edges, n=N):
    rows = (0,) * n
    for i, j in edges:
        rows = add_edge(rows, i, j)
    return rows


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def embeds(pattern, host, equal=False):
    """Find an injection of the nonisolated pattern preserving all edges.

    Its extension to all 12 vertices is automatic. For two graphs on 12
    vertices with the same number of edges a spanning embedding is an
    isomorphism. Degree equality there is a necessary pruning condition.
    """
    pdeg = [r.bit_count() for r in pattern]
    hdeg = [r.bit_count() for r in host]
    active = [i for i, degree in enumerate(pdeg) if degree]
    options = [sum(1 << j for j in range(len(host))
                   if (hdeg[j] == d if equal else hdeg[j] >= d)) for d in pdeg]

    def search(todo, used, choices):
        if not todo:
            return True
        i = min(todo, key=lambda i: ((choices[i] & ~used).bit_count(), -pdeg[i]))
        rest = [v for v in todo if v != i]
        for j in vertices(choices[i] & ~used):
            updated = choices.copy()
            for k in rest:
                if pattern[i] & (1 << k):
                    updated[k] &= host[j]
            if search(rest, used | (1 << j), updated):
                return True
        return False

    return search(active, 0, options)


def invariant(graph):
    degrees = [r.bit_count() for r in graph]
    return tuple(sorted((degrees[i], tuple(sorted(degrees[j] for j in vertices(row))))
                        for i, row in enumerate(graph)))


def augment(previous):
    if not previous:
        return []
    buckets = defaultdict(list)
    pairs = list(combinations(range(len(previous[0])), 2))
    for graph in previous:
        for a, b in pairs:
            if graph[a] & (1 << b):
                continue
            new = add_edge(graph, a, b)
            bucket = buckets[invariant(new)]
            if not any(embeds(new, old, equal=True) for old in bucket):
                bucket.append(new)
    return [g for bucket in buckets.values() for g in bucket]


def spectral_blockers():
    """Three inclusion-minimal missing-edge patterns besides K4.

    Each coordinate of its displayed vector is on one of three vertex orbits.
    Check the rational spectral upper bound against the full adjacency matrix.
    """
    star = [(0, i) for i in range(1, 8)]
    book = [(0, 1)] + [(i, j) for i in range(2) for j in range(2, 5)]
    wheel = [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4), (1, 4)]
    data = [(star, [18509] + [45269]*7 + [46929]*4),
            (book, [36349]*2 + [45269]*3 + [51789]*7),
            (wheel, [40809] + [45269]*4 + [57049]*7)]
    blockers = []
    for edges, vector in data:
        blocker = from_edges(edges)
        host = complement(blocker)
        require(all(x > 0 for x in vector), "a comparison vector must be positive")
        for x, row in zip(vector, host):
            require(20 * sum(vector[j] for j in vertices(row)) < 203*x,
                    "rational spectral upper bound failed")
        blockers.append(blocker)
    return blockers


def verify():
    ico = from_edges((a, b) for a, b in PAIR if ico_edge(a, b))
    ico_complement = complement(ico)
    k4 = from_edges(combinations(range(4), 2))
    require(all(row.bit_count() == 5 for row in ico), "malformed frozen graph")
    require(not embeds(k4, ico_complement), "target has independent set of four")
    others = spectral_blockers()
    require(all(not embeds(b, ico_complement) for b in others), "false forbidden pattern")
    layer = [(0,) * N]
    counts = []
    for m in range(9):
        if m:
            layer = augment(layer)
        unrestricted = strict_subgraphs = separated = 0
        for missing in layer:
            if embeds(missing, ico_complement):
                continue
            if embeds(k4, missing):
                if m == 6:
                    unrestricted += 1
                else:
                    strict_subgraphs += 1
            else:
                require(any(embeds(b, missing) for b in others), f"unresolved complement: {missing}")
                separated += 1
        counts.append((m, len(layer), unrestricted, strict_subgraphs, separated))
    expected = [(0,1,0,0,0), (1,1,0,0,0), (2,2,0,0,0), (3,5,0,0,0),
                (4,11,0,0,0), (5,26,0,0,0), (6,68,1,0,0),
                (7,175,0,2,2), (8,485,0,7,8)]
    require(counts == expected, "class or disposition counts changed")
    return counts


if __name__ == "__main__":
    print("missing edges | classes | exact winner | proper subgraphs of winner | below 203/20")
    for row in verify():
        print(*row)
