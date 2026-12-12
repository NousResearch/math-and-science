"""Exact order-13 extension. Run beside check_order12.py with Python 3.10+."""
from itertools import combinations
from check_order12 import PAIR, augment, complement, embeds, from_edges, ico_edge, require, vertices


NUM = 26821
DEN = 2500


def spectrally_smaller(missing):
    """Every positive vector satisfying A x < (26821/2500) x certifies the bound."""
    n = len(missing)
    omitted = [list(vertices(row)) for row in missing]
    x = [1] * n
    for _ in range(16):
        total = sum(x)
        y = [total - x[i] - sum(x[j] for j in omitted[i]) for i in range(n)]
        if all(DEN*b < NUM*a for a, b in zip(x, y)):
            return True
        if all(DEN*b >= NUM*a for a, b in zip(x, y)):
            break
        if not all(y):
            break
        x = y
    return False


def without_vertex(graph, v):
    """Delete one possible spare vertex and renumber the remaining vertices."""
    low = (1 << v) - 1
    return tuple((row & low) | ((row >> (v+1)) << v) for i, row in enumerate(graph) if i != v)


def verify():
    require(NUM*NUM - 7*NUM*DEN - 40*DEN*DEN < 0 and NUM*NUM > 114*DEN*DEN,
            "invalid rational separator or edge cutoff")
    ico_complement = complement(from_edges((a,b) for a,b in PAIR if ico_edge(a,b)))
    k5 = from_edges(combinations(range(5),2), 13)
    survivors = [(0,)*13]
    counts = []
    for m in range(15):
        layer = augment(survivors) if m else survivors
        survivors = []
        below = contains_k5 = 0
        for missing in layer:
            if spectrally_smaller(missing):
                below += 1
                continue
            if m >= 10 and embeds(k5, missing):
                contains_k5 += 1
                continue
            order = sorted(range(13), key=lambda v: missing[v].bit_count(), reverse=True)
            require(any(embeds(without_vertex(missing,v),ico_complement) for v in order),
                    f"unresolved complement with {m} edges: {missing}")
            survivors.append(missing)
        counts.append((m,len(layer),below,contains_k5,len(survivors)))
    expected_examined = [1, 1, 2, 5, 11, 26, 68, 176, 492, 1446, 3051, 285, 52, 14, 2]
    expected_survivors = [1, 1, 2, 5, 11, 26, 68, 176, 492, 766, 55, 15, 4, 1, 2]
    require([r[1] for r in counts] == expected_examined, "examined class counts changed")
    require([r[4] for r in counts] == expected_survivors, "embedding class counts changed")
    require(sum(r[3] for r in counts) == 1 and counts[10][3] == 1, "winning class count changed")
    return counts


if __name__ == "__main__":
    print("missing edges | examined | below separator | missing K5 | embedding found")
    for row in verify():
        print(*row)
