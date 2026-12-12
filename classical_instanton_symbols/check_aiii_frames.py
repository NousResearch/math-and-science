"""Independent exact finite checks of the A III rank-one frame construction."""

from math import comb, gcd
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def symplectic(a, b):
    return dot(a[::2], b[1::2]) - dot(a[1::2], b[::2])


def wedge_left(volume, i):
    bit = 1 << i
    return {
        mask | bit: -c if (mask & (bit-1)).bit_count() % 2 else c
        for mask, c in volume.items() if not mask & bit
    }


def accumulate(target, source, factor):
    for mask, c in source.items():
        target[mask] = target.get(mask, 0) + factor*c
        if target[mask] == 0:
            del target[mask]


def lagrangian_frame(n, rng):
    matrix = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            matrix[i][j] = matrix[j][i] = rng.randrange(-5, 6)
    frame = []
    for i in range(n):
        v = [z for j in range(n) for z in (int(i == j), matrix[i][j])]
        for previous in frame:
            norm, cross = dot(previous, previous), dot(v, previous)
            v = [norm*x-cross*y for x, y in zip(v, previous)]
            divisor = gcd(*v)
            v = [x//divisor for x in v]
        if not any(v) or any(dot(v, w) or symplectic(v, w) for w in frame):
            raise ValueError("Hermitian frame verification failed")
        frame.append(v)
    return frame


def volume_of(frame):
    volume = {0: 1}
    for v in reversed(frame):
        extended = {}
        for i, a in enumerate(v):
            if a:
                accumulate(extended, wedge_left(volume, i), a)
        volume = extended
    # Primitive integral representative of this Lagrangian volume.
    divisor = gcd(*volume.values())
    return {row: a//divisor for row, a in volume.items()}


def add_modular_column(column, pivots, prime):
    column = {k: a % prime for k, a in column.items() if a % prime}
    while column:
        lead = max(column)
        if lead not in pivots:
            inv = pow(column[lead], -1, prime)
            pivots[lead] = {k: a*inv % prime for k, a in column.items()}
            return
        factor = column[lead]
        for k, b in pivots[lead].items():
            value = (column.get(k, 0)-factor*b) % prime
            if value:
                column[k] = value
            else:
                column.pop(k, None)


def check(p):
    n = p-1
    right = [[1]*p] + [[1]*j+[-j]+[0]*(p-j-1) for j in range(1, p)]
    for i, d in enumerate(right):
        if d[0] != 1 or any(dot(d, e) for e in right[:i]):
            raise ValueError("Right factors are invalid")
    target = comb(2*p, p)//(p+1)
    pivots = {}
    rng = Random(1907+p)
    for count in range(1, 3*target+11):
        volume = volume_of(lagrangian_frame(n, rng))
        cycle = {}
        for i in range(n):
            accumulate(cycle, wedge_left(wedge_left(volume, 2*i+1), 2*i), 1)
        if cycle:
            raise ValueError("Column-generator cycle identity failed")
        add_modular_column(volume, pivots, 1009)
        if len(pivots) == target:
            print(f"p={p}, {count} integer frames, rank >= {target}")
            return
    raise ValueError((p, len(pivots), target))


if __name__ == "__main__":
    for p in range(1, 7):
        check(p)
