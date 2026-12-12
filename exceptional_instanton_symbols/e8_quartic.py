"""Compute both E VIII quartic ideal ranks by exact integer elimination (Python 3.9+)."""
from collections import Counter, defaultdict
from functools import reduce
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd
from operator import mul
import argparse

from e8_dimensions import PROJECT, SOURCE_HASHES, complement_sign, fermion, require, two_form

MASKS = [m for m in range(256) if bin(m).count('1') % 2 == 0]
PAIRS = list(combinations(range(8), 2))
EXTRA_HASHES = {
    'src/Lemmas/SplitModel.lean': '5cbc2e280bb39e9e21b143ec9e9c8e0bf6e9e5b4632aff3442654f0e7956a65e',
    'src/Lemmas/QuarticEntry.lean': '6d46f9b3225591423b461cca67b931bfdd8acb8659778716a5807fb501fab673',
}


def split_form(g):
    """Coordinates of B rho(X) in the even-mask order, with the complete skew check."""
    entries = {}
    for b in MASKS:
        if g < 8:
            t, value = b, (1 if b & (1 << g) else -1)
        else:
            pair, kind = divmod(g - 8, 4)
            i, j = PAIRS[pair]
            if kind == 1:
                i, j = j, i
            right = fermion(kind == 2, j, b)
            if right is None:
                continue
            s, mid = right
            left = fermion(kind != 3, i, mid)
            if left is None:
                continue
            u, t = left
            value = s * u
        a = t ^ 255
        entries[a, b] = complement_sign(a) * value
    require(all(entries.get((b, a)) == -v for (a, b), v in entries.items()),
            f'Expected alternating split generator {g}')
    return {(a, b): v for (a, b), v in entries.items() if a < b}


def make_forms():
    """Return the 120 alternating split forms on ordered numeric even-mask pairs."""
    return [split_form(g) for g in range(120)]


def basis_changes(forms):
    """Check Pᵀ K_g P = 2H_g and the signed coordinate permutations of the split forms."""
    pulls = {}
    for j, c in enumerate(m for m in MASKS if m < 128):
        # Triples encode real-coordinate index, integer coefficient, exponent of i.
        pulls[c] = [(j, 1, 0), (j + 64, 1, 1)]
        s = complement_sign(c)
        pulls[c ^ 255] = [(j, s, 0), (j + 64, -s, 1)]
    for g in range(120):
        if g < 8:
            components = [(g, 1, 1)]
        else:
            kind = (g - 8) % 4
            first = g - (kind % 2)
            second_sign = 1 if kind in (1, 2) else -1
            components = [(first, 1, kind % 2), (first + 1, second_sign, kind % 2)]
        real, imag = Counter(), Counter()
        for h, factor, phase in components:
            for (a, b), v in forms[h].items():
                for j, u, p in pulls[a]:
                    for k, w, q in pulls[b]:
                        if j == k:
                            continue
                        sign = 1 if j < k else -1
                        power = p + q + phase
                        dest = imag if power % 2 else real
                        dest[min(j,k), max(j,k)] += sign * factor * u * w * v * (-1)**(power // 2)
        expected = {k: 2*v for k, v in two_form(g).items()}
        require(not any(imag.values()) and {k: v for k, v in real.items() if v} == expected,
                f'Compact/split pullback mismatch at generator {g}')

    signed = {frozenset((k, s*v) for k, v in h.items()) for h in forms for s in (-1, 1)}
    axis_orbit = {0}
    for j in range(7):
        axis_orbit.update(m ^ (3 << j) for m in tuple(axis_orbit))
        for toggle in (False, True):
            def action(m):
                bits = (m >> j) & 3
                if toggle:
                    return m ^ (3 << j), 1
                target = m ^ (3 << j) if bits in (1, 2) else m
                return target, (-1 if bits == 3 else 1)
            for h in forms:
                moved = {}
                for (a, b), v in h.items():
                    i, s = action(a)
                    k, t = action(b)
                    moved[min(i,k), max(i,k)] = s*t*v*(1 if i < k else -1)
                require(frozenset(moved.items()) in signed, f'Failed split symmetry at {j}')
    require(axis_orbit == set(MASKS), 'Even XOR transformations miss split axes')


def encode(bits):
    # Base eight addition has no carries for sums of up to four incidence vectors.
    return sum(x << (3*j) for j, x in enumerate(bits))


def representative_columns(forms):
    weight = {m: encode((m >> i) & 1 for i in range(8)) for m in MASKS}
    formweights = []
    for h in forms:
        mass = {weight[a] + weight[b] for a, b in h}
        require(len(mass) == 1, 'Generator mixes torus weights')
        formweights.append(mass.pop())
    orbits = {encode(t): t for t in combinations_with_replacement(range(5), 8)}
    columns = {w: [] for w in orbits}
    counts = Counter()
    for a, b in combinations(MASKS, 2):
        for g, w in enumerate(formweights):
            total = weight[a] + weight[b] + w
            counts[total] += 1
            block = columns.get(total)
            if block is not None:
                block.append((a, b, g))
    for w, count in counts.items():
        sorted_weight = encode(sorted((w >> (3*j)) & 7 for j in range(8)))
        require(count == len(columns[sorted_weight]), 'Orbit representative column count differs')
    return orbits, columns


def matrix_rows(columns, forms):
    kept, erased = defaultdict(dict), defaultdict(dict)
    for j, (a, b, g) in enumerate(columns):
        for (c, d), v in forms[g].items():
            if c in (a,b) or d in (a,b):
                continue
            row = tuple(sorted((a,b,c,d)))
            target = erased if row[0] == 0 else kept
            inversions = (a > c) + (a > d) + (b > c) + (b > d)
            target[row][j] = (-1)**inversions * v
    return kept.values(), erased.values()


def extend_basis(rows, pivots):
    """Exact sparse Gaussian elimination over Q with primitive integer rows."""
    for row in sorted(rows, key=len):
        while row:
            col = min(row)
            if col not in pivots:
                pivots[col] = row if row[col] > 0 else {j: -v for j, v in row.items()}
                break
            ref = pivots[col]
            a, b = ref[col], row[col]
            common = gcd(a, b)
            a, b = a // common, b // common
            if a != 1:
                row = {j: a*v for j, v in row.items()}
            for j, v in ref.items():
                x = row.get(j, 0) - b*v
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
            if row:
                common = abs(reduce(gcd, row.values()))
                if common > 1:
                    row = {j: v // common for j, v in row.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--blocks', action='store_true', help='print every supported representative')
    args = parser.parse_args()
    for name, expected in {**SOURCE_HASHES, **EXTRA_HASHES}.items():
        require(sha256((PROJECT / name).read_bytes()).hexdigest() == expected, f'Source drift in {name}')
    forms = make_forms()
    basis_changes(forms)
    orbits, columns = representative_columns(forms)
    full = deleted = covered = supported = 0
    for w, t in orbits.items():
        if not columns[w]:
            continue
        multiplicity = factorial(8) // reduce(mul, (factorial(n) for n in Counter(t).values()), 1)
        kept, erased = matrix_rows(columns[w], forms)
        pivots = {}
        extend_basis(kept, pivots)
        r = len(pivots)
        extend_basis(erased, pivots)
        R = len(pivots)
        supported += 1
        covered += multiplicity * len(columns[w])
        full += multiplicity * R
        deleted += multiplicity * r
        if args.blocks:
            print(''.join(map(str,t)), multiplicity, R, r)
    require(covered == 120 * comb(128, 2), 'Weight representatives miss source columns')
    require((full, deleted) == (951956, 936844), 'Quartic ranks differ from the published table')
    print(f'Weight representatives with columns: {supported}/{len(orbits)}; source columns: {covered}')
    print(f'Full quartic ideal: {full}; deleted quartic ideal: {deleted}; loss: {full-deleted}')
    print(f'Split-axis d3 rank: {comb(127, 3) - (full-deleted)}')


if __name__ == '__main__':
    main()
