"""Check the real dimensions and symbol ranks of the frozen E VIII model with Python 3.9+."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "lean" / "e8-so16-instanton-elliptic-complex"
SOURCE_HASHES = {
    "Challenge.lean": "c7b63051046768debe398e7a4084bf6db4ce07a5b01abb081b33d1a68301e261",
    "src/Lemmas/Model.lean": "60669956d256c8097ba081aaeda1d10099e13e49965a53e6e6dae732d4382802",
}
MASKS = [m for m in range(128) if bin(m).count("1") % 2 == 0]
PAIRS = list(combinations(range(8), 2))
PRIME = 1009

def require(condition, message):
    if not condition:
        raise ValueError(message)

def fermion(create, k, m):
    """Return the Jordan–Wigner sign and resulting occupation mask."""
    if bool(m & (1 << k)) == create:
        return None
    sign = (-1) ** bin(m & ((1 << k) - 1)).count("1")
    return sign, m ^ (1 << k)

def fock_column(g, source):
    """Nonzero entries of a column of so16FockEntry as integer (real, imag) pairs."""
    if g < 8:
        return {source: (0, 1 if source & (1 << g) else -1)}
    pair, kind = divmod(g - 8, 4)
    a, b = PAIRS[pair]
    if kind < 2:
        terms = [(True, a, False, b, 1), (True, b, False, a, -1 if kind == 0 else 1)]
    else:
        terms = [(True, a, True, b, 1), (False, a, False, b, 1 if kind == 2 else -1)]
    coefficient = Counter()
    for create1, site1, create2, site2, factor in terms:
        right = fermion(create2, site2, source)
        if right is None:
            continue
        sign2, middle = right
        left = fermion(create1, site1, middle)
        if left is not None:
            sign1, target = left
            coefficient[target] += factor * sign1 * sign2
    return {m: ((0, x) if kind % 2 else (x, 0)) for m, x in coefficient.items() if x}

def complement_sign(m):
    occupied = [i for i in range(8) if m & (1 << i)]
    inversions = sum(1 for i in occupied for j in range(i) if not m & (1 << j))
    return (-1) ** (inversions + len(occupied) // 2)

def two_form(g):
    matrix = {}
    for c, mc in enumerate(MASKS):
        direct = fock_column(g, mc)
        complement = fock_column(g, mc ^ 255)
        sign = complement_sign(mc)
        for r, mr in enumerate(MASKS):
            u, v = direct.get(mr, (0, 0))
            x, y = complement.get(mr, (0, 0))
            for i, j, value in [(r, c, u + sign*x), (r, c+64, -v + sign*y),
                                (r+64, c, v + sign*y), (r+64, c+64, u - sign*x)]:
                if value:
                    matrix[i, j] = value
    require(all(matrix.get((c, r), 0) == -v for (r, c), v in matrix.items()),
            f"Generator {g} is not skew-symmetric")
    return {(r, c): v for (r, c), v in matrix.items() if r < c}

def wedge_rows(key, forms, shifts, *, avoid=None):
    """Rows of the block with i XOR a XOR b equal to key."""
    rows = defaultdict(dict)
    for g, form in enumerate(forms):
        i = key ^ shifts[g]
        for (a, b), v in form.items():
            if i == a or i == b or (avoid is not None and avoid in (i, a, b)):
                continue
            triple = tuple(sorted((i, a, b)))
            require(triple[0] ^ triple[1] ^ triple[2] == key, "Inconsistent block index")
            rows[triple][g] = -v if a < i < b else v
    return rows.values()

def modular_pivots(rows, target):
    """Collect up to target independent rows over the prime field."""
    pivots = {}
    for entries in rows:
        row = dict(entries)
        while row:
            c = min(row)
            factor = row[c] % PRIME
            if not factor:
                del row[c]
                continue
            if c not in pivots:
                scale = pow(factor, -1, PRIME)
                pivots[c] = {j: (x * scale) % PRIME for j, x in row.items()}
                break
            for j, x in pivots[c].items():
                new = (row.get(j, 0) - factor*x) % PRIME
                if new:
                    row[j] = new
                else:
                    row.pop(j, None)
        if len(pivots) == target:
            break
    return pivots

def find_kernel(rows):
    """Recover an exact null vector after certifying 119 independent modular rows."""
    pivots = modular_pivots(rows, 119)
    free = set(range(120)) - pivots.keys()
    require(len(free) == 1, f"Found only {len(pivots)} modular pivots")
    vector = [0] * 120
    vector[free.pop()] = 1
    for c, row in sorted(pivots.items(), reverse=True):
        vector[c] = -sum(x*vector[j] for j, x in row.items() if j != c) % PRIME
    # Normalizing one component to one may have introduced a denominator of two.
    for scale in (1, 2):
        lift = [(scale*x + PRIME//2) % PRIME - PRIME//2 for x in vector]
        if any(lift) and all(sum(x*lift[j] for j, x in row.items()) == 0 for row in rows):
            return lift
    raise ValueError("The lifted vector does not vanish on all original integer rows")

def check_kernel_components(kernel, shifts):
    """Verify that S = (B_8 + B_10) B_0^{-1} is skew with S^T S = 4 I."""
    destinations = [None] * 128
    coefficients = [0] * 128
    for key, vector in enumerate(kernel):
        source = key ^ shifts[0]
        first = vector[0]
        require(abs(first) == 1, "B_0 must be a signed permutation")
        column = Counter()
        for g in (8, 10):
            # Since first is ±1, it equals its own inverse.
            column[key ^ shifts[g]] += vector[g] * first
        nonzero = [(i, value) for i, value in column.items() if value]
        require(len(nonzero) == 1, "Expected one nonzero entry per column of S")
        destination, value = nonzero[0]
        require(abs(value) == 2, "Expected S column of squared length four")
        destinations[source] = destination
        coefficients[source] = value
    require(set(destinations) == set(range(128)), "Columns of S have overlapping support")
    for i, j in enumerate(destinations):
        require(destinations[j] == i and coefficients[j] == -coefficients[i],
                "Opposite entries of S must have opposite signs")

def signed_action(forms, generators):
    """Read a sum of skew matrices as a signed permutation of the covector basis."""
    action = {}
    for g in generators:
        for (a, b), value in forms[g].items():
            require(abs(value) == 1 and a not in action and b not in action,
                    f"Generator sum {generators} is not a signed permutation")
            action[a] = (b, -value)
            action[b] = (a, value)
    require(len(action) == 128, f"Incomplete signed permutation from {generators}")
    return action

def check_coordinate_orbit(forms):
    signed_forms = {frozenset((pair, sign * v) for pair, v in form.items())
                    for form in forms for sign in (1, -1)}
    actions = []
    for generators in [(0,)] + [(g, g + 2) for g in range(8, 32, 4)]:
        action = signed_action(forms, generators)
        for form in forms:
            image = {}
            for (a, b), value in form.items():
                i, s = action[a]
                j, t = action[b]
                if i < j:
                    image[i, j] = s * t * value
                else:
                    image[j, i] = -s * t * value
            require(frozenset(image.items()) in signed_forms,
                    f"Generator sum {generators} fails to preserve the two-form family")
        actions.append(action)
    seen, pending = {0}, [0]
    while pending:
        i = pending.pop()
        for action in actions:
            j, _ = action[i]
            if j not in seen:
                seen.add(j)
                pending.append(j)
    require(len(seen) == 128, f"Only {len(seen)} coordinate lines are in the orbit")

def check_coordinate_rank(forms, shifts, rank_three):
    check_coordinate_orbit(forms)
    projected_lower = 0
    for key in range(128):
        rows = wedge_rows(key, forms, shifts, avoid=0)
        # The deleted zero-coordinate columns specify a convenient pivot quota.
        # Only pivots actually found contribute to the final lower bound.
        target = 119 - shifts.count(key)
        projected_lower += len(modular_pivots(rows, target))
    rank_lower = comb(127, 2) - rank_three + projected_lower
    require(rank_lower == 7881, f"Coordinate d2 rank lower bound was {rank_lower}")
    print("Projected wedge rank at e_0 is at least", projected_lower)
    print("Rank d2 on all 128 coordinate lines: 7881")

def main(*, coordinate_rank=False):
    for filename, expected in SOURCE_HASHES.items():
        actual = sha256((PROJECT / filename).read_bytes()).hexdigest()
        require(actual == expected, f"Unexpected source digest for {filename}: {actual}")

    forms = [two_form(g) for g in range(120)]
    entries = defaultdict(list)
    shifts = []
    for g, form in enumerate(forms):
        deltas = {a ^ b for a, b in form}
        require(len(deltas) == 1, f"Generator {g} has multiple index differences")
        shifts.append(deltas.pop())
        for pair, value in form.items():
            entries[pair].append((g, value))
    gram = Counter()
    for row in entries.values():
        for g, x in row:
            for h, y in row:
                gram[g, h] += x*y
    require(all(g == h or x == 0 for (g, h), x in gram.items()), "Non-orthogonal two-forms")
    lengths = Counter(gram[g, g] for g in range(120))
    require(lengths == {64: 8, 32: 112}, f"Unexpected squared lengths: {lengths}")

    kernel = []
    rank_three = 0
    for key in range(128):
        rows = wedge_rows(key, forms, shifts)
        require(len(rows) == 2247, f"Unexpected number of rows in block {key}")
        kernel.append(find_kernel(rows))
        rank_three += 119
    dims = (len(forms), comb(128, 2) - len(forms), rank_three, comb(128, 3) - rank_three)
    require(dims == (120, 8008, 15232, 326144), f"Unexpected dimensions: {dims}")
    check_kernel_components(kernel, shifts)
    print("120 orthogonal two-forms; squared lengths 64 (8 forms) and 32 (112 forms)")
    print("128 wedge blocks; each has 119 independent rows modulo 1009 and an exact integer null vector")
    print("dim so16Subspace, Q2, W3, Q3:", *dims)
    print("S is skew with S^T S = 4 I; ranks d0, d1 at every nonzero real covector: 1 127")

    if coordinate_rank:
        check_coordinate_rank(forms, shifts, rank_three)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coordinate-rank", action="store_true",
                        help="also certify the d2 rank on all coordinate lines")
    main(coordinate_rank=parser.parse_args().coordinate_rank)
