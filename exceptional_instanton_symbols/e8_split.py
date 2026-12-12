"""Certify the rank of the second E VIII symbol at every nonzero real covector."""
from collections import Counter
from hashlib import sha256
from math import comb

from e8_dimensions import PROJECT, main as check_dimensions, modular_pivots, require, wedge_rows
from e8_quartic import EXTRA_HASHES, MASKS, basis_changes, make_forms


def check_torus(forms):
    """Check that a diagonal action with simple weights preserves the split two-form span."""
    weights = {m: 2 * m - 255 for m in MASKS}
    require(len(set(weights.values())) == 128, "The split basis must have distinct weights")
    for g, form in enumerate(forms):
        support_weights = {weights[a] + weights[b] for a, b in form}
        require(len(support_weights) == 1, f"Split generator {g} mixes torus weights")


def split_axis_bound(forms, full_rank):
    """Compute a lower bound after projecting all wedges to the quotient by the empty mask."""
    shifts = []
    for g, form in enumerate(forms):
        differences = {a ^ b for a, b in form}
        require(len(differences) == 1, f"Split generator {g} mixes XOR blocks")
        shifts.append(differences.pop())
    removed = Counter(shifts)
    projected_lower = 0
    for key in MASKS:
        rows = wedge_rows(key, forms, shifts, avoid=0)
        # A generator with this shift contributes an empty-mask input column,
        # which vanishes. Count only independent rows actually found.
        quota = 119 - removed[key]
        projected_lower += len(modular_pivots(rows, quota))
    lower = comb(127, 2) - full_rank + projected_lower
    require(lower == 7881, f"Insufficient split-axis lower bound: {lower}")
    return projected_lower, lower


def main():
    # This verifies the source hashes, the full cubic dimension, and rank d1.
    check_dimensions()
    for path, expected in EXTRA_HASHES.items():
        require(sha256((PROJECT / path).read_bytes()).hexdigest() == expected,
                f"Source drift in {path}")
    forms = make_forms()
    # Checks the exact compact/split pullback and transitivity on the split axes.
    basis_changes(forms)
    check_torus(forms)
    projected, lower = split_axis_bound(forms, full_rank=15232)
    print("Empty-mask projected cubic matrix has at least", projected, "independent rows")
    print("All 128 split weight axes and the torus verified")
    print("Rank d2 at every nonzero real covector:", lower)


if __name__ == "__main__":
    main()
