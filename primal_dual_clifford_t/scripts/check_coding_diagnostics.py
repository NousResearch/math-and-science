"""Reproduce the self-orthogonal Delsarte ladder and the ham15-low slice diagnostic."""
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

PROJECT = Path(__file__).resolve().parents[1]


def krawtchouk(n, j, i):
    """Binary degree-j Krawtchouk polynomial at weight i."""
    return sum((-1)**s * comb(i, s) * comb(n-i, j-s)
               for s in range(max(0, i+j-n), min(i, j)+1))


def rationalize(values):
    # These are only candidates. The exact inequalities below determine the result.
    return [Fraction(max(0.0, float(x))).limit_denominator(10**6) for x in values]


def feasible(n, k):
    size = 2**(3*k)
    weights = list(range(2*k+2, n+1, 2))
    # A_0=1. Maximize sum_{i>0} A_i subject to nonnegativity and B_j>=A_j (j>0).
    # Each row is sum_i (size*delta_ij - K_j(i)) A_i <= K_j(0) = binomial(n,j).
    # A primal solution of size >= 2^(3k) can be scaled towards A_i=0 to give
    # equality, which also imposes the original j=0 constraint B_0=A_0=1.
    rows = [[size*(i == j) - krawtchouk(n, j, i) for i in weights] for j in range(1, n+1)]
    bounds = [comb(n, j) for j in range(1, n+1)]
    scaled = [[x/b for x in row] for row, b in zip(rows, bounds)]
    fit = linprog([-1]*len(weights), A_ub=scaled, b_ub=[1]*n, method="highs",
                  options={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9})
    if not fit.success:
        raise RuntimeError(f"HiGHS could not supply a candidate at k={k}, n={n}: {fit.message}")

    primal = rationalize(fit.x)
    if sum(primal) >= size-1:
        # Scale to the exact required total. Accept only after testing every row.
        scale = Fraction(size-1, sum(primal))
        if all(sum(a*x for a, x in zip(row, primal))*scale <= b for row, b in zip(rows, bounds)):
            return True

    # The solver's nonnegative dual multipliers refer to the row-scaled LP.
    # Restore original units and scale to give a coefficient >=1 at every weight.
    dual = [y/b for y, b in zip(rationalize(-fit.ineqlin.marginals), bounds)]
    cover = min(sum(a*y for a, y in zip(col, dual)) for col in zip(*rows))
    if cover > 0 and sum(y*b for y, b in zip(dual, bounds)) < (size-1)*cover:
        return False
    raise RuntimeError(f"Could not certify either side at k={k}, n={n}")


def check_ham15():
    p = np.load(PROJECT / "results/circuits/ham15_low_T73_parity.npy", allow_pickle=False)
    if p.shape != (49, 73) or not np.all((p == 0) | (p == 1)):
        raise ValueError("Expected a binary 49 by 73 parity matrix")
    p = p.astype(np.int64)
    if np.any((p @ p.T) % 2):
        raise ValueError("The Gram matrix is nonzero")
    contraction = ((p * p[8]) @ p.T) % 2
    support = set(zip(*np.nonzero(contraction)))
    if support != {(11,12), (12,11), (12,13), (13,12)}:
        raise ValueError("The rank-two witness at zero-based coordinate 8 disagrees")
    print("ham15-low: all nonzero contractions are alternating; the e_8 contraction has rank 2.")


def main():
    check_ham15()
    expected = [14,21,29,36,44,51,59]
    for k, threshold in enumerate(expected, 2):
        # Dimension 3k and self-orthogonality imply n >= 6k. Check every
        # intervening length and the stated threshold for the relaxed LP.
        for n in range(6*k, threshold+1):
            possible = feasible(n, k)
            if possible != (n == threshold):
                raise ValueError(f"LP disagrees with the table at k={k}, n={n}")
        print(f"k={k}: first feasible LP length {threshold}")


if __name__ == "__main__":
    main()
