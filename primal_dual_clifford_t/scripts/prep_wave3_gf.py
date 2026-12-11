"""Exact GL(3k, F2) isomorphism and automorphism solvers for tripartite GF(2^k)
multiplication signature tensors over F2."""
from __future__ import annotations

from typing import List
import numpy as np


def f2_inv(mat: np.ndarray) -> np.ndarray:
    """Invert an invertible k x k binary matrix over GF(2) via Gauss-Jordan elimination."""
    A = (np.asarray(mat, dtype=np.uint8) & 1).copy()
    n, m = A.shape
    if n != m:
        raise ValueError(f"Expected square matrix, got {A.shape}")
    aug = np.concatenate([A, np.eye(n, dtype=np.uint8)], axis=1)
    for col in range(n):
        pivot = -1
        for row in range(col, n):
            if aug[row, col]:
                pivot = row
                break
        if pivot == -1:
            raise ValueError("Matrix is singular over GF(2)")
        if pivot != col:
            aug[[col, pivot]] = aug[[pivot, col]]
        mask = aug[:, col] == 1
        mask[col] = False
        if np.any(mask):
            aug[mask] ^= aug[col]
    return aug[:, n:].copy()


def f2_solve(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """Solve A @ X = B over GF(2) where A has full column rank k (rows >= k)."""
    M = (np.asarray(A, dtype=np.uint8) & 1).copy()
    R = (np.asarray(B, dtype=np.uint8) & 1).copy()
    if R.ndim == 1:
        R = R[:, None]
    rows, cols = M.shape
    aug = np.concatenate([M, R], axis=1)
    pivots = []
    r = 0
    for col in range(cols):
        pivot = -1
        for row in range(r, rows):
            if aug[row, col]:
                pivot = row
                break
        if pivot == -1:
            raise ValueError("Rank-deficient linear system over GF(2)")
        if pivot != r:
            aug[[r, pivot]] = aug[[pivot, r]]
        mask = aug[:, col] == 1
        mask[r] = False
        if np.any(mask):
            aug[mask] ^= aug[r]
        pivots.append(r)
        r += 1
    if np.any(aug[cols:, cols:]):
        raise ValueError("Inconsistent linear system over GF(2)")
    out = aug[:cols, cols:].copy()
    return out[:, 0] if B.ndim == 1 else out


def _f2_matmul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    return ((A.astype(np.uint32) @ B.astype(np.uint32)) & 1).astype(np.uint8)


def _krylov_basis(op: np.ndarray, v0: np.ndarray, k: int) -> np.ndarray:
    """Build k x k matrix [v0, op @ v0, ..., op^{k-1} @ v0] over GF(2)."""
    cols = np.zeros((k, k), dtype=np.uint8)
    v = (v0.astype(np.uint8) & 1).copy()
    for d in range(k):
        cols[:, d] = v
        v = _f2_matmul(op, v[:, None])[:, 0]
    return cols


def _extract_tripartite_slices(S: np.ndarray, k: int) -> np.ndarray:
    """Extract T[i, j, l] = S[i, k + j, 2*k + l] of shape (k, k, k)."""
    S_u8 = (np.asarray(S, dtype=np.uint8) & 1)
    if S_u8.shape != (3 * k, 3 * k, 3 * k):
        raise ValueError(f"Expected (3k, 3k, 3k) tensor for k={k}, got {S_u8.shape}")
    return S_u8[0:k, k : 2 * k, 2 * k : 3 * k].copy()


def _combination_slice(T: np.ndarray, vec: np.ndarray) -> np.ndarray:
    """Compute B_T(vec)[j, l] = sum_i vec[i] * T[i, j, l] (mod 2)."""
    k = T.shape[0]
    out = np.zeros((k, k), dtype=np.uint8)
    for i in range(k):
        if vec[i] & 1:
            out ^= T[i]
    return out


def _find_field_generator(R_basis: List[np.ndarray], k: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Find c in F2^k such that I, R(c), ..., R(c)^{k-1} span a degree-k field extension,
    returning (c_vec, R_c, minpoly_coeffs) where R(c)^k = sum_{d=0}^{k-1} coeffs[d] R(c)^d."""
    e0 = np.zeros(k, dtype=np.uint8)
    e0[0] = 1
    for mask in range(1, 1 << k):
        c = np.array([(mask >> i) & 1 for i in range(k)], dtype=np.uint8)
        Rc = np.zeros((k, k), dtype=np.uint8)
        for i in range(k):
            if c[i]:
                Rc ^= R_basis[i]
        # Check if Krylov basis from e0 has full rank k (necessary & sufficient for degree-k minpoly
        # inside a k-dimensional commutative division algebra).
        K_mat = _krylov_basis(Rc, e0, k)
        try:
            K_inv = f2_inv(K_mat)
        except ValueError:
            continue
        # R_c^k @ e0 expressed in Krylov basis gives exact minimal polynomial coefficients!
        v_k = _f2_matmul(Rc, K_mat[:, k - 1 : k])[:, 0]
        coeffs = _f2_matmul(K_inv, v_k[:, None])[:, 0]
        # Verify matrix polynomial identity R_c^k == sum_d coeffs[d] R_c^d
        powers = [np.eye(k, dtype=np.uint8)]
        for _ in range(k):
            powers.append(_f2_matmul(powers[-1], Rc))
        acc = np.zeros((k, k), dtype=np.uint8)
        for d in range(k):
            if coeffs[d]:
                acc ^= powers[d]
        if np.array_equal(acc, powers[k]):
            return c, Rc, coeffs
    raise ValueError(f"Failed to find degree-{k} field generator")


def _eval_poly(op: np.ndarray, coeffs: np.ndarray, k: int) -> np.ndarray:
    """Evaluate op^k + sum_{d=0}^{k-1} coeffs[d] * op^d over GF(2)."""
    acc = np.zeros((k, k), dtype=np.uint8)
    cur = np.eye(k, dtype=np.uint8)
    for d in range(k):
        if coeffs[d]:
            acc ^= cur
        cur = _f2_matmul(cur, op)
    acc ^= cur  # + op^k
    return acc


def _solve_tripartite_isomorphism(
    T_src: np.ndarray,
    T_dst: np.ndarray,
    k: int,
    a0_vec: np.ndarray | None = None,
    root_idx: int = 0,
    v_dst: np.ndarray | None = None,
) -> np.ndarray:
    """Construct M = diag(U, V, W) in GL(3k, F2) mapping T_src -> T_dst:
        T_dst[i', j', l'] = sum_{i,j,l} U[i', i] V[j', j] W[l', l] T_src[i, j, l] (mod 2).
    """
    e0 = np.zeros(k, dtype=np.uint8)
    e0[0] = 1
    if a0_vec is None:
        a0_vec = e0.copy()
    if v_dst is None:
        v_dst = e0.copy()

    B_src_0 = _combination_slice(T_src, a0_vec)
    B_src_0_inv = f2_inv(B_src_0)
    B_dst_0 = _combination_slice(T_dst, e0)
    B_dst_0_inv = f2_inv(B_dst_0)

    R_src_basis = [_f2_matmul(T_src[i], B_src_0_inv) for i in range(k)]
    R_dst_basis = [_f2_matmul(T_dst[i], B_dst_0_inv) for i in range(k)]

    _, Rc_dst, coeffs = _find_field_generator(R_dst_basis, k)

    # Find roots of minpoly in R_src algebra (there are exactly k roots for GF(2^k)).
    roots: List[np.ndarray] = []
    for mask in range(1, 1 << k):
        a = np.array([(mask >> i) & 1 for i in range(k)], dtype=np.uint8)
        Ra = np.zeros((k, k), dtype=np.uint8)
        for i in range(k):
            if a[i]:
                Ra ^= R_src_basis[i]
        if not np.any(_eval_poly(Ra, coeffs, k)):
            roots.append(Ra)
            if len(roots) > root_idx:
                break
    if not roots:
        raise ValueError(f"No isomorphic field generator root found for k={k}")
    Ra_src = roots[root_idx % len(roots)]

    K_src = _krylov_basis(Ra_src, e0, k)
    K_dst = _krylov_basis(Rc_dst, v_dst, k)
    V = _f2_matmul(K_dst, f2_inv(K_src))
    V_inv = f2_inv(V)

    # Solve sum_i (U^T)[i, r] * R_src_basis[i] = V^{-1} R_dst_basis[r] V for r = 0..k-1
    src_cols = np.column_stack([M.reshape(k * k) for M in R_src_basis])
    rhs_cols = np.column_stack(
        [_f2_matmul(_f2_matmul(V_inv, R_dst_basis[r]), V).reshape(k * k) for r in range(k)]
    )
    U_T = f2_solve(src_cols, rhs_cols)
    U = U_T.T.copy()

    # W^T = B_src_0^{-1} V^{-1} B_dst_0
    W_T = _f2_matmul(_f2_matmul(B_src_0_inv, V_inv), B_dst_0)
    W = W_T.T.copy()

    M = np.zeros((3 * k, 3 * k), dtype=np.uint8)
    M[0:k, 0:k] = U
    M[k : 2 * k, k : 2 * k] = V
    M[2 * k : 3 * k, 2 * k : 3 * k] = W
    return M


def find_gl_isomorphism(S_src: np.ndarray, S_dst: np.ndarray, k: int) -> np.ndarray:
    """Find exact M in GL(3k, F2) mapping pure-cubic tripartite GF(2^k) tensor S_src to S_dst."""
    T_src = _extract_tripartite_slices(S_src, k)
    T_dst = _extract_tripartite_slices(S_dst, k)
    return _solve_tripartite_isomorphism(T_src, T_dst, k)


def generate_tensor_symmetries(
    S: np.ndarray, k: int, n_syms: int, seed: int = 0
) -> List[np.ndarray]:
    """Sample n_syms distinct non-identity exact GL(3k, F2) automorphisms of GF(2^k) tensor S."""
    T = _extract_tripartite_slices(S, k)
    rng = np.random.default_rng(seed)
    syms: List[np.ndarray] = []
    eye = np.eye(3 * k, dtype=np.uint8)
    attempts = 0
    while len(syms) < n_syms and attempts < n_syms * 32 + 64:
        attempts += 1
        m1 = int(rng.integers(1, 1 << k))
        m2 = int(rng.integers(1, 1 << k))
        r_idx = int(rng.integers(0, k))
        a0 = np.array([(m1 >> i) & 1 for i in range(k)], dtype=np.uint8)
        v_dst = np.array([(m2 >> i) & 1 for i in range(k)], dtype=np.uint8)
        M = _solve_tripartite_isomorphism(T, T, k, a0_vec=a0, root_idx=r_idx, v_dst=v_dst)
        # Also allow block swaps (A <-> B) via transpose symmetry when odd attempt
        if attempts % 2 == 1:
            T_swap = np.transpose(T, (1, 0, 2))
            M_swap_iso = _solve_tripartite_isomorphism(
                T_swap, T, k, a0_vec=a0, root_idx=r_idx, v_dst=v_dst
            )
            perm = np.zeros((3 * k, 3 * k), dtype=np.uint8)
            perm[0:k, k : 2 * k] = np.eye(k, dtype=np.uint8)
            perm[k : 2 * k, 0:k] = np.eye(k, dtype=np.uint8)
            perm[2 * k : 3 * k, 2 * k : 3 * k] = np.eye(k, dtype=np.uint8)
            M = _f2_matmul(M_swap_iso, perm)
        if np.array_equal(M, eye):
            continue
        if any(np.array_equal(M, prev) for prev in syms):
            continue
        syms.append(M)
    return syms
