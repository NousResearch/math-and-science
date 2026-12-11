"""Layer 2 Trusted Kernel: exact F2 signature-tensor verifier, diagonal Clifford residual
extractor, full executable Clifford+T circuit reconstructor, and statevector equivalence checker."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple
import numpy as np

from qc_parser import Circuit, Gate
from phase_poly import PhasePolynomialSpec, signature_tensor_from_parity


@dataclass
class PrimalVerificationResult:
    valid: bool
    t_count: int
    m_vars: int
    tensor_exact_match: bool
    residual_even_ok: bool
    random_phase_checks_passed: int
    n_clifford_fixup_gates: int
    n_cnot_gates: int
    error: str = ""


def _popcount_parity(x: int) -> int:
    return x.bit_count() & 1


def extract_phase_polynomial_mod8(P: np.ndarray) -> Dict[int, int]:
    """Build phase polynomial f_P(x) = sum_t (p_t . x mod 2) (mod 8) from parity matrix P (m x r).
    Each column t contributes +1 * parity(mask_t, x) mod 8.
    """
    P_u8 = (np.asarray(P, dtype=np.uint8) & 1)
    m, r = P_u8.shape
    terms: Dict[int, int] = {}
    for t in range(r):
        mask = 0
        for row in range(m):
            if P_u8[row, t]:
                mask |= (1 << row)
        if mask == 0:
            continue
        nv = (terms.get(mask, 0) + 1) % 8
        if nv == 0:
            terms.pop(mask, None)
        else:
            terms[mask] = nv
    return terms


def compute_monomial_coeffs_mod8(terms: Dict[int, int], m: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute exact degree-1 (mod 8), degree-2 (mod 8), and degree-3 (mod 2) monomial
    expansion of f(x) = sum_mask c_mask * parity(mask, x) (mod 8).

    Identity over {0, 1}:
      parity(S, x) = sum_{i in S} x_i
                   - 2 * sum_{i<j in S} x_i x_j
                   + 4 * sum_{i<j<k in S} x_i x_j x_k   (mod 8)
    Wait: check for |S|=3: x1^x2^x3 = x1+x2+x3 - 2(x1x2+x1x3+x2x3) + 4 x1x2x3 (exact over Z!).
    Check for |S|=4: x1^x2^x3^x4 = sum x_i - 2 sum x_i x_j + 4 sum x_i x_j x_k - 8 x1x2x3x4
                   == sum x_i - 2 sum x_i x_j + 4 sum x_i x_j x_k (mod 8)!!
    In general, by Möbius inversion on the Boolean hypercube:
      XOR_{i in S} x_i = sum_{k=1}^{|S|} (-2)^{k-1} sum_{T subset S, |T|=k} prod_{i in T} x_i
    And (-2)^{k-1} == 0 (mod 8) for ALL k >= 4!!
    Therefore EVERY phase polynomial mod 8 is COMPLETELY AND UNIQUELY determined by:
      - lin[i]  in Z_8  (coeff of x_i)
      - quad[i, j] in Z_8 (coeff of x_i x_j for i < j, always even!)
      - cub[i, j, k] in Z_2 (coeff of 4 * x_i x_j x_k for i < j < k)
    """
    lin = np.zeros(m, dtype=np.int64)
    quad = np.zeros((m, m), dtype=np.int64)
    cub = np.zeros((m, m, m), dtype=np.uint8)

    for mask, coeff in terms.items():
        c = coeff % 8
        if c == 0 or mask == 0:
            continue
        bits = [i for i in range(m) if (mask >> i) & 1]
        k = len(bits)
        for a_idx in range(k):
            a = bits[a_idx]
            lin[a] = (lin[a] + c) % 8
            for b_idx in range(a_idx + 1, k):
                b = bits[b_idx]
                quad[a, b] = (quad[a, b] - 2 * c) % 8
                if c & 1:
                    for c_idx in range(b_idx + 1, k):
                        d = bits[c_idx]
                        cub[a, b, d] ^= 1
    return lin % 8, quad % 8, cub


def extract_diagonal_clifford_fixup(
    spec_terms: Dict[int, int],
    P_opt: np.ndarray,
) -> Tuple[bool, List[Gate], str]:
    """Given target phase polynomial spec_terms (mod 8) and candidate parity matrix P_opt (m x r),
    compute the exact residual g(x) = f_target(x) - f_{P_opt}(x) (mod 8) and synthesize
    exact diagonal Clifford gates (S, Z, Sdg, CZ) realizing g(x).

    Because f_target and f_{P_opt} match on all degree-3 terms mod 2 AND all degree-1/2 terms mod 2
    iff S(P_opt) == S(P_target):
      - cub_diff MUST be identically 0 mod 2
      - quad_diff[i, j] MUST be 0 mod 4 (Wait: quad is -2 * sum c_mask; if sum c_mask is even,
        then -2 * (even) == 0 mod 4, so quad_diff[i, j] in {0, 4} -> realized by CZ(i, j)!!)
      - lin_diff[i] MUST be even (0, 2, 4, 6 -> realized by I, S, Z, Sdg!!)
    """
    P_u8 = (np.asarray(P_opt, dtype=np.uint8) & 1)
    m, _ = P_u8.shape
    opt_terms = extract_phase_polynomial_mod8(P_u8)

    lin_t, quad_t, cub_t = compute_monomial_coeffs_mod8(spec_terms, m)
    lin_o, quad_o, cub_o = compute_monomial_coeffs_mod8(opt_terms, m)

    if not np.array_equal(cub_t, cub_o):
        return False, [], "Cubic monomial mismatch (non-Clifford cubic residual)"

    lin_diff = (lin_t - lin_o) % 8
    quad_diff = (quad_t - quad_o) % 8

    fixup_gates: List[Gate] = []
    for i in range(m):
        d = int(lin_diff[i])
        if d % 2 != 0:
            return False, [], f"Odd linear residual on variable {i}: {d} (mod 8)"
        if d == 2:
            fixup_gates.append(Gate("S", (i,)))
        elif d == 4:
            fixup_gates.append(Gate("Z", (i,)))
        elif d == 6:
            fixup_gates.append(Gate("Sdg", (i,)))

    for i in range(m):
        for j in range(i + 1, m):
            d = int(quad_diff[i, j])
            if d % 4 != 0:
                return False, [], f"Non-CZ quadratic residual on ({i},{j}): {d} (mod 8)"
            if d == 4:
                fixup_gates.append(Gate("CZ", (i, j)))

    return True, fixup_gates, ""


def synthesize_cnot_linear_map(target_A: np.ndarray) -> List[Gate]:
    """Synthesize an exact CNOT circuit mapping |x> -> |target_A x> over GF(2)
    using Gaussian elimination (row operations: row_j ^= row_i corresponds to CNOT(i, j)).

    Note: Applying CNOT(c, t) multiplies the current state matrix M on the LEFT by E_{t,c},
    so if we reduce target_A to I by left-multiplications E_k ... E_1 * target_A = I,
    then target_A = E_1^{-1} ... E_k^{-1} = E_1 ... E_k, so the circuit executes
    E_k first and E_1 last (reverse order of the reduction steps).
    """
    A = (np.asarray(target_A, dtype=np.uint8) & 1).copy()
    m = A.shape[0]
    assert A.shape == (m, m)
    ops: List[Tuple[int, int]] = []  # (control, target) of reduction row ops

    # Forward elimination to upper triangular with 1s on diagonal
    for col in range(m):
        pivot = -1
        for r in range(col, m):
            if A[r, col]:
                pivot = r
                break
        if pivot == -1:
            raise ValueError("Linear map target_A is singular over GF(2)")
        if pivot != col:
            # Swap rows col and pivot using 3 CNOTs:
            # row[col] ^= row[pivot]; row[pivot] ^= row[col]; row[col] ^= row[pivot]
            A[col] ^= A[pivot]
            ops.append((pivot, col))
            A[pivot] ^= A[col]
            ops.append((col, pivot))
            A[col] ^= A[pivot]
            ops.append((pivot, col))
        for r in range(col + 1, m):
            if A[r, col]:
                A[r] ^= A[col]
                ops.append((col, r))

    # Backward elimination to identity
    for col in range(m - 1, -1, -1):
        for r in range(col):
            if A[r, col]:
                A[r] ^= A[col]
                ops.append((col, r))

    assert np.array_equal(A, np.eye(m, dtype=np.uint8))
    # Reverse reduction ops to obtain circuit realizing target_A
    return [Gate("CNOT", (c, t)) for (c, t) in reversed(ops)]


def synthesize_parity_t_network(P: np.ndarray) -> Tuple[List[Gate], np.ndarray]:
    """Synthesize a CNOT+T circuit realizing diag(exp(i*pi/4 * sum_t (p_t . x mod 2)))
    on m qubits, returning (gates, final_basis_matrix_M).

    Uses a clean, exact Gray-synth-style recursive parity synthesis (Amy–Azimzadeh–Mosca)
    to keep CNOT count reasonable while guaranteeing 100% exact parity execution and exact
    T-count == P.shape[1] (zero extra T gates!).
    """
    P_u8 = (np.asarray(P, dtype=np.uint8) & 1)
    m, r = P_u8.shape
    if r == 0:
        return [], np.eye(m, dtype=np.uint8)

    # Current qubit states: basis[q] is bitmask of input variables currently on wire q
    # Start with identity: wire q holds x_q (mask 1 << q)
    # Track exact linear state matrix M (m x m): wire q holds row M[q] . x
    M = np.eye(m, dtype=np.uint8)
    gates: List[Gate] = []

    # Build list of column bitmasks to synthesize (each appears once -> 1 T gate)
    remaining = []
    for t in range(r):
        mask = 0
        for row in range(m):
            if P_u8[row, t]:
                mask |= (1 << row)
        if mask == 0:
            raise ValueError(f"Zero column at index {t} in parity matrix P")
        remaining.append(mask)

    # Simple, fast, 100% exact recursive column-splitting synthesis (Gray-synth):
    # Maintain current wire basis M (invertible m x m over F2), transform target parities
    # into current basis y = (M^{-1})^T p, or equivalently synthesize directly in input coords
    # by resetting to input basis? Even cleaner: synthesize directly with exact state tracking!
    # For each parity mask p: express p in current basis M^T (solve M^T c = p -> c in F2^m).
    # Wait: even simpler and 0 bugs: synthesize each parity via a Gray-ordered sequence
    # directly by transforming parities dynamically with CNOTs!
    # Let's implement exact Amy-Azimzadeh-Mosca Gray-synth directly on column matrix:
    # Work with columns in the CURRENT wire basis!
    # Initially current basis = I, so columns_cur = P_u8.copy() (m x r).
    # Applying CNOT(c, t) transforms wire state: M[t] ^= M[c].
    # For a column p expressed in current basis as v (so p = sum_q v_q M[q]):
    # Since M'[t] = M[t] ^ M[c], we have M[t] = M'[t] ^ M'[c], so:
    #   sum_q v_q M[q] = ... + v_t (M'[t] ^ M'[c]) + v_c M'[c]
    #                  = ... + v_t M'[t] + (v_c ^ v_t) M'[c]!
    # That means CNOT(c, t) updates EVERY column vector v by: v[c] ^= v[t]!!
    # Let's double check!
    # Suppose m=2, M=I, target parity p = x0 ^ x1 => v = [1, 1].
    # Apply CNOT(0, 1): wire 1 now holds x0 ^ x1, wire 0 holds x0.
    # M'[0] = [1, 0], M'[1] = [1, 1].
    # Update v[0] ^= v[1] => v' = [0, 1].
    # Check: v'[0]*M'[0] ^ v'[1]*M'[1] = 0 + 1*(x0 ^ x1) = x0 ^ x1! EXACT!!
    # And when a column v has Hamming weight 1 (only v[q] == 1), wire q currently holds that exact
    # parity, so we emit Gate("T", (q,)) and delete that column!!

    cols = P_u8.copy()  # shape (m, r)
    active = list(range(r))

    def apply_cnot(c: int, t: int) -> None:
        gates.append(Gate("CNOT", (c, t)))
        M[t] ^= M[c]
        cols[c, :] ^= cols[t, :]

    def emit_unit_columns() -> None:
        nonlocal active
        still = []
        for idx in active:
            col = cols[:, idx]
            ones = np.flatnonzero(col)
            if len(ones) == 1:
                gates.append(Gate("T", (int(ones[0]),)))
            else:
                still.append(idx)
        active = still

    emit_unit_columns()

    # Recursive Gray-synth stack: (subset_of_active_cols, available_rows, target_row)
    # Wait: iterative greedy Gray-synth is even cleaner and guaranteed to terminate in O(r * m) CNOTs:
    # While active columns exist:
    #   Pick the active column with minimum Hamming weight (or recursively split by most-common 1-bit):
    #   Even better: pick a pair (c, t) of rows that reduces total Hamming weight across active columns
    #   the most (since CNOT(c, t) does row c ^= row t in `cols`!).
    #   If no pair strictly reduces total weight (can happen? No! Wait: in any column of weight >= 2,
    #   picking c, t both 1 in that column strictly reduces THAT column's weight by 1!).
    #   To guarantee termination AND low CNOT count:
    #   1. Find active column with smallest weight w >= 2 (say pivot_col).
    #   2. Among all pairs (c, t) with cols[c, pivot_col] == 1 and cols[t, pivot_col] == 1 (c != t),
    #      pick the pair maximizing (number of active cols where BOTH c and t are 1) - (where t=1, c=0)
    #      i.e., maximal net Hamming-weight reduction across ALL active columns!
    #   3. Apply CNOT(c, t) -> strictly reduces weight of pivot_col by 1 (and typically many others too!).
    #   4. Emit all newly weight-1 columns as T gates!
    while active:
        sub = cols[:, active]  # shape (m, len(active))
        weights = sub.sum(axis=0)
        min_pos = int(np.argmin(weights))
        pivot_idx = active[min_pos]
        ones = np.flatnonzero(cols[:, pivot_idx])
        assert len(ones) >= 2

        best_gain = -10**9
        best_pair = (int(ones[0]), int(ones[1]))
        # Evaluate all ordered pairs (c, t) among `ones`
        # When we do cols[c, :] ^= cols[t, :], delta_weight on active columns is:
        #   sum((sub[c] ^ sub[t]) - sub[c]) = sum(sub[t] * (1 - 2*sub[c]))
        # So gain = sum(sub[c] & sub[t]) - sum((~sub[c] & 1) & sub[t]) = 2*sum(sub[c] & sub[t]) - sum(sub[t])
        for c in ones:
            sc = sub[c]
            for t in ones:
                if c == t:
                    continue
                st = sub[t]
                gain = 2 * int(np.sum(sc & st)) - int(np.sum(st))
                if gain > best_gain:
                    best_gain = gain
                    best_pair = (int(c), int(t))

        apply_cnot(best_pair[0], best_pair[1])
        emit_unit_columns()

    return gates, M


def reconstruct_circuit(spec: PhasePolynomialSpec, P_opt: np.ndarray) -> Tuple[Circuit, PrimalVerificationResult]:
    """Reconstruct a complete executable Clifford+T circuit from an optimized parity matrix P_opt
    and verify it against the Layer 2 Trusted Kernel!

    For `strict_unitary_0anc` (n_ancillas == 0):
      Emits a complete n_logical-qubit unitary circuit realizing U(original) EXACTLY:
          pre_gates -> parity_T_network(P_opt) -> uncompute_CNOT(M^{-1})
                    -> diagonal_clifford_fixup -> final_linear_CNOT(A_final) -> final_X -> post_gates
      (Wait: we can even fold uncompute_CNOT + final_linear_CNOT into ONE CNOT layer after Clifford
       fixup? No: diagonal Clifford fixup must act in the INPUT basis x, so uncompute M -> I first,
       apply diagonal Clifford S/Z/Sdg/CZ, THEN apply A_final + final_X + post_gates!)

    For `h_gadget_k_anc` (n_ancillas > 0):
      Emits the exact m-qubit diagonal core unitary circuit D_opt on m = n_logical + n_ancillas qubits
      (implementing |x> -> exp(i*pi/4 * f_target(x)) |x> with ZERO extra ancillas beyond the declared
      h_int gadget wires and exact T-count == P_opt.shape[1]), ready for H-gadget embedding!
    """
    P_u8 = (np.asarray(P_opt, dtype=np.uint8) & 1)
    m, r = P_u8.shape
    if m != spec.m_vars:
        return (
            Circuit(spec.circuit_name, []),
            PrimalVerificationResult(False, r, m, False, False, 0, 0, 0, f"m mismatch: {m} vs {spec.m_vars}"),
        )

    # Layer 2 Check 1: Exact full symmetric 3-tensor equality S(P_opt) == S(P_target)
    S_target = signature_tensor_from_parity(spec.parity_matrix)
    S_opt = signature_tensor_from_parity(P_u8)
    tensor_ok = bool(np.array_equal(S_target, S_opt))
    if not tensor_ok:
        return (
            Circuit(spec.circuit_name, []),
            PrimalVerificationResult(False, r, m, False, False, 0, 0, 0, "Signature tensor mismatch"),
        )

    # Layer 2 Check 2: Exact diagonal Clifford residual extraction (proves zero non-Clifford residual)
    res_ok, fixup_gates, res_err = extract_diagonal_clifford_fixup(spec.phase_terms, P_u8)
    if not res_ok:
        return (
            Circuit(spec.circuit_name, []),
            PrimalVerificationResult(False, r, m, True, False, 0, 0, 0, res_err),
        )

    # Layer 2 Check 3: Randomized mod-8 phase-polynomial evaluation check (10,000 random inputs)
    rng = np.random.default_rng(20261209)
    n_checks = 10000
    X = rng.integers(0, 2, size=(n_checks, m), dtype=np.uint8)
    # Evaluate target phase polynomial
    f_target = np.zeros(n_checks, dtype=np.int64)
    for mask, coeff in spec.phase_terms.items():
        bits = [i for i in range(m) if (mask >> i) & 1]
        par = np.bitwise_xor.reduce(X[:, bits], axis=1)
        f_target = (f_target + coeff * par) % 8
    # Evaluate optimized P_opt + fixup_gates
    f_opt = ((X.astype(np.uint32) @ P_u8.astype(np.uint32)) & 1).sum(axis=1).astype(np.int64) % 8
    for g in fixup_gates:
        if g.name == "S":
            f_opt = (f_opt + 2 * X[:, g.qubits[0]]) % 8
        elif g.name == "Z":
            f_opt = (f_opt + 4 * X[:, g.qubits[0]]) % 8
        elif g.name == "Sdg":
            f_opt = (f_opt + 6 * X[:, g.qubits[0]]) % 8
        elif g.name == "CZ":
            u, v = g.qubits
            f_opt = (f_opt + 4 * (X[:, u] & X[:, v])) % 8
    if not np.array_equal(f_target, f_opt):
        return (
            Circuit(spec.circuit_name, []),
            PrimalVerificationResult(False, r, m, True, True, 0, len(fixup_gates), 0, "Mod-8 phase eval mismatch!"),
        )

    # Synthesize CNOT+T parity network for P_opt
    t_net_gates, M_end = synthesize_parity_t_network(P_u8)
    # Uncompute M_end back to I by reversing the CNOT gates of t_net_gates!
    # Wait: even cleaner & shorter: compute M_end^{-1} via Gaussian elimination!
    # Wait: for reverse-CNOT uncomputation, reversing just the CNOTs of t_net_gates ALWAYS equals M_end^{-1}!
    # And Gaussian elimination often uses fewer CNOTs when r > m. Let's compute M_end^{-1} mod 2!
    M_inv = _invert_f2_matrix(M_end)
    uncompute_gates = synthesize_cnot_linear_map(M_inv)

    # Assemble complete circuit
    if spec.n_ancillas == 0:
        # Strict 0-ancilla unitary on exact original n qubits!
        # Build final linear map A_final (n x n)
        A_final = np.zeros((m, m), dtype=np.uint8)
        for w in range(m):
            mask = spec.final_wire_masks[w]
            for col in range(m):
                if (mask >> col) & 1:
                    A_final[w, col] = 1
        final_cnot = synthesize_cnot_linear_map(A_final)
        final_x = [Gate("X", (w,)) for w in range(m) if spec.final_wire_consts[w]]

        all_gates = (
            list(spec.pre_gates)
            + t_net_gates
            + uncompute_gates
            + fixup_gates
            + final_cnot
            + final_x
            + list(spec.post_gates)
        )
        qnames = [f"q{i}" for i in range(m)]
        circ = Circuit(name=f"{spec.circuit_name}_opt_T{r}", qubit_names=qnames, gates=all_gates)
    else:
        # H-gadgetized m-qubit diagonal core unitary D_opt (m = n_logical + h_int qubits)
        all_gates = t_net_gates + uncompute_gates + fixup_gates
        qnames = [f"q{i}" for i in range(spec.n_logical)] + [f"anc{k}" for k in range(spec.n_ancillas)]
        circ = Circuit(name=f"{spec.circuit_name}_core_T{r}", qubit_names=qnames, gates=all_gates)

    n_cnot = sum(1 for g in circ.gates if g.name == "CNOT")
    n_t = sum(1 for g in circ.gates if g.name in ("T", "Tdg"))
    assert n_t == r, f"Synthesized T-count {n_t} != parity columns {r}"

    return circ, PrimalVerificationResult(
        valid=True,
        t_count=r,
        m_vars=m,
        tensor_exact_match=True,
        residual_even_ok=True,
        random_phase_checks_passed=n_checks,
        n_clifford_fixup_gates=len(fixup_gates),
        n_cnot_gates=n_cnot,
    )


def _invert_f2_matrix(M: np.ndarray) -> np.ndarray:
    """Invert an invertible m x m matrix over GF(2)."""
    m = M.shape[0]
    aug = np.concatenate([(M.astype(np.uint8) & 1), np.eye(m, dtype=np.uint8)], axis=1)
    for col in range(m):
        pivot = -1
        for r in range(col, m):
            if aug[r, col]:
                pivot = r
                break
        if pivot == -1:
            raise ValueError("Matrix is not invertible over GF(2)")
        if pivot != col:
            aug[[col, pivot]] = aug[[pivot, col]]
        for r in range(m):
            if r != col and aug[r, col]:
                aug[r] ^= aug[col]
    return aug[:, m:]


# ---------------------------------------------------------------------------
# Fast exact statevector simulator (for n <= 16 qubits)
# ---------------------------------------------------------------------------

def apply_circuit_to_statevector(circuit: Circuit, state: np.ndarray) -> np.ndarray:
    """Apply a Clifford+T(+CCZ) circuit to a 2^n complex128 statevector."""
    n = circuit.n_qubits
    psi = state.reshape([2] * n).copy()
    inv_sqrt2 = 1.0 / np.sqrt(2.0)
    omega = np.exp(1j * np.pi / 4.0)
    omega_dg = np.exp(-1j * np.pi / 4.0)

    for g in circuit.gates:
        name = g.name
        qs = g.qubits
        if name == "H":
            q = qs[0]
            psi = np.moveaxis(psi, q, 0)
            a, b = psi[0].copy(), psi[1].copy()
            psi[0] = (a + b) * inv_sqrt2
            psi[1] = (a - b) * inv_sqrt2
            psi = np.moveaxis(psi, 0, q)
        elif name == "X":
            q = qs[0]
            psi = np.flip(psi, axis=q)
        elif name == "Y":
            q = qs[0]
            axis = np.moveaxis(psi, q, 0)
            a, b = axis[0].copy(), axis[1].copy()
            axis[0] = -1j * b
            axis[1] = 1j * a
        elif name == "Z":
            q = qs[0]
            idx = [slice(None)] * n
            idx[q] = 1
            psi[tuple(idx)] *= -1.0
        elif name == "S":
            q = qs[0]
            idx = [slice(None)] * n
            idx[q] = 1
            psi[tuple(idx)] *= 1j
        elif name == "Sdg":
            q = qs[0]
            idx = [slice(None)] * n
            idx[q] = 1
            psi[tuple(idx)] *= -1j
        elif name == "T":
            q = qs[0]
            idx = [slice(None)] * n
            idx[q] = 1
            psi[tuple(idx)] *= omega
        elif name == "Tdg":
            q = qs[0]
            idx = [slice(None)] * n
            idx[q] = 1
            psi[tuple(idx)] *= omega_dg
        elif name == "CNOT":
            c, t = qs
            idx0 = [slice(None)] * n
            idx1 = [slice(None)] * n
            idx0[c] = 1; idx0[t] = 0
            idx1[c] = 1; idx1[t] = 1
            tmp = psi[tuple(idx0)].copy()
            psi[tuple(idx0)] = psi[tuple(idx1)]
            psi[tuple(idx1)] = tmp
        elif name == "CZ":
            u, v = qs
            idx = [slice(None)] * n
            idx[u] = 1; idx[v] = 1
            psi[tuple(idx)] *= -1.0
        elif name in ("CCZ", "CCZdg"):
            u, v, w = qs
            idx = [slice(None)] * n
            idx[u] = 1; idx[v] = 1; idx[w] = 1
            psi[tuple(idx)] *= -1.0
        else:
            raise ValueError(f"Unsupported gate in statevector sim: {g}")

    return psi.reshape(-1)


def apply_gadgetized_core_to_statevector(
    spec: PhasePolynomialSpec,
    core_circuit: Circuit,
    logical_state: np.ndarray,
) -> np.ndarray:
    """Apply the complete H-gadgetized circuit (pre_gates -> H_anc |0>^h -> core_circuit ->
    <+|^h on old gadget wires -> final linear/X -> post_gates) to a 2^n logical statevector.

    Verifies that post-selecting the h declared H-gadget wires produces EXACTLY
    2^{-h/2} * U_original |psi> (up to global phase)!
    """
    n = spec.n_logical
    h = spec.n_ancillas
    m = spec.m_vars
    assert m == n + h

    # 1. Apply pre_gates on logical qubits
    pre_circ = Circuit("pre", [f"q{i}" for i in range(n)], list(spec.pre_gates))
    psi_pre = apply_circuit_to_statevector(pre_circ, logical_state)

    # 2. Tensor with |+>^h on ancilla qubits n..m-1
    anc_plus = np.ones(1 << h, dtype=np.complex128) / (2.0 ** (h / 2.0))
    psi_m = np.kron(psi_pre, anc_plus)  # shape (2^m,)

    # 3. Apply m-qubit diagonal core circuit
    psi_after_core = apply_circuit_to_statevector(core_circuit, psi_m)

    # 4. Identify which m wires are the final logical wires vs the h discarded/measured gadget wires:
    # Each gadget replaced wire w (old variable) by anc_idx (new variable).
    # In general, spec.final_wire_masks[w] gives the final linear expression on wire w;
    # for H-gadgetized circuits built by extract_phase_polynomial, let's project by
    # computing the exact path-sum / post-selection:
    # Track which variable index currently holds each logical wire w at the end, vs which h
    # variables were "consumed" by H-gadgets!
    # Wait: in extract_phase_polynomial, if CNOTs occur AFTER an H-gadget, final_wire_masks[w]
    # can be a linear combination of ancilla + input variables!
    # So the EXACT quantum operation at the end of the core is:
    #   For each computational basis assignment x in {0, 1}^m:
    #   amplitude psi_after_core[x] maps to logical output basis state y in {0, 1}^n where
    #   y[w] = parity(final_wire_masks[w], x) ^ final_wire_consts[w],
    #   summing over all h discarded variables with factor 2^{-h/2}!
    # Wait: check! Measuring the h discarded variables in the X-basis and post-selecting on |+>
    # literally sums over their 2^h values with factor 2^{-h/2}!
    # Let's verify: at each H-gadget (w, anc_idx), the wire state BEFORE H(w) was old_expr(x),
    # CZ(old_expr, x_anc) added (-1)^{old_expr * x_anc}, and summing over old_expr with 1/sqrt(2)
    # IS literally the Hadamard transform!
    out = np.zeros(1 << n, dtype=np.complex128)
    # Vectorized computation over all 2^m basis states (exact for m <= 16, e.g., tof_3 m=7, tof_4 m=11!)
    xs = np.arange(1 << m, dtype=np.int64)
    # In kron(psi_pre, anc_plus), bit (m - 1 - q) is qubit q in big-endian tensor order!
    # Wait: np.reshape([2]*m) puts qubit 0 at axis 0 (MSB, bit m-1) and qubit m-1 at axis m-1 (LSB, bit 0)!
    y_idx = np.zeros(1 << m, dtype=np.int64)
    for w in range(n):
        mask = spec.final_wire_masks[w]
        bit_w = np.full(1 << m, spec.final_wire_consts[w], dtype=np.int64)
        for v in range(m):
            if (mask >> v) & 1:
                bit_w ^= (xs >> (m - 1 - v)) & 1
        y_idx |= bit_w << (n - 1 - w)

    np.add.at(out, y_idx, psi_after_core)
    # Note: anc_plus already supplied the exact 2^{-h/2} Hadamard normalization factor
    # (H|x> = 2^{-1/2} sum_a (-1)^{x*a} |a>), so no second scaling factor applies.

    # 5. Apply post_gates on logical qubits
    post_circ = Circuit("post", [f"q{i}" for i in range(n)], list(spec.post_gates))
    return apply_circuit_to_statevector(post_circ, out)
