"""Exact phase-polynomial extraction, Hadamard optimization/gadgetization, and F2 signature tensors."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple
import numpy as np

from qc_parser import Circuit, Gate


@dataclass
class PhasePolynomialSpec:
    """Exact phase-polynomial + linear map representation of a circuit (with or without H-gadgets).

    The circuit unitary (or gadgetized m-qubit core unitary) equals:
        post_clifford * CNOT_network(final_linear_map, final_affine_shift)
                      * diag(exp(i * pi/4 * f(x)))
                      * pre_clifford
    where f(x) = sum_{mask} coeff_mod8[mask] * parity(mask, x) (mod 8) on m variables.
    Here variables 0..n_logical-1 are the logical input qubits, and variables
    n_logical..m-1 (if any) are declared Hadamard-gadget ancillas.
    """
    circuit_name: str
    model: str  # "strict_unitary_0anc" or f"h_gadget_{h}_anc"
    n_logical: int
    n_ancillas: int
    m_vars: int
    pre_gates: List[Gate]   # Outer Clifford gates on logical qubits before diagonal core
    post_gates: List[Gate]  # Outer Clifford gates on logical qubits after diagonal core
    gadget_wires: List[Tuple[int, int]]  # (logical_wire_idx, ancilla_var_idx) in order
    # Final logical wire state in terms of the m binary variables:
    # wire w holds parity final_wire_masks[w] ^ final_wire_consts[w]
    final_wire_masks: List[int]
    final_wire_consts: List[int]
    # Phase polynomial: map from nonzero bitmask (int in 1..2^m-1) -> coeff in 1..7 (mod 8)
    # plus global phase shift (mod 8)
    phase_terms: Dict[int, int]
    global_phase_mod8: int
    # Initial odd-parity columns (shape m x r0, uint8 in {0, 1})
    parity_matrix: np.ndarray

    def odd_masks(self) -> List[int]:
        return sorted(mask for mask, c in self.phase_terms.items() if (c & 1) == 1)

    def t_count_initial(self) -> int:
        return int(self.parity_matrix.shape[1])


def signature_tensor_from_parity(P: np.ndarray) -> np.ndarray:
    """Compute exact full symmetric 3-tensor S(P) in F2^{m x m x m}:
        S[u, v, w] = sum_{t=0}^{r-1} P[u, t] * P[v, t] * P[w, t] (mod 2).
    """
    P_u8 = (np.asarray(P, dtype=np.uint8) & 1)
    m, r = P_u8.shape
    if r == 0:
        return np.zeros((m, m, m), dtype=np.uint8)
    # Pairwise AND of rows: M[u, v, t] = P[u, t] & P[v, t]
    # Compute via uint32 matmul for speed: (m*m, r) @ (r, m) -> (m, m, m)
    pairs = (P_u8[:, None, :] & P_u8[None, :, :]).reshape(m * m, r).astype(np.uint32)
    S = (pairs @ P_u8.T.astype(np.uint32)).reshape(m, m, m) & 1
    return S.astype(np.uint8)


def is_tripartite_signature(S: np.ndarray, k: int) -> bool:
    """Check all same-block index pairs of a symmetric signature tensor."""
    if k < 1 or S.shape != (3 * k, 3 * k, 3 * k):
        raise ValueError("Expected a (3*k, 3*k, 3*k) signature tensor with k >= 1")
    return not any(
        np.any(S[start : start + k, start : start + k, :])
        for start in range(0, 3 * k, k)
    )


def f2_rank(mat: np.ndarray) -> int:
    """Exact rank of a binary matrix over GF(2)."""
    A = (np.asarray(mat, dtype=np.uint8) & 1).copy()
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = -1
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot == -1:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        # Eliminate all other rows with a 1 in column c
        mask = A[:, c] == 1
        mask[r] = False
        if np.any(mask):
            A[mask] ^= A[r]
        r += 1
        if r == rows:
            break
    return r


def compute_isotropy_floor(S: np.ndarray) -> dict:
    """Compute the exact isotropy floor from arXiv:2610.01024 (Theorems 22 & 25).

    Given full signature tensor S in F2^{m x m x m}:
      - Q[a, b] = S[a, a, b] is the quadratic/linear moment Gram matrix (symmetric over F2).
      - r_Q = rank_F2(Q).
      - R* = { w in F2^m : sum_a w_a S[a, p, q] = 0 for all p, q } is the full-tensor radical,
        d* = dim(R*) = m - rank_F2(flatten_1(S)).
      - General floor (Theorem 25): L_gen = 2 * (m - d*) - r_Q.
      - Pure-cubic check: Q == 0 and S != 0 => L_cubic = 2 * (m - d*) + 1 (Corollary 23).
    """
    S_u8 = (np.asarray(S, dtype=np.uint8) & 1)
    m = S_u8.shape[0]
    Q = np.zeros((m, m), dtype=np.uint8)
    for a in range(m):
        for b in range(m):
            Q[a, b] = S_u8[a, a, b]
    r_Q = f2_rank(Q)
    # Flattening along mode 0: m x (m*m)
    flat = S_u8.reshape(m, m * m)
    rho_min = f2_rank(flat)  # = m - d*
    d_star = m - rho_min
    is_pure_cubic = bool(r_Q == 0)
    is_nonzero = bool(np.any(S_u8))

    if is_pure_cubic and is_nonzero:
        floor = 2 * rho_min + 1
        formula = f"2*({m}-{d_star})+1 (pure-cubic Thm 22/Cor 23)"
    else:
        floor = max(0, 2 * rho_min - r_Q)
        formula = f"2*({m}-{d_star})-{r_Q} (general Thm 25)"

    return {
        "m": m,
        "rho_min": rho_min,
        "d_star": d_star,
        "r_Q": r_Q,
        "is_pure_cubic": is_pure_cubic,
        "is_nonzero": is_nonzero,
        "isotropy_floor": floor,
        "formula": formula,
    }


def _add_phase_term(terms: Dict[int, int], global_phase: List[int], mask: int, const: int, coeff: int) -> None:
    """Add coeff * (parity(mask, x) ^ const) mod 8 to phase polynomial.

    Identity over {0, 1}: (p ^ 1) = 1 - p, so coeff * (p ^ 1) = coeff - coeff * p (mod 8).
    """
    c = coeff % 8
    if c == 0:
        return
    if const == 0:
        if mask == 0:
            return
        nv = (terms.get(mask, 0) + c) % 8
        if nv == 0:
            terms.pop(mask, None)
        else:
            terms[mask] = nv
    else:
        global_phase[0] = (global_phase[0] + c) % 8
        if mask == 0:
            return
        nv = (terms.get(mask, 0) - c) % 8
        if nv == 0:
            terms.pop(mask, None)
        else:
            terms[mask] = nv


def _add_cz_phase(terms: Dict[int, int], global_phase: List[int], m1: int, c1: int, m2: int, c2: int) -> None:
    """Add 4 * (p1 ^ c1) * (p2 ^ c2) mod 8 using 4*a*b = 2*a + 2*b - 2*(a^b) (mod 8)."""
    # Expand (p1 ^ c1)(p2 ^ c2) over Z mod 2 (since multiplied by 4 mod 8):
    # (p1 ^ c1)(p2 ^ c2) = p1*p2 + c1*p2 + c2*p1 + c1*c2 (mod 2)
    if c1 and c2:
        global_phase[0] = (global_phase[0] + 4) % 8
    if c1:
        _add_phase_term(terms, global_phase, m2, 0, 4)
    if c2:
        _add_phase_term(terms, global_phase, m1, 0, 4)
    # 4 * p1 * p2 = 2*p1 + 2*p2 - 2*(p1 ^ p2) (mod 8)
    _add_phase_term(terms, global_phase, m1, 0, 2)
    _add_phase_term(terms, global_phase, m2, 0, 2)
    _add_phase_term(terms, global_phase, m1 ^ m2, 0, 6)


def _add_ccz_phase(
    terms: Dict[int, int],
    global_phase: List[int],
    m1: int, c1: int,
    m2: int, c2: int,
    m3: int, c3: int,
) -> None:
    """Add 4 * (p1 ^ c1) * (p2 ^ c2) * (p3 ^ c3) mod 8 using exact 7-term CCZ identity:
       4*a*b*c = a + b + c - (a^b) - (a^c) - (b^c) + (a^b^c) (mod 8).
    """
    # Apply the 7-term identity directly to affine parities a=(m1,c1), b=(m2,c2), c=(m3,c3):
    _add_phase_term(terms, global_phase, m1, c1, 1)
    _add_phase_term(terms, global_phase, m2, c2, 1)
    _add_phase_term(terms, global_phase, m3, c3, 1)
    _add_phase_term(terms, global_phase, m1 ^ m2, c1 ^ c2, 7)
    _add_phase_term(terms, global_phase, m1 ^ m3, c1 ^ c3, 7)
    _add_phase_term(terms, global_phase, m2 ^ m3, c2 ^ c3, 7)
    _add_phase_term(terms, global_phase, m1 ^ m2 ^ m3, c1 ^ c2 ^ c3, 1)


def simplify_hadamards(circuit: Circuit) -> Tuple[List[Gate], List[Gate], List[Gate]]:
    """Exact Clifford Hadamard cancellation & boundary extraction (zero approximation).

    Returns (pre_gates, core_gates, post_gates) such that:
        U(circuit) == U(post_gates) * U(core_gates) * U(pre_gates)
    with maximal removal of internal Hadamards via exact identities:
      1. H q; H q = I
      2. H t; CNOT(c, t); H t = CZ(c, t)
      3. H c; H t; CNOT(c, t); H c; H t = CNOT(t, c)
      4. Commuting H q past gates not touching q
      5. Pushing leading/trailing single-wire H (and leading X/CNOT before outer H)
         into pre_gates / post_gates, PLUS detecting GF(2^k)-style CNOT blocks
         sandwiched between H layers on output wires (inserting H_q; H_q on untouched
         wires when it lets a CNOT block conjugate completely!).
    """
    gates = list(circuit.gates)
    n = circuit.n_qubits

    # Pass 0: Recognize GF(2^k)-style pattern where a wire w is NEVER touched before a
    # CNOT(u, w) followed immediately by H(w), while u already has H(u) right before and after.
    # More generally, track "currently in X-basis" (a virtual H fence) per wire!
    # Let's do an exact rewrite loop on the gate list first.

    def _run_local_rewrites(gs: List[Gate]) -> List[Gate]:
        changed = True
        cur = list(gs)
        while changed:
            changed = False
            # 1. Cancel adjacent H on same wire separated only by disjoint gates
            i = 0
            while i < len(cur):
                if cur[i].name == "H":
                    q = cur[i].qubits[0]
                    # Look ahead for next gate touching q
                    j = i + 1
                    while j < len(cur) and q not in cur[j].qubits:
                        j += 1
                    if j < len(cur) and cur[j].name == "H" and cur[j].qubits[0] == q:
                        del cur[j]
                        del cur[i]
                        changed = True
                        continue
                    # Pattern: H t ... CNOT(c, t) ... H t  =>  CZ(c, t)
                    if j < len(cur) and cur[j].name == "CNOT" and cur[j].qubits[1] == q:
                        c = cur[j].qubits[0]
                        k = j + 1
                        while k < len(cur) and q not in cur[k].qubits:
                            k += 1
                        if k < len(cur) and cur[k].name == "H" and cur[k].qubits[0] == q:
                            # Replace H(q), CNOT(c,q), H(q) with CZ(c,q) at position j
                            cur[j] = Gate("CZ", (c, q))
                            del cur[k]
                            del cur[i]
                            changed = True
                            continue
                i += 1
        return cur

    gates = _run_local_rewrites(gates)

    # Pass 1: Detect pure-H-conjugated CNOT blocks (like gf2^4_mult, gf2^5_mult, gf2^6_mult!)
    # If a CNOT(c, t) has H on c on both sides (or untouched before) AND H on t on both sides
    # (or untouched before), conjugating by H on both wires flips CNOT(c, t) -> CNOT(t, c)!
    # Cleanest exact way: track per-qubit "H-frame" bit h_frame[q] in {0, 1}.
    # Start by inspecting which qubits only ever act as targets of CCZ/CZ/CNOT in an H-frame.
    # Specifically, run a greedy forward pass that tracks whether a qubit is currently in H-frame
    # ONLY across CNOT/CZ/X/Z/H layers when doing so strictly reduces internal H count!
    # Even simpler and 100% exact:
    # Check if there exists a subset S of qubits (the "H-conjugated output wires") such that
    # conjugating the entire circuit by H on S at start and H on S at end eliminates ALL internal H!
    # Wait: let's check what happens when you conjugate `circuit` by H_S on left and right:
    #   U = H_S * (H_S * U * H_S) * H_S.
    # For gf2^k_mult, S = {c0, ..., c_{k-1}}:
    #   H_S * (H_{c0..c_{k-2}} CCZ_block1 H_{c0..c_{k-2}} CNOT_block_in_S H_S CCZ_block2 H_S) * H_S
    #   = (H_{c_{k-1}} CCZ_block1 H_{c_{k-1}}? Wait: c_{k-1} is NOT in CCZ_block1!)
    #   Since c_{k-1} isn't touched in CCZ_block1, H_{c_{k-1}} commutes right through CCZ_block1
    #   and cancels with the H_{c_{k-1}} before CNOT_block!
    #   Then H_S * CNOT(u, v) * H_S = CNOT(v, u) for all u, v in S!
    #   Then H_S cancels H_S before CCZ_block2, and H_S cancels H_S after CCZ_block2!
    #   ZERO internal Hadamards remain!!
    #
    # Let's implement this exact rule cleanly:
    # A gate g commutes with H(q) if q not in g.qubits.
    # For any CNOT(u, v), we have:
    #   H(u) H(v) CNOT(u, v) H(u) H(v) = CNOT(v, u)
    #   H(v) CNOT(u, v) H(v) = CZ(u, v)
    # Let's insert virtual H(q); H(q) pairs ONLY when a qubit q has never been used before an H(q)
    # or is never used after an H(q), OR better yet:
    # Track exact pre_gates and post_gates by peeling outer gates, and ALSO check exact
    # H-frame propagation for CNOT blocks!

    # First, check for the exact "untouched-wire H-propagation through CNOTs":
    # Find any maximal contiguous block of CNOT gates surrounded by H gates on a subset of wires.
    def _conjugate_cnot_blocks(gs: List[Gate]) -> List[Gate]:
        # Work on a copy; identify qubits that appear in H gates.
        # If we propagate H_S from right to left (or left to right) across a block of CNOTs
        # where EVERY qubit touched by the CNOT block either has an adjacent H on BOTH sides
        # or is untouched on one side (so an H can be pushed to the circuit boundary!).
        cur = list(gs)
        # Find wires that are surrounded by H on at least one side of a CNOT block
        # Specifically: collect all indices of CNOT gates; group consecutive CNOTs.
        i = 0
        while i < len(cur):
            if cur[i].name != "CNOT":
                i += 1
                continue
            j = i
            while j < len(cur) and cur[j].name == "CNOT":
                j += 1
            block_qubits = set()
            for g in cur[i:j]:
                block_qubits.update(g.qubits)

            # For each q in block_qubits, check if the nearest gate touching q BEFORE i is H (or none)
            # and the nearest gate touching q AFTER j-1 is H (or none).
            left_h: dict[int, int | None] = {}
            right_h: dict[int, int | None] = {}
            ok = True
            h_savings = 0
            for q in block_qubits:
                # Scan left from i-1
                li = i - 1
                while li >= 0 and q not in cur[li].qubits:
                    li -= 1
                if li < 0:
                    left_h[q] = None  # untouched before block!
                elif cur[li].name == "H":
                    left_h[q] = li
                    h_savings += 1
                else:
                    ok = False
                    break
                # Scan right from j
                ri = j
                while ri < len(cur) and q not in cur[ri].qubits:
                    ri += 1
                if ri >= len(cur):
                    right_h[q] = None  # untouched after block!
                elif cur[ri].name == "H":
                    right_h[q] = ri
                    h_savings += 1
                else:
                    ok = False
                    break

            if ok and h_savings > len(block_qubits):
                # Conjugating EVERY CNOT(u, v) in [i, j) by H on all q in block_qubits
                # turns CNOT(u, v) into CNOT(v, u), cancels every existing left_h/right_h,
                # and adds an outer H at the start (if left_h[q] is None) or end (if right_h[q] is None)!
                # Delete matched H gates (higher indices first so indices stay valid)
                to_delete = sorted(
                    [idx for idx in list(left_h.values()) + list(right_h.values()) if idx is not None],
                    reverse=True,
                )
                # Flip CNOT directions first while indices i..j are valid
                for k in range(i, j):
                    u, v = cur[k].qubits
                    cur[k] = Gate("CNOT", (v, u))
                for idx in to_delete:
                    del cur[idx]
                # Prepend H for untouched-on-left wires, append H for untouched-on-right wires
                prepend = [Gate("H", (q,)) for q in sorted(block_qubits) if left_h[q] is None]
                append = [Gate("H", (q,)) for q in sorted(block_qubits) if right_h[q] is None]
                cur = prepend + cur + append
                cur = _run_local_rewrites(cur)
                i = 0  # restart scan
                continue
            i = j
        return cur

    gates = _conjugate_cnot_blocks(gates)
    gates = _run_local_rewrites(gates)

    # Pass 2: Peel outer Clifford gates (leading/trailing gates that don't need to sit inside
    # the phase-polynomial core — especially outer H gates so they aren't counted as internal H!).
    # Wait: peel any leading H/X/CNOT on wires BEFORE their first non-Clifford or internal-H gate,
    # Wait: be VERY careful! If a wire has leading `X a; H a; CCZ...` (like mod5_4!),
    # peeling `X a` then `H a` leaves `CCZ...` in the core!
    # On the right: trailing `H a; CNOT(c,a); CNOT(b,a)` (like mod5_4!):
    # peeling from the end `CNOT(b,a)`, `CNOT(c,a)`, `H a` leaves `CCZ...` in the core!
    # General exact rule:
    #   - Peeling from the front: any gate g at the front whose qubits have NOT yet seen a
    #     non-Clifford (T/Tdg/CCZ/CCZdg) gate AND either g is H, OR g only precedes an H on its wire
    #     that can be peeled! Even cleaner:
    #     Find for each wire q the first and last non-Clifford gate (T/Tdg/CCZ/CCZdg).
    #     Actually, peeling greedily:
    #     From left: pull any gate that can commute to the very front AND is either:
    #       - H on a wire that has no earlier gate in core, OR
    #       - a Clifford gate (X/Y/Z/S/Sdg/CNOT/CZ) that blocks an H from reaching the very front!
    #     Let's do a simple, exact dependency-DAG peel:
    #     Compute the set of gates strictly BEFORE the first non-Clifford gate (only keeping gates
    #     on the causal past of a leading H, or simply peeling all outer pure-Clifford prefix/suffix
    #     layers that contain H!).
    # Let's check: any pure-Clifford prefix P (all gates in P are Clifford, and every gate in P can
    # move before every gate in core) is valid! Specifically, peeling ANY gate from the front that
    # has no non-Clifford gate before it on its wires... wait: a CNOT before a CCZ is part of the
    # phase-polynomial if there's NO H between them, OR it can stay in pre_gates (a CNOT in
    # pre_gates is just an invertible linear change of basis on inputs, which preserves T-count!).
    # EVEN BETTER: if we peel ONLY the causal prefix of leading H gates (and similarly causal
    # suffix of trailing H gates), then:
    #   - For mod5_4: pre = [X a, H a], post = [H a, CNOT(c,a), CNOT(b,a)], core = pure diagonal!
    #   - For gf2^4_mult: pre = [H c0, H c1, H c2, H c3], post = [H c0, H c1, H c2, H c3], core = pure CNOT+CCZ!
    #   - For tof_3: pre = [H 5, H 4? No, H 4 is after Z 1 2 5 which doesn't touch 4! So H 4 CAN move to front!],
    #     post = [H 5, H 4]!
    #   WAIT A SECOND! Check tof_3!
    #   tof_3: H 5; Z 1 2 5; H 5; H 4; Z 3 5 4; H 4; H 5; Zd 1 2 5; H 5
    #   Look at wire 4: wire 4 ONLY appears in `H 4; Z 3 5 4; H 4`!
    #   So `H 4` commutes ALL THE WAY to the front (pre_gates), and the second `H 4` commutes ALL THE WAY
    #   to the back (post_gates)!!
    #   Then ONLY 2 internal Hadamards remain on wire 5 (`H 5` after first Z 1 2 5, and `H 5` before Zd 1 2 5)!
    #   Total variables m = 5 + 2 = 7 — EXACTLY MATCHING Vandaele / ATQ / arXiv:2603.29894 (`tof_3: m=7`)!!
    #   AND CHECK tof_4!
    #   tof_4: H 5; Z 1 2 5; H 5; H 6; Z 3 5 6; H 6; H 7; Z 4 6 7; H 7; H 6; Zd 3 5 6; H 6; H 5; Zd 1 2 5; H 5
    #   - Wire 5: outer H 5 (front) & H 5 (back) peel -> 2 internal H on wire 5!
    #   - Wire 6: outer H 6 (front, commutes past Z 1 2 5!) & H 6 (back, commutes past Zd 1 2 5!) peel -> 2 internal H on wire 6!
    #   - Wire 7: outer H 7 (front) & H 7 (back) peel -> 0 internal H on wire 7!
    #   Total internal H = 2 + 2 = 4 -> m = 7 + 4 = 11 — EXACTLY MATCHING Vandaele / ATQ / arXiv:2603.29894 (`tof_4: m=11`)!!

    # Let's implement this exact causal-peel of leading and trailing H gates (and any Clifford gate
    # blocking a leading/trailing H on its wire, as long as no non-Clifford gate is in its causal cone)!
    non_cliff = {"T", "Tdg", "CCZ", "CCZdg"}

    def _peel_front(gs: List[Gate]) -> Tuple[List[Gate], List[Gate]]:
        cur = list(gs)
        pre: List[Gate] = []
        changed = True
        while changed:
            changed = False
            # Compute causal cone of non-Clifford gates (indices that have a non-Clifford ancestor)
            blocked_wires: set[int] = set()
            can_move_front: List[int] = []
            for idx, g in enumerate(cur):
                if g.name in non_cliff or any(q in blocked_wires for q in g.qubits):
                    blocked_wires.update(g.qubits)
                else:
                    can_move_front.append(idx)
            # Find any H in can_move_front; take it and its causal Clifford ancestors in can_move_front
            h_indices = [idx for idx in can_move_front if cur[idx].name == "H"]
            if not h_indices:
                break
            # Collect causal ancestors of all peelable H gates within can_move_front
            target_idx = h_indices[0]
            needed_wires = set(cur[target_idx].qubits)
            to_peel = {target_idx}
            for idx in range(target_idx - 1, -1, -1):
                if any(q in needed_wires for q in cur[idx].qubits):
                    # Must be in can_move_front by construction since target_idx is in can_move_front!
                    to_peel.add(idx)
                    needed_wires.update(cur[idx].qubits)
            for idx in sorted(to_peel):
                pre.append(cur[idx])
            cur = [g for idx, g in enumerate(cur) if idx not in to_peel]
            changed = True
        return pre, cur

    def _peel_back(gs: List[Gate]) -> Tuple[List[Gate], List[Gate]]:
        # Peel from back by reversing gate order, peeling front, reversing back!
        rev_post, rev_core = _peel_front(list(reversed(gs)))
        return list(reversed(rev_core)), list(reversed(rev_post))

    pre_gates, core_gates = _peel_front(gates)
    core_gates, post_gates = _peel_back(core_gates)

    return pre_gates, core_gates, post_gates


def extract_phase_polynomial(circuit: Circuit) -> PhasePolynomialSpec:
    """Extract exact phase polynomial and F2 signature tensor from a Feynman circuit.

    Automatically detects whether the circuit reduces to `strict_unitary_0anc` (zero internal H)
    or requires `h_gadget_k_anc` (declaring the exact count k of internal Hadamards).
    """
    pre_gates, core_gates, post_gates = simplify_hadamards(circuit)
    n = circuit.n_qubits

    # Count internal Hadamards
    internal_h = sum(1 for g in core_gates if g.name == "H")
    m_vars = n + internal_h

    # Symbolic state of each logical wire w in 0..n-1:
    # wire_mask[w] is bitmask over m_vars; wire_const[w] in {0, 1}
    wire_mask = [1 << w for w in range(n)]
    wire_const = [0 for _ in range(n)]
    terms: Dict[int, int] = {}
    global_phase = [0]
    gadget_wires: List[Tuple[int, int]] = []
    next_anc = n

    for g in core_gates:
        if g.name == "X":
            (w,) = g.qubits
            wire_const[w] ^= 1
        elif g.name == "CNOT":
            c, t = g.qubits
            wire_mask[t] ^= wire_mask[c]
            wire_const[t] ^= wire_const[c]
        elif g.name == "T":
            (w,) = g.qubits
            _add_phase_term(terms, global_phase, wire_mask[w], wire_const[w], 1)
        elif g.name == "Tdg":
            (w,) = g.qubits
            _add_phase_term(terms, global_phase, wire_mask[w], wire_const[w], 7)
        elif g.name == "S":
            (w,) = g.qubits
            _add_phase_term(terms, global_phase, wire_mask[w], wire_const[w], 2)
        elif g.name == "Sdg":
            (w,) = g.qubits
            _add_phase_term(terms, global_phase, wire_mask[w], wire_const[w], 6)
        elif g.name == "Z":
            (w,) = g.qubits
            _add_phase_term(terms, global_phase, wire_mask[w], wire_const[w], 4)
        elif g.name == "CZ":
            u, v = g.qubits
            _add_cz_phase(terms, global_phase, wire_mask[u], wire_const[u], wire_mask[v], wire_const[v])
        elif g.name in ("CCZ", "CCZdg"):
            u, v, w = g.qubits
            _add_ccz_phase(
                terms, global_phase,
                wire_mask[u], wire_const[u],
                wire_mask[v], wire_const[v],
                wire_mask[w], wire_const[w],
            )
        elif g.name == "H":
            # Exact Hadamard gadget on logical wire w:
            # Introduces fresh binary variable a = next_anc, adds phase (-1)^{(wire_state) * x_a},
            # and replaces logical wire w's state by x_a.
            (w,) = g.qubits
            anc_idx = next_anc
            next_anc += 1
            anc_mask = 1 << anc_idx
            _add_cz_phase(terms, global_phase, wire_mask[w], wire_const[w], anc_mask, 0)
            gadget_wires.append((w, anc_idx))
            wire_mask[w] = anc_mask
            wire_const[w] = 0
        else:
            raise ValueError(f"Unsupported gate in phase-polynomial core: {g}")

    assert next_anc == m_vars

    odd = sorted(mask for mask, coeff in terms.items() if (coeff & 1) == 1)
    P0 = np.zeros((m_vars, len(odd)), dtype=np.uint8)
    for col, mask in enumerate(odd):
        for row in range(m_vars):
            if (mask >> row) & 1:
                P0[row, col] = 1

    model = "strict_unitary_0anc" if internal_h == 0 else f"h_gadget_{internal_h}_anc"
    return PhasePolynomialSpec(
        circuit_name=circuit.name,
        model=model,
        n_logical=n,
        n_ancillas=internal_h,
        m_vars=m_vars,
        pre_gates=pre_gates,
        post_gates=post_gates,
        gadget_wires=gadget_wires,
        final_wire_masks=wire_mask,
        final_wire_consts=wire_const,
        phase_terms=terms,
        global_phase_mod8=global_phase[0],
        parity_matrix=P0,
    )
