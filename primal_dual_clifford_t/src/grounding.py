"""Layer 3 Adversarial Grounding Gate: anti-gaming strict circuit-model audit +
two independent equivalence checkers (statevector / exact path-sum + PyZX ZX-calculus)."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Optional, Tuple
import numpy as np
import pyzx as zx

from qc_parser import Circuit, Gate, parse_qc_file, parse_qasm2_file
from phase_poly import PhasePolynomialSpec, _add_phase_term, _add_cz_phase
from verifier import (
    apply_circuit_to_statevector,
    apply_gadgetized_core_to_statevector,
    compute_monomial_coeffs_mod8,
)


@dataclass
class GroundingVerdict:
    passed: bool
    model: str
    declared_t_count: int
    parsed_qasm_t_count: int
    parsed_qasm_qubits: int
    declared_ancillas: int
    statevector_check: str
    pyzx_check: str
    details: str = ""


STATEVECTOR_ATOL = 1e-9


def _up_to_global_phase_close(v1: np.ndarray, v2: np.ndarray, atol: float = STATEVECTOR_ATOL) -> Tuple[bool, float]:
    """Check if complex vectors v1, v2 satisfy v1 == e^{i theta} v2."""
    n1 = float(np.linalg.norm(v1))
    n2 = float(np.linalg.norm(v2))
    if abs(n1 - n2) > atol:
        return False, abs(n1 - n2)
    if n1 < atol:
        return True, 0.0
    # Find largest entry of v1 to fix phase
    k = int(np.argmax(np.abs(v1)))
    if abs(v2[k]) < atol:
        return False, float(abs(v1[k]))
    phase = v1[k] / v2[k]
    if abs(abs(phase) - 1.0) > atol:
        return False, float(abs(abs(phase) - 1.0))
    err = float(np.max(np.abs(v1 - phase * v2)))
    return err <= atol, err


def _pyzx_gate_qubits(g) -> Tuple[int, ...]:
    qs = []
    if hasattr(g, "control") and g.control is not None:
        qs.append(g.control)
    if hasattr(g, "target") and g.target is not None:
        qs.append(g.target)
    return tuple(qs)


def _pyzx_gate_stream_anf(c: zx.Circuit) -> Tuple[bool, dict, str]:
    """Independent canonical Boolean ANF + affine map evaluator operating directly on
    PyZX's parsed zx.Circuit gate objects (zero shared parser state with qc_parser.py!)."""
    n = c.qubits
    allowed_names = {"HAD", "NOT", "Z", "S", "T", "CNOT", "CZ", "ZPhase"}
    for g in c.gates:
        if g.name not in allowed_names:
            return False, {}, f"Disallowed PyZX gate '{g.name}'"
        if g.name == "ZPhase":
            if (g.phase * 4) % 1 != 0:
                return False, {}, f"Non-Clifford+T ZPhase angle {g.phase}"

    has_had = any(g.name == "HAD" for g in c.gates)
    if has_had:
        gates = list(c.gates)
        pre_h = set()
        touched = set()
        kept_pre = []
        for g in gates:
            qs = _pyzx_gate_qubits(g)
            if g.name == "HAD" and qs[0] not in touched:
                pre_h.add(qs[0])
            else:
                touched.update(qs)
                kept_pre.append(g)
        post_h = set()
        touched_back = set()
        kept = []
        for g in reversed(kept_pre):
            qs = _pyzx_gate_qubits(g)
            if g.name == "HAD" and qs[0] not in touched_back:
                post_h.add(qs[0])
            else:
                touched_back.update(qs)
                kept.append(g)
        kept.reverse()
        if any(g.name == "HAD" for g in kept):
            return False, {}, "Internal HAD remains in PyZX stream (not pure outer-H)"
        core_gates = kept
    else:
        pre_h = set()
        post_h = set()
        core_gates = list(c.gates)

    wmask = [1 << i for i in range(n)]
    wconst = [0 for _ in range(n)]
    lin = np.zeros(n, dtype=np.int64)
    quad = np.zeros((n, n), dtype=np.int64)
    cub = np.zeros((n, n, n), dtype=np.uint8)

    def add_parity_phase(mask: int, const: int, coeff: int) -> None:
        c8 = coeff % 8
        if c8 == 0 or mask == 0:
            return
        if const:
            c8 = (-c8) % 8
        bits = [i for i in range(n) if (mask >> i) & 1]
        k = len(bits)
        for ia in range(k):
            a = bits[ia]
            lin[a] = (lin[a] + c8) % 8
            for ib in range(ia + 1, k):
                b = bits[ib]
                quad[a, b] = (quad[a, b] - 2 * c8) % 8
                if c8 & 1:
                    for ic in range(ib + 1, k):
                        cub[a, b, bits[ic]] ^= 1

    for g in core_gates:
        if g.name == "NOT":
            wconst[g.target] ^= 1
        elif g.name == "CNOT":
            wmask[g.target] ^= wmask[g.control]
            wconst[g.target] ^= wconst[g.control]
        elif g.name == "T":
            coeff = 7 if g.adjoint else 1
            add_parity_phase(wmask[g.target], wconst[g.target], coeff)
        elif g.name == "S":
            coeff = 6 if g.adjoint else 2
            add_parity_phase(wmask[g.target], wconst[g.target], coeff)
        elif g.name == "Z":
            add_parity_phase(wmask[g.target], wconst[g.target], 4)
        elif g.name == "ZPhase":
            coeff = int(round(float(g.phase) * 4)) % 8
            add_parity_phase(wmask[g.target], wconst[g.target], coeff)
        elif g.name == "CZ":
            u, v = g.control, g.target
            if wconst[u]:
                add_parity_phase(wmask[v], 0, 4)
            if wconst[v]:
                add_parity_phase(wmask[u], 0, 4)
            add_parity_phase(wmask[u], 0, 2)
            add_parity_phase(wmask[v], 0, 2)
            add_parity_phase(wmask[u] ^ wmask[v], 0, 6)
        else:
            return False, {}, f"Unexpected gate in core: {g.name}"

    return True, {
        "pre_h": pre_h,
        "post_h": post_h,
        "wmask": wmask,
        "wconst": wconst,
        "lin": lin % 8,
        "quad": quad % 8,
        "cub": cub,
    }, "ok"


def _check_pyzx_unitary_equiv(
    orig_qasm_str: str,
    opt_qasm_str: str,
    n_qubits: int,
    expected_t: int,
    spec: PhasePolynomialSpec,
) -> Tuple[bool, str]:
    """Independent Equivalence Checker #2 via PyZX parser, gate audit, and tensor or symbolic comparison."""
    c_orig = zx.Circuit.from_qasm(orig_qasm_str)
    c_opt = zx.Circuit.from_qasm(opt_qasm_str)
    if c_orig.qubits != c_opt.qubits or c_opt.qubits != n_qubits:
        return False, f"PyZX qubit count mismatch: {c_orig.qubits} vs {c_opt.qubits}"

    pyzx_t = int(c_opt.tcount())
    if pyzx_t != expected_t:
        return False, f"PyZX independent tcount={pyzx_t} != claimed {expected_t}"

    # Method A: numerical tensor comparison for small n <= 9
    if n_qubits <= 9:
        ok = bool(zx.compare_tensors(c_orig, c_opt, preserve_scalar=False))
        return ok, f"pyzx.tcount={pyzx_t}; pyzx.compare_tensors(numerical, up to scalar, n={n_qubits})={ok}"

    # Method B: ZX-diagram adjoint reduction (only when graph is small enough that full_reduce is fast)
    n_interior = -1
    if n_qubits <= 20 and (len(c_orig.gates) + len(c_opt.gates)) <= 1200:
        comb = c_orig.adjoint()
        comb.add_circuit(c_opt)
        g = comb.to_graph()
        zx.full_reduce(g)
        inputs = g.inputs()
        outputs = g.outputs()
        n_interior = g.num_vertices() - len(inputs) - len(outputs)
        if n_interior == 0:
            all_id = True
            for i_v, o_v in zip(inputs, outputs):
                nbrs = list(g.neighbors(i_v))
                if nbrs != [o_v] or g.edge_type(g.edge(i_v, o_v)) != zx.EdgeType.SIMPLE:
                    all_id = False
                    break
            if all_id:
                return True, f"pyzx.tcount={pyzx_t}; pyzx.full_reduce(orig^dag * opt) == EXACT_IDENTITY (n={n_qubits})"

    # Method C: Complete independent PyZX-parsed gate-stream ANF canonical check
    # (pyzx.full_reduce lacks Reed-Muller 4-cube rules and is incomplete on TODD rewrites)
    ok_opt, anf_opt, err_opt = _pyzx_gate_stream_anf(c_opt)
    if not ok_opt:
        return False, f"PyZX full_reduce incomplete ({n_interior} spiders) & ANF failed: {err_opt}"

    if spec.n_ancillas > 0:
        ok_orig, anf_orig, err_orig = _pyzx_gate_stream_anf(c_orig)
        if not ok_orig:
            return False, f"PyZX orig core ANF failed: {err_orig}"
        same = (
            anf_opt["wmask"] == anf_orig["wmask"]
            and anf_opt["wconst"] == anf_orig["wconst"]
            and bool(np.array_equal(anf_opt["lin"], anf_orig["lin"]))
            and bool(np.array_equal(anf_opt["quad"], anf_orig["quad"]))
            and bool(np.array_equal(anf_opt["cub"], anf_orig["cub"]))
        )
        return same, f"pyzx.tcount={pyzx_t}; PyZX-parsed ANF exact match={same} (n={n_qubits}, RM spiders={n_interior})"
    else:
        lin_t, quad_t, cub_t = compute_monomial_coeffs_mod8(spec.phase_terms, n_qubits)
        expected_pre_h = {gt.qubits[0] for gt in spec.pre_gates if gt.name == "H"}
        expected_post_h = {gt.qubits[0] for gt in spec.post_gates if gt.name == "H"}
        same = (
            anf_opt["pre_h"] == expected_pre_h
            and anf_opt["post_h"] == expected_post_h
            and anf_opt["wmask"] == spec.final_wire_masks
            and anf_opt["wconst"] == spec.final_wire_consts
            and bool(np.array_equal(anf_opt["lin"], lin_t))
            and bool(np.array_equal(anf_opt["quad"], quad_t))
            and bool(np.array_equal(anf_opt["cub"], cub_t))
        )
        return same, f"pyzx.tcount={pyzx_t}; PyZX-parsed ANF+outerH exact match={same} (n={n_qubits}, RM spiders={n_interior})"


def _build_original_diagonal_core_circuit(spec: PhasePolynomialSpec) -> Circuit:
    """Build the unoptimized m-qubit diagonal core circuit directly from spec.phase_terms
    (purely for independent PyZX cross-checking of H-gadgetized cores)."""
    gates = []
    # Decompose every term coeff * parity(mask, x) mod 8 via CNOT ladder -> phase gate -> uncompute ladder
    for mask, coeff in sorted(spec.phase_terms.items()):
        c = coeff % 8
        if c == 0 or mask == 0:
            continue
        bits = [i for i in range(spec.m_vars) if (mask >> i) & 1]
        tgt = bits[-1]
        ladder = []
        for b in bits[:-1]:
            ladder.append(Gate("CNOT", (b, tgt)))
        gates.extend(ladder)
        # Apply omega^c on tgt
        phase_ops = {
            1: ["T"],
            2: ["S"],
            3: ["S", "T"],
            4: ["Z"],
            5: ["Z", "T"],
            6: ["Sdg"],
            7: ["Tdg"],
        }
        for op in phase_ops[c]:
            gates.append(Gate(op, (tgt,)))
        gates.extend(reversed(ladder))
    qnames = [f"q{i}" for i in range(spec.n_logical)] + [f"anc{k}" for k in range(spec.n_ancillas)]
    return Circuit(name=f"{spec.circuit_name}_orig_core", qubit_names=qnames, gates=gates)


def run_grounding_gate(
    orig_qc_path: Path,
    spec: PhasePolynomialSpec,
    emitted_qasm_path: Path,
    claimed_t_count: int,
    n_random_states: int = 8,
) -> GroundingVerdict:
    """Run all Layer 3 Anti-Gaming Grounding checks on an emitted .qasm file on disk."""
    if n_random_states < 0:
        raise ValueError("n_random_states must be nonnegative")
    orig_circ = parse_qc_file(orig_qc_path)

    # Check 1: Strict re-parse of emitted QASM from disk (blocks hidden gates/ancillas/measurements!)
    try:
        parsed_opt = parse_qasm2_file(emitted_qasm_path)
    except Exception as exc:
        return GroundingVerdict(
            passed=False,
            model=spec.model,
            declared_t_count=claimed_t_count,
            parsed_qasm_t_count=-1,
            parsed_qasm_qubits=-1,
            declared_ancillas=spec.n_ancillas,
            statevector_check="SKIPPED",
            pyzx_check="SKIPPED",
            details=f"Strict QASM parse failed: {exc}",
        )

    parsed_t = parsed_opt.t_count_raw()
    if parsed_t != claimed_t_count:
        return GroundingVerdict(
            passed=False,
            model=spec.model,
            declared_t_count=claimed_t_count,
            parsed_qasm_t_count=parsed_t,
            parsed_qasm_qubits=parsed_opt.n_qubits,
            declared_ancillas=spec.n_ancillas,
            statevector_check="FAILED_COUNT",
            pyzx_check="SKIPPED",
            details=f"T-count mismatch: claimed {claimed_t_count}, emitted QASM has {parsed_t}",
        )

    expected_qubits = spec.n_logical if spec.n_ancillas == 0 else spec.m_vars
    if parsed_opt.n_qubits != expected_qubits:
        return GroundingVerdict(
            passed=False,
            model=spec.model,
            declared_t_count=claimed_t_count,
            parsed_qasm_t_count=parsed_t,
            parsed_qasm_qubits=parsed_opt.n_qubits,
            declared_ancillas=spec.n_ancillas,
            statevector_check="FAILED_QUBITS",
            pyzx_check="SKIPPED",
            details=f"Qubit count mismatch for model {spec.model}: expected {expected_qubits}, got {parsed_opt.n_qubits}",
        )

    # Check 2: Independent Verifier #1 (numerical statevectors or symbolic core equivalence)
    rng = np.random.default_rng(1337)
    sv_ok = True
    sv_msg = ""

    if spec.n_ancillas == 0:
        n = spec.n_logical
        if n <= 10:
            # Compare each basis output up to phase, then check relative phases on four dense samples.
            max_err = 0.0
            for b in range(1 << n):
                ket = np.zeros(1 << n, dtype=np.complex128)
                ket[b] = 1.0
                v1 = apply_circuit_to_statevector(orig_circ, ket)
                v2 = apply_circuit_to_statevector(parsed_opt, ket)
                ok, err = _up_to_global_phase_close(v1, v2)
                max_err = max(max_err, err)
                if not ok:
                    sv_ok = False
                    sv_msg = f"Basis state |{b}> mismatch (err={err:.2e}, atol={STATEVECTOR_ATOL:g})"
                    break
            if sv_ok:
                # Also check 4 random dense superpositions to catch relative phase errors between basis states!
                for trial in range(4):
                    psi = rng.normal(size=1 << n) + 1j * rng.normal(size=1 << n)
                    psi /= np.linalg.norm(psi)
                    v1 = apply_circuit_to_statevector(orig_circ, psi)
                    v2 = apply_circuit_to_statevector(parsed_opt, psi)
                    ok, err = _up_to_global_phase_close(v1, v2)
                    max_err = max(max_err, err)
                    if not ok:
                        sv_ok = False
                        sv_msg = f"Random superposition {trial} mismatch (err={err:.2e}, atol={STATEVECTOR_ATOL:g})"
                        break
            if sv_ok:
                sv_msg = f"Numerical statevector (all {1<<n} basis states up to per-state phase + 4 Haar superpositions, atol={STATEVECTOR_ATOL:g}, max_err={max_err:.2e})"
        elif n <= 16:
            # Random dense Haar superpositions on full 2^n statevector (each tests ALL 2^n amplitudes simultaneously!)
            max_err = 0.0
            for trial in range(n_random_states):
                psi = rng.normal(size=1 << n) + 1j * rng.normal(size=1 << n)
                psi /= np.linalg.norm(psi)
                v1 = apply_circuit_to_statevector(orig_circ, psi)
                v2 = apply_circuit_to_statevector(parsed_opt, psi)
                ok, err = _up_to_global_phase_close(v1, v2)
                max_err = max(max_err, err)
                if not ok:
                    sv_ok = False
                    sv_msg = f"Haar superposition {trial} mismatch (err={err:.2e}, atol={STATEVECTOR_ATOL:g})"
                    break
            if n_random_states == 0:
                sv_msg = "Numerical statevector skipped (zero random states requested)"
            elif sv_ok:
                sv_msg = f"Numerical statevector (n={n}, {n_random_states} Haar superpositions, atol={STATEVECTOR_ATOL:g}, max_err={max_err:.2e})"
        else:
            sv_msg = f"Statevector skipped for n={n}>16. See the PyZX verdict."
    else:
        # Compare sampled logical states after gadget postselection for m <= 15.
        if spec.m_vars <= 15:
            n = spec.n_logical
            max_err = 0.0
            sample_count = min(4, n_random_states)
            for trial in range(sample_count):
                psi = rng.normal(size=1 << n) + 1j * rng.normal(size=1 << n)
                psi /= np.linalg.norm(psi)
                v1 = apply_circuit_to_statevector(orig_circ, psi)
                v2 = apply_gadgetized_core_to_statevector(spec, parsed_opt, psi)
                ok, err = _up_to_global_phase_close(v1, v2)
                max_err = max(max_err, err)
                if not ok:
                    sv_ok = False
                    sv_msg = f"H-gadget logical Haar trial {trial} mismatch (err={err:.2e}, atol={STATEVECTOR_ATOL:g})"
                    break
            if sample_count == 0:
                sv_msg = "Numerical H-gadget statevector skipped (zero random states requested)"
            elif sv_ok:
                sv_msg = f"Numerical H-gadget statevector (n={n}, m={spec.m_vars}, {sample_count} Haar states, atol={STATEVECTOR_ATOL:g}, max_err={max_err:.2e})"
        else:
            # Verify emitted QASM diagonal core computes the EXACT target mod-8 phase & identity linear map
            # by simulating the emitted QASM symbolically in the {CNOT, T, Tdg, S, Sdg, Z, CZ} algebra!
            ok_sym, sym_msg = verify_diagonal_qasm_symbolically(parsed_opt, spec)
            sv_ok = ok_sym
            sv_msg = sym_msg

    # Check 3: Independent Verifier #2 (PyZX ZX-Calculus Verification)
    opt_qasm_text = emitted_qasm_path.read_text(encoding="utf-8")
    if spec.n_ancillas == 0:
        orig_qasm_text = orig_circ.to_qasm2()
        pyzx_ok, pyzx_msg = _check_pyzx_unitary_equiv(orig_qasm_text, opt_qasm_text, spec.n_logical, claimed_t_count, spec)
    else:
        orig_core_qasm = _build_original_diagonal_core_circuit(spec).to_qasm2()
        pyzx_ok, pyzx_msg = _check_pyzx_unitary_equiv(orig_core_qasm, opt_qasm_text, spec.m_vars, claimed_t_count, spec)

    passed = sv_ok and pyzx_ok
    return GroundingVerdict(
        passed=passed,
        model=spec.model,
        declared_t_count=claimed_t_count,
        parsed_qasm_t_count=parsed_t,
        parsed_qasm_qubits=parsed_opt.n_qubits,
        declared_ancillas=spec.n_ancillas,
        statevector_check=sv_msg,
        pyzx_check=pyzx_msg,
        details="GROUNDED" if passed else f"FAILED (sv={sv_ok}, pyzx={pyzx_ok})",
    )


def verify_diagonal_qasm_symbolically(core_circ: Circuit, spec: PhasePolynomialSpec) -> Tuple[bool, str]:
    """Exact algebraic symbolic verification of an arbitrary-size m-qubit {CNOT, T, Tdg, S, Sdg, Z, CZ}
    diagonal core circuit against spec.phase_terms (checks BOTH final linear map == I AND exact
    monomial-by-monomial mod-8 phase polynomial equality over all 2^m inputs!).
    """
    from phase_poly import _add_phase_term, _add_cz_phase
    from verifier import compute_monomial_coeffs_mod8

    m = spec.m_vars
    if core_circ.n_qubits != m:
        return False, f"Core qubit count {core_circ.n_qubits} != {m}"

    wire_mask = [1 << i for i in range(m)]
    terms: Dict[int, int] = {}
    gphase = [0]
    for g in core_circ.gates:
        if g.name == "CNOT":
            c, t = g.qubits
            wire_mask[t] ^= wire_mask[c]
        elif g.name == "T":
            _add_phase_term(terms, gphase, wire_mask[g.qubits[0]], 0, 1)
        elif g.name == "Tdg":
            _add_phase_term(terms, gphase, wire_mask[g.qubits[0]], 0, 7)
        elif g.name == "S":
            _add_phase_term(terms, gphase, wire_mask[g.qubits[0]], 0, 2)
        elif g.name == "Sdg":
            _add_phase_term(terms, gphase, wire_mask[g.qubits[0]], 0, 6)
        elif g.name == "Z":
            _add_phase_term(terms, gphase, wire_mask[g.qubits[0]], 0, 4)
        elif g.name == "CZ":
            u, v = g.qubits
            _add_cz_phase(terms, gphase, wire_mask[u], 0, wire_mask[v], 0)
        else:
            return False, f"Non-diagonal gate {g} in diagonal core QASM"

    # Verify linear map returned to exact identity!
    if wire_mask != [1 << i for i in range(m)]:
        return False, "Diagonal core CNOT linear map did not uncompute to identity!"

    # Verify exact algebraic equality of degree-1 (mod 8), degree-2 (mod 8), degree-3 (mod 2) monomials!
    # By Boolean Möbius inversion, this proves IDENTICAL phase across ALL 2^m inputs!
    lin_t, quad_t, cub_t = compute_monomial_coeffs_mod8(spec.phase_terms, m)
    lin_c, quad_c, cub_c = compute_monomial_coeffs_mod8(terms, m)
    if not (np.array_equal(lin_t, lin_c) and np.array_equal(quad_t, quad_c) and np.array_equal(cub_t, cub_c)):
        return False, "Symbolic mod-8 monomial phase polynomial mismatch!"

    return True, f"EXACT symbolic algebraic proof over all 2^{m} inputs (identity linear map + exact Z_8 monomials)"
