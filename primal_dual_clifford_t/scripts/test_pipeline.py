"""End-to-end verification test of Layer 2 (verifier + reconstructor) and Layer 3 (grounding gate)
on all 6 starter Feynman benchmarks (plus ATQ T=39 on gf2^4_mult and T=59 on gf2^5_mult)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile

if not __debug__:
    raise SystemExit("test_pipeline.py requires assertions. Run without -O or PYTHONOPTIMIZE.")

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from atq_inputs import load_atq_parity
from qc_parser import parse_qc_file
from phase_poly import extract_phase_polynomial
from verifier import reconstruct_circuit
from grounding import run_grounding_gate

STARTER_6 = ["mod5_4", "tof_4", "gf2^4_mult", "gf2^5_mult", "ham15-low", "qcla_adder_10"]

with tempfile.TemporaryDirectory() as tmp:
    tmp_dir = Path(tmp)
    print("=== Test 1: Unoptimized extracted phase polynomials on all 6 starter circuits ===")
    for name in STARTER_6:
        qc_path = ROOT / "benchmarks" / "feynman" / f"{name}.qc"
        circ = parse_qc_file(qc_path)
        spec = extract_phase_polynomial(circ)
        opt_circ, vres = reconstruct_circuit(spec, spec.parity_matrix)
        assert vres.valid, f"{name} Layer 2 failed: {vres.error}"
        qasm_path = tmp_dir / f"{name}_init.qasm"
        qasm_path.write_text(opt_circ.to_qasm2(), encoding="utf-8")
        gverdict = run_grounding_gate(qc_path, spec, qasm_path, claimed_t_count=vres.t_count, n_random_states=3)
        print(
            f"  [{ 'PASS' if gverdict.passed else 'FAIL' }] {name:14s} ({spec.model:19s}) "
            f"T={gverdict.parsed_qasm_t_count:3d} q={gverdict.parsed_qasm_qubits:2d} | "
            f"SV: {gverdict.statevector_check} | PyZX: {gverdict.pyzx_check}"
        )
        assert gverdict.passed, f"{name} Layer 3 grounding failed: {gverdict}"
        if name == "tof_4":
            assert "3 Haar states" in gverdict.statevector_check
            assert "atol=1e-09" in gverdict.statevector_check

    print("\n=== Test 2: Reconstructing strict 0-ancilla circuits from ATQ decompositions (gf2^4_mult T=39, gf2^5_mult T=59) ===")
    atq_archive = ROOT / "benchmarks" / "atq" / "multiplication_finite_fields_no_gadgets.npz"
    for name, key in [("gf2^4_mult", "gf_2pow4_mult_comp1"), ("gf2^5_mult", "gf_2pow5_mult_comp1")]:
        qc_path = ROOT / "benchmarks" / "feynman" / f"{name}.qc"
        spec = extract_phase_polynomial(parse_qc_file(qc_path))
        P_atq = load_atq_parity(atq_archive, key, spec.n_logical)
        opt_circ, vres = reconstruct_circuit(spec, P_atq)
        assert vres.valid, f"{name} ATQ Layer 2 failed: {vres.error}"
        qasm_path = tmp_dir / f"{name}_atq.qasm"
        qasm_path.write_text(opt_circ.to_qasm2(), encoding="utf-8")
        gverdict = run_grounding_gate(qc_path, spec, qasm_path, claimed_t_count=vres.t_count, n_random_states=3)
        print(
            f"  [{ 'PASS' if gverdict.passed else 'FAIL' }] {name:14s} ATQ T={gverdict.parsed_qasm_t_count:3d} "
            f"(CNOT={vres.n_cnot_gates}, CliffFix={vres.n_clifford_fixup_gates}) | "
            f"SV: {gverdict.statevector_check} | PyZX: {gverdict.pyzx_check}"
        )
        assert gverdict.passed, f"{name} ATQ Layer 3 failed: {gverdict}"

    print("\n=== Test 3: Adversarial negative tests (grounding gate MUST reject bad circuits!) ===")
    # 3a: Corrupt 1 T gate -> must fail!
    qc_path = ROOT / "benchmarks" / "feynman" / "mod5_4.qc"
    spec = extract_phase_polynomial(parse_qc_file(qc_path))
    opt_circ, vres = reconstruct_circuit(spec, spec.parity_matrix)
    bad_qasm = opt_circ.to_qasm2().replace("t q[", "s q[", 1)
    bad_path = tmp_dir / "mod5_4_bad.qasm"
    bad_path.write_text(bad_qasm, encoding="utf-8")
    gv_bad = run_grounding_gate(qc_path, spec, bad_path, claimed_t_count=vres.t_count - 1)
    assert not gv_bad.passed, "Adversarial corrupted circuit was NOT rejected!"
    print(f"  [PASS] Rejected corrupted T->S circuit: {gv_bad.details} ({gv_bad.statevector_check})")

    # 3b: Lying claimed T-count -> must fail!
    good_path = tmp_dir / "mod5_4_good.qasm"
    good_path.write_text(opt_circ.to_qasm2(), encoding="utf-8")
    gv_lie = run_grounding_gate(qc_path, spec, good_path, claimed_t_count=vres.t_count - 1)
    assert not gv_lie.passed, "Lying T-count claim was NOT rejected!"
    print(f"  [PASS] Rejected lying T-count claim: {gv_lie.details}")

print("\nALL LAYER 2 + LAYER 3 VERIFICATION TESTS PASSED!")
