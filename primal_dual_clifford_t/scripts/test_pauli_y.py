"""Verify Pauli Y extraction, exact statevector action, and grounded reconstruction."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from grounding import run_grounding_gate
from phase_poly import extract_phase_polynomial
from qc_parser import parse_qasm2_file, parse_qc_file
from verifier import apply_circuit_to_statevector, reconstruct_circuit


class PauliYTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.src = Path(tmp.name) / "single_y.qc"
        self.src.write_text(".v a\n.i a\nBEGIN\nY a\nEND\n")
        self.circuit = parse_qc_file(self.src)
        self.qasm = Path(tmp.name) / "single_y.qasm"

    def test_exact_statevector_after_qasm_round_trip(self):
        self.qasm.write_text(self.circuit.to_qasm2())
        parsed = parse_qasm2_file(self.qasm)
        for state, expected in (([1, 0], [0, 1j]), ([0, 1], [-1j, 0])):
            with self.subTest(state=state):
                actual = apply_circuit_to_statevector(parsed, np.array(state, dtype=complex))
                np.testing.assert_array_equal(actual, expected)

    def test_extracted_affine_map_and_phase(self):
        spec = extract_phase_polynomial(self.circuit)
        self.assertEqual(spec.final_wire_masks, [1])
        self.assertEqual(spec.final_wire_consts, [1])
        self.assertEqual(spec.phase_terms, {1: 4})
        self.assertEqual(spec.global_phase_mod8, 2)
        self.assertEqual(spec.t_count_initial(), 0)

    def test_zero_t_count_and_grounding(self):
        spec = extract_phase_polynomial(self.circuit)
        reconstructed, verification = reconstruct_circuit(spec, spec.parity_matrix)
        self.assertTrue(verification.valid, verification.error)
        self.qasm.write_text(reconstructed.to_qasm2())
        verdict = run_grounding_gate(self.src, spec, self.qasm, verification.t_count)
        self.assertEqual(verdict.parsed_qasm_t_count, 0)
        self.assertTrue(verdict.passed, verdict)


if __name__ == "__main__":
    unittest.main()
