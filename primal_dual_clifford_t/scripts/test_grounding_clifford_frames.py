"""Exercise the ordered Clifford frame checks in the large-circuit ANF path."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from grounding import run_grounding_gate
from phase_poly import extract_phase_polynomial
from qc_parser import parse_qc_file
from verifier import reconstruct_circuit


class CliffordFrameTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.original = Path(tmp.name) / "frame.qc"
        qubits = " ".join(f"q{i}" for i in range(21))
        self.original.write_text(
            f".v {qubits}\n.i {qubits}\nBEGIN\nX q0\nH q0\nT q0\nT q1\nH q0\nX q0\nEND\n"
        )
        original_circuit = parse_qc_file(self.original)
        self.spec = extract_phase_polynomial(original_circuit)
        reconstructed, report = reconstruct_circuit(self.spec, self.spec.parity_matrix)
        self.assertTrue(report.valid, report.error)
        self.qasm = reconstructed.to_qasm2()
        self.t_count = report.t_count
        self.emitted = Path(tmp.name) / "emitted.qasm"

    def verify(self, qasm):
        self.emitted.write_text(qasm)
        return run_grounding_gate(self.original, self.spec, self.emitted, self.t_count)

    def test_matches_clifford_frames_in_anf(self):
        verdict = self.verify(self.qasm)
        self.assertTrue(verdict.passed, verdict.pyzx_check)
        self.assertIn("ANF and Clifford frames match=True", verdict.pyzx_check)

    def test_commutes_a_gate_on_a_disjoint_wire(self):
        qasm = self.qasm.replace("t q[1];\n", "", 1).replace("x q[0];", "t q[1];\nx q[0];", 1)
        self.assertNotEqual(qasm, self.qasm)
        verdict = self.verify(qasm)
        self.assertTrue(verdict.passed, verdict.pyzx_check)

    def test_reports_inconclusive_if_frame_order_changes_on_same_wire(self):
        qasm = self.qasm.replace("x q[0];\nh q[0];", "h q[0];\nx q[0];", 1)
        self.assertNotEqual(qasm, self.qasm)
        verdict = self.verify(qasm)
        self.assertFalse(verdict.passed)
        self.assertIn("inconclusive: could not match the input Clifford frame", verdict.pyzx_check)


if __name__ == "__main__":
    unittest.main()
