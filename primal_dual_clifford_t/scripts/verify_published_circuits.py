"""Verify the ten OpenQASM and parity artifacts in the milestone 0 release."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import sys

import numpy as np
import pyzx as zx

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from grounding import verify_diagonal_qasm_symbolically
from phase_poly import extract_phase_polynomial, simplify_hadamards
from qc_parser import parse_qasm2_file, parse_qc_file
from verifier import compute_monomial_coeffs_mod8, extract_phase_polynomial_mod8


# Each witness is a literal list of parity masks used by the corresponding Lean proof.
RECORDS = "lean/pdc-primal-records/src/Lemmas"
EXTENSIONS = "lean/pdc-primal-gf-extensions/src/Lemmas"
WITNESSES = {
    "mod5_4": (f"{RECORDS}/PrimalSmall.lean", "mod5_4_opt"),
    "tof_4": (f"{RECORDS}/PrimalSmall.lean", "tof_4_opt"),
    "gf2^4_mult": (f"{RECORDS}/PrimalSmall.lean", "gf2p4_mult_opt"),
    "gf2^5_mult": (f"{RECORDS}/PrimalSmall.lean", "gf2p5_mult_opt"),
    "ham15-low": (f"{RECORDS}/PrimalHam.lean", "ham15_low_opt"),
    "qcla_adder_10": (f"{RECORDS}/PrimalQcla.lean", "qcla_adder_10_opt"),
    "hamming_15_high_block8": (f"{RECORDS}/PrimalRec1.lean", "hamming_15_high_block8_opt"),
    "qcla_mod_7_block2": (f"{RECORDS}/PrimalRec2.lean", "qcla_mod_7_block2_opt"),
    "gf_2pow9_mult_comp1": (f"{EXTENSIONS}/WitnessGF9.lean", "gf2p9_opt"),
    "gf_2pow10_mult_comp1": (f"{EXTENSIONS}/WitnessGF10.lean", "gf2p10_opt"),
}
ATQ_ARCHIVES = {
    "hamming_15_high_block8": "benchmarks_no_gadgets.npz",
    "qcla_mod_7_block2": "benchmarks_no_gadgets.npz",
    "gf_2pow9_mult_comp1": "multiplication_finite_fields_no_gadgets.npz",
    "gf_2pow10_mult_comp1": "multiplication_finite_fields_no_gadgets.npz",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def release_rows():
    manifest = ROOT / "results/milestone0_summary.json"
    rows = json.loads(manifest.read_text(encoding="utf-8"))["primal_circuits"]
    names = [row["circuit"] for row in rows]
    require(
        len(names) == len(WITNESSES) and set(names) == set(WITNESSES),
        "Manifest must list each of the ten released circuit IDs exactly once",
    )
    for field, pattern in (("qasm_path", "*.qasm"), ("parity_npy", "*.npy")):
        paths = [row[field] for row in rows]
        require(len(set(paths)) == len(paths), f"Duplicate manifest {field} paths")
        present = {path.relative_to(ROOT).as_posix()
                   for path in (ROOT / "results/circuits").glob(pattern)}
        require(set(paths) == present,
                f"Manifest {field} inventory differs from disk: {sorted(set(paths) ^ present)}")
    return rows


def t_parities(gates, width):
    masks = [1 << i for i in range(width)]
    parities = Counter()
    for gate in gates:
        if gate.name == "CNOT":
            control, target = gate.qubits
            masks[target] ^= masks[control]
        elif gate.name in ("T", "Tdg"):
            (wire,) = gate.qubits
            # The parity column records linear support. The reference check handles signs and shifts.
            parities[masks[wire]] += 1
    return parities


def check_parity(row, circuit, gates):
    width, count = circuit.n_qubits, row["t_count"]
    parity = np.load(ROOT / row["parity_npy"], allow_pickle=False)
    require(
        parity.shape == (width, count) and parity.dtype.kind in "bui"
        and np.all((parity == 0) | (parity == 1)),
        f"Invalid parity matrix: expected binary integer data with shape {(width, count)}",
    )
    masks = Counter(sum(1 << i for i, bit in enumerate(column) if bit) for column in parity.T)
    require(masks == t_parities(gates, width), "QASM T-parities differ from the companion NPY")

    filename, definition = WITNESSES[row["circuit"]]
    source = (ROOT / filename).read_text(encoding="utf-8")
    match = re.search(rf"^def {definition} : List Nat := \[([\s\d,]+)\]", source, re.MULTILINE)
    require(match is not None, f"Missing literal Lean witness {definition} in {filename}")
    witness = Counter(int(token) for token in re.findall(r"\d+", match[1]))
    require(masks == witness, f"Parity NPY differs from literal Lean witness {definition}")


def check_phase(actual, expected, width):
    coefficients = compute_monomial_coeffs_mod8(actual, width)
    target = compute_monomial_coeffs_mod8(expected, width)
    require(all(np.array_equal(a, b) for a, b in zip(coefficients, target)),
            "Exact modular phase coefficients differ from the reference")


def reference_check(row, circuit, emitted_spec):
    name = row["circuit"]
    width = circuit.n_qubits
    if name in ATQ_ARCHIVES:
        archive_name = ATQ_ARCHIVES[name]
        with np.load(ROOT / "benchmarks/atq" / archive_name, allow_pickle=False) as archive:
            decompositions = archive[name]
        require(
            decompositions.ndim == 3 and decompositions.dtype == np.bool_
            and all(decompositions.shape) and decompositions.shape[2] == width,
            f"Invalid Boolean ATQ decomposition for {name}",
        )
        if archive_name.startswith("multiplication"):
            suite, model = "gf2k_strict_0anc_extensions", "strict_unitary_0anc"
        else:
            suite, model = "atq_no_gadgets_world_records", f"phase_poly_m{width}_no_gadgets"
        require(row["suite"] == suite and row["model"] == model, f"Expected suite {suite} and model {model}")
        require(
            emitted_spec.n_ancillas == 0 and not emitted_spec.pre_gates and not emitted_spec.post_gates
            and emitted_spec.final_wire_masks == [1 << i for i in range(width)]
            and emitted_spec.final_wire_consts == [0] * width,
            "ATQ circuit must implement a diagonal phase on the original wires",
        )
        check_phase(emitted_spec.phase_terms, extract_phase_polynomial_mod8(decompositions[0].T), width)
        return "exact modular phase and identity wire map vs. the first bundled ATQ decomposition"

    require(row["suite"] == "feynman_starter_6", "Expected the Feynman starter suite")
    source = extract_phase_polynomial(parse_qc_file(ROOT / "benchmarks/feynman" / f"{name}.qc"))
    require(row["model"] == source.model and width == source.m_vars,
            f"Expected Feynman model {source.model} on {source.m_vars} emitted wires")
    if source.n_ancillas:
        ok, diagnostic = verify_diagonal_qasm_symbolically(circuit, source)
        require(ok, diagnostic)
        return "exact modular phase and identity wire map vs. the Feynman-derived H-gadget diagonal core"

    require(
        emitted_spec.n_ancillas == 0 and emitted_spec.pre_gates == source.pre_gates
        and emitted_spec.post_gates == source.post_gates
        and emitted_spec.final_wire_masks == source.final_wire_masks
        and emitted_spec.final_wire_consts == source.final_wire_consts,
        "Ordered boundary Clifford gates or affine wire map differ from the Feynman reference",
    )
    check_phase(emitted_spec.phase_terms, source.phase_terms, width)
    return "exact modular phase, affine map and ordered boundary gates vs. Feynman (up to global phase)"


def verify_circuit(row):
    name, count = row["circuit"], row["t_count"]
    require(type(count) is int and count > 0, "Invalid manifest T-count")
    stem = name.replace("^", "p").replace("-", "_") + f"_T{count}"
    require(
        row["qasm_path"] == f"results/circuits/{stem}.qasm"
        and row["parity_npy"] == f"results/circuits/{stem}_parity.npy",
        "Manifest paths do not match the named circuit and T-count",
    )
    path = ROOT / row["qasm_path"]
    circuit = parse_qasm2_file(path)
    require(circuit.source_sha256 == row["qasm_sha256"], "QASM SHA-256 differs from the manifest")
    require(circuit.n_qubits == row["m_vars"], "QASM wire count differs from the manifest")
    require(circuit.t_count_raw() == count, "QASM T-count differs from the manifest")
    require(all(0 <= wire < circuit.n_qubits for gate in circuit.gates for wire in gate.qubits),
            "Gate references an out-of-range QASM wire")
    independent = zx.Circuit.from_qasm(path.read_text(encoding="utf-8"))
    require(independent.qubits == circuit.n_qubits and independent.tcount() == count,
            "PyZX wire count or T-count differs from the manifest")

    emitted_spec = extract_phase_polynomial(circuit)
    if row["model"] == "strict_unitary_0anc":
        _, core, _ = simplify_hadamards(circuit)
    else:
        core = circuit.gates
    check_parity(row, circuit, core)
    method = reference_check(row, circuit, emitted_spec)
    print(f"PASS {path.name} ({circuit.n_qubits} wires, T={count}): {method}")


def main() -> int:
    current = "release manifest"
    try:
        for row in release_rows():
            current = row["circuit"]
            verify_circuit(row)
    except (ValueError, OSError, KeyError, IndexError, TypeError) as exc:
        print(f"FAIL {current}: {exc}", file=sys.stderr)
        return 1
    print("Verified all ten released circuits, parity files and literal Lean witnesses.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
