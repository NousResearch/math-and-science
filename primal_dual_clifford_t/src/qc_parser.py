"""Exact parser and serializer for Feynman .qc and OpenQASM 2.0 Clifford+T circuits."""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
from typing import Iterable, List, Tuple


@dataclass(frozen=True)
class Gate:
    """A single quantum gate operating on 0-indexed qubit indices."""
    name: str
    qubits: Tuple[int, ...]

    def __post_init__(self) -> None:
        if len(set(self.qubits)) != len(self.qubits):
            raise ValueError(f"Duplicate qubit indices in gate {self.name} {self.qubits}")


@dataclass
class Circuit:
    """Clifford+T(+CCZ) circuit with explicit qubit labels."""
    name: str
    qubit_names: List[str]
    gates: List[Gate] = field(default_factory=list)
    source_sha256: str | None = None

    @property
    def n_qubits(self) -> int:
        return len(self.qubit_names)

    def gate_counts(self) -> dict[str, int]:
        counts: dict[str, int] = {}
        for g in self.gates:
            counts[g.name] = counts.get(g.name, 0) + 1
        return counts

    def t_count_raw(self) -> int:
        """Exact T + Tdg count, expanding CCZ/CCZdg as 7 T-gates each."""
        total = 0
        for g in self.gates:
            if g.name in ("T", "Tdg"):
                total += 1
            elif g.name in ("CCZ", "CCZdg"):
                total += 7
        return total

    def expand_ccz(self) -> "Circuit":
        """Expand CCZ/CCZdg using exact meamy/feynman DotQC.hs rules (lines 249-254)."""
        out: List[Gate] = []
        for g in self.gates:
            if g.name == "CCZ":
                x, y, z = g.qubits
                out.extend([
                    Gate("T", (x,)),
                    Gate("T", (y,)),
                    Gate("CNOT", (z, x)),
                    Gate("Tdg", (x,)),
                    Gate("CNOT", (y, z)),
                    Gate("Tdg", (z,)),
                    Gate("CNOT", (y, x)),
                    Gate("T", (x,)),
                    Gate("CNOT", (y, z)),
                    Gate("CNOT", (z, x)),
                    Gate("Tdg", (x,)),
                    Gate("T", (z,)),
                    Gate("CNOT", (y, x)),
                ])
            elif g.name == "CCZdg":
                x, y, z = g.qubits
                out.extend([
                    Gate("Tdg", (x,)),
                    Gate("Tdg", (y,)),
                    Gate("CNOT", (z, x)),
                    Gate("T", (x,)),
                    Gate("CNOT", (y, z)),
                    Gate("T", (z,)),
                    Gate("CNOT", (y, x)),
                    Gate("Tdg", (x,)),
                    Gate("CNOT", (y, z)),
                    Gate("CNOT", (z, x)),
                    Gate("T", (x,)),
                    Gate("Tdg", (z,)),
                    Gate("CNOT", (y, x)),
                ])
            else:
                out.append(g)
        return Circuit(
            name=self.name,
            qubit_names=list(self.qubit_names),
            gates=out,
            source_sha256=self.source_sha256,
        )

    def to_qasm2(self, comment_header: Iterable[str] = ()) -> str:
        """Emit strict OpenQASM 2.0 using only standard qelib1.inc Clifford+T gates."""
        expanded = self.expand_ccz()
        lines = ["OPENQASM 2.0;", 'include "qelib1.inc";']
        for c in comment_header:
            lines.append(f"// {c}")
        lines.append(f"qreg q[{expanded.n_qubits}];")
        qasm_map = {
            "H": "h",
            "X": "x",
            "Y": "y",
            "Z": "z",
            "S": "s",
            "Sdg": "sdg",
            "T": "t",
            "Tdg": "tdg",
            "CNOT": "cx",
            "CZ": "cz",
        }
        for g in expanded.gates:
            if g.name not in qasm_map:
                raise ValueError(f"Unsupported gate for strict OpenQASM 2.0 export: {g}")
            op = qasm_map[g.name]
            args = ",".join(f"q[{q}]" for q in g.qubits)
            lines.append(f"{op} {args};")
        return "\n".join(lines) + "\n"

    def to_qc(self) -> str:
        """Emit standard Feynman .qc format."""
        expanded = self.expand_ccz()
        lines = [
            ".v " + " ".join(expanded.qubit_names),
            ".i " + " ".join(expanded.qubit_names),
            "",
            "BEGIN",
        ]
        qc_map = {
            "H": "H",
            "X": "X",
            "Y": "Y",
            "Z": "Z",
            "S": "S",
            "Sdg": "S*",
            "T": "T",
            "Tdg": "T*",
            "CNOT": "tof",
            "CZ": "Z",
        }
        for g in expanded.gates:
            if g.name not in qc_map:
                raise ValueError(f"Unsupported gate for .qc export: {g}")
            op = qc_map[g.name]
            args = " ".join(expanded.qubit_names[q] for q in g.qubits)
            lines.append(f"{op} {args}")
        lines.append("END")
        return "\n".join(lines) + "\n"


def parse_qc_file(path: str | Path) -> Circuit:
    """Parse a Feynman .qc benchmark file with exact DotQC.hs semantics."""
    p = Path(path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")

    qubit_names: List[str] = []
    qmap: dict[str, int] = {}
    gates: List[Gate] = []
    in_body = False

    for line_no, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith(".v "):
            qubit_names = line.split()[1:]
            qmap = {name: i for i, name in enumerate(qubit_names)}
            continue
        if line.startswith("."):
            continue
        if line == "BEGIN":
            in_body = True
            continue
        if line == "END":
            break
        if not in_body:
            continue

        toks = line.split()
        op = toks[0]
        args = toks[1:]
        try:
            qs = tuple(qmap[a] for a in args)
        except KeyError as exc:
            raise ValueError(f"{p.name}:{line_no}: unknown qubit {exc} in '{line}'") from exc

        if op == "H" and len(qs) == 1:
            gates.append(Gate("H", qs))
        elif op == "X" and len(qs) == 1:
            gates.append(Gate("X", qs))
        elif op == "Y" and len(qs) == 1:
            gates.append(Gate("Y", qs))
        elif op == "Z" and len(qs) == 1:
            gates.append(Gate("Z", qs))
        elif op == "Z" and len(qs) == 2:
            gates.append(Gate("CZ", qs))
        elif op == "Z" and len(qs) == 3:
            gates.append(Gate("CCZ", qs))
        elif op == "Zd" and len(qs) == 3:
            gates.append(Gate("CCZdg", qs))
        elif op in ("S", "P") and len(qs) == 1:
            gates.append(Gate("S", qs))
        elif op in ("S*", "P*") and len(qs) == 1:
            gates.append(Gate("Sdg", qs))
        elif op == "T" and len(qs) == 1:
            gates.append(Gate("T", qs))
        elif op == "T*" and len(qs) == 1:
            gates.append(Gate("Tdg", qs))
        elif op in ("tof", "cnot") and len(qs) == 2:
            gates.append(Gate("CNOT", qs))
        elif op == "tof" and len(qs) == 1:
            gates.append(Gate("X", qs))
        elif op == "tof" and len(qs) == 3:
            c1, c2, tgt = qs
            gates.append(Gate("H", (tgt,)))
            gates.append(Gate("CCZ", (c1, c2, tgt)))
            gates.append(Gate("H", (tgt,)))
        elif op == "cz" and len(qs) == 2:
            gates.append(Gate("CZ", qs))
        else:
            raise ValueError(f"{p.name}:{line_no}: unsupported .qc gate '{line}'")

    return Circuit(name=p.stem, qubit_names=qubit_names, gates=gates, source_sha256=sha)


def parse_qasm2_file(path: str | Path) -> Circuit:
    """Strict OpenQASM 2.0 parser for grounding audits (rejects unknown gates/shortcuts)."""
    p = Path(path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")

    n_qubits = 0
    gates: List[Gate] = []
    inv_map = {
        "h": "H",
        "x": "X",
        "y": "Y",
        "z": "Z",
        "s": "S",
        "sdg": "Sdg",
        "t": "T",
        "tdg": "Tdg",
        "cx": "CNOT",
        "cz": "CZ",
        "ccx": "CCX",
    }

    for line_no, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.split("//", 1)[0].strip()
        if not line:
            continue
        if line.startswith("OPENQASM") or line.startswith("include "):
            continue
        if line.startswith("qreg "):
            # e.g. qreg q[12];
            bracket = line.split("[", 1)[1].split("]", 1)[0]
            n_qubits += int(bracket)
            continue
        if line.startswith("creg ") or line.startswith("measure ") or line.startswith("reset ") or line.startswith("if"):
            raise ValueError(f"{p.name}:{line_no}: non-unitary instruction in strict QASM parse: '{line}'")
        if not line.endswith(";"):
            raise ValueError(f"{p.name}:{line_no}: missing semicolon: '{line}'")
        stmt = line[:-1].strip()
        parts = stmt.split(None, 1)
        if len(parts) != 2:
            raise ValueError(f"{p.name}:{line_no}: malformed gate statement: '{line}'")
        op, arg_str = parts[0], parts[1]
        if op not in inv_map:
            raise ValueError(f"{p.name}:{line_no}: disallowed or unknown gate '{op}'")
        qs = tuple(int(tok.split("[", 1)[1].split("]", 1)[0]) for tok in arg_str.split(","))
        gname = inv_map[op]
        if gname == "CCX":
            c1, c2, tgt = qs
            gates.append(Gate("H", (tgt,)))
            gates.append(Gate("CCZ", (c1, c2, tgt)))
            gates.append(Gate("H", (tgt,)))
        else:
            gates.append(Gate(gname, qs))

    return Circuit(
        name=p.stem,
        qubit_names=[f"q{i}" for i in range(n_qubits)],
        gates=gates,
        source_sha256=sha,
    )
