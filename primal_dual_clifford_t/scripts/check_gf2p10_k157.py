"""Verify the transported degree-10 K-branch witness against the frozen target."""
import argparse
import ast
import hashlib
import json
import re
from itertools import combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIM = 30
N = 157
SOURCE_HASH = "7bf812bc64bd0e9d24d9e5abb4ae128c16c4d043895047de9d55c111841afa19"


def signature_rows(columns):
    return [
        sum(((col >> i) & 1) << j for j, col in enumerate(columns))
        for i in range(DIM)
    ]


def check_basis(rows):
    if len(rows) != DIM or any(type(row) is not int or not 0 < row < 1 << DIM for row in rows):
        raise ValueError("Expected 30 nonzero binary basis rows of width 30")
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length() - 1
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    if len(pivots) != DIM:
        raise ValueError("Singular transport matrix")


def verify_source(path, basis, witness):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_HASH:
        raise ValueError("Unexpected SHA-256 for the authors' K-branch matrix")
    # NPY v1 stores a two-byte little-endian header length followed by an ASCII header.
    end = 10 + int.from_bytes(data[8:10], "little")
    meta = ast.literal_eval(data[10:end].decode("ascii"))
    if data[:8] != b"\x93NUMPY\x01\x00" or meta != {"shape": (N, DIM), "fortran_order": False, "descr": "|b1"}:
        raise ValueError("Unexpected layout for the original 157 x 30 Boolean matrix")
    payload = data[end:]
    if len(payload) != N * DIM or any(x > 1 for x in payload):
        raise ValueError("Invalid Boolean payload")
    for r in range(N):
        word = sum(v << i for i, v in enumerate(payload[r * DIM:(r + 1) * DIM]))
        mapped = sum(((row & word).bit_count() % 2) << i for i, row in enumerate(basis))
        if mapped != witness[r]:
            raise ValueError(f"Transport mismatch at source row {r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="the authors' original gf2^10_khor_157.npy")
    args = parser.parse_args()
    item = json.loads((ROOT / "benchmarks/vartodd_audit/gf2p10_k157.json").read_text())
    basis, columns = item["basis_rows"], item["columns"]
    check_basis(basis)
    if len(columns) != N or len(set(columns)) != N or any(type(x) is not int or not 0 < x < 1 << DIM for x in columns):
        raise ValueError("Expected 157 distinct nonzero parity masks of width 30")
    challenge = (ROOT / "lean/pdc-primal-gf-extensions/Challenge.lean").read_text()
    match = re.search(r"def gf2p10_target : List Nat := (\[[0-9,\s]*\])", challenge)
    if match is None:
        raise ValueError("Could not locate gf2p10_target in Challenge.lean")
    target = signature_rows(ast.literal_eval(match[1]))
    witness = signature_rows(columns)
    for i, j, k in combinations_with_replacement(range(DIM), 3):
        left = (target[i] & target[j] & target[k]).bit_count() % 2
        right = (witness[i] & witness[j] & witness[k]).bit_count() % 2
        if left != right:
            raise ValueError(f"Signature mismatch at ({i}, {j}, {k})")
    print("Verified 157 columns on all 4,960 unordered index triples, including repetitions.")
    if args.source:
        verify_source(args.source, basis, columns)
        print("Verified the original source digest and exact transport of all 157 rows.")


if __name__ == "__main__":
    main()
