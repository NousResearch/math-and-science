"""Verify the published VarTodd K-branch GF(8) reference certificate offline."""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from phase_poly import f2_rank, signature_tensor_from_parity

AUDIT_DIR = ROOT / "benchmarks" / "vartodd_audit"
DEFAULT_SOURCE = AUDIT_DIR / "K_gf2p3.npy"
CERTIFICATE = AUDIT_DIR / "gf8_reference_certificate.json"
SOURCE_SHA256 = "7e14a34dd9b4eebcc2bc7b10976cccf7eb05fc7ad12388067efd56daf249f509"
ATQ = ROOT / "benchmarks" / "atq" / "multiplication_finite_fields_no_gadgets.npz"
ATQ_SHA256 = "281de9162aeeacb9316d974e957e3a9810130f328749e2874e1981df7f16528b"
REFERENCE_KEY = "gf_2pow3_mult_comp2"


def verified_bytes(path: Path, expected_digest: str) -> BytesIO:
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected_digest:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return BytesIO(data)


def verify_certificate(source: Path, certificate: dict) -> dict:
    source_rows = np.load(verified_bytes(source, SOURCE_SHA256), allow_pickle=False)
    if source_rows.shape != (42, 9) or source_rows.dtype != np.dtype(np.uint8):
        raise ValueError("Expected the VarTodd GF(8) source as a 42-by-9 uint8 array")
    if np.any(source_rows > 1):
        raise ValueError("VarTodd GF(8) source entries must be binary")
    source_parities = source_rows.T

    with np.load(verified_bytes(ATQ, ATQ_SHA256), allow_pickle=False) as reference:
        target_rows = reference[REFERENCE_KEY]
        if target_rows.shape != (10, 29, 9) or target_rows.dtype != np.dtype(np.bool_):
            raise ValueError("Expected the ATQ GF(8) reference as a 10-by-29-by-9 Boolean array")
        target_parities = target_rows[0].T

    masks = certificate["reference_match"]["row_masks"]
    if len(masks) != 9 or not all(type(row) is int and 0 <= row < 512 for row in masks):
        raise ValueError("Expected nine integer row masks in the range [0, 511]")
    change = np.array([[(row >> i) & 1 for i in range(9)] for row in masks], dtype=np.uint32)
    rank = f2_rank(change)
    if rank != 9:
        raise ValueError(f"GF(8) change of basis has rank {rank}, expected 9")
    mapped = (change @ source_parities) & 1
    if not np.array_equal(signature_tensor_from_parity(mapped), signature_tensor_from_parity(target_parities)):
        raise ValueError("Mapped GF(8) signature does not equal the ATQ reference")

    signature = signature_tensor_from_parity(source_parities)
    tripartite = not any(np.any(signature[u : u + 3, u : u + 3, :]) for u in range(0, 9, 3))
    multiplication = signature[:3, 3:6, 6:9]
    nonzero_inputs = (np.arange(1, 8)[:, None] >> np.arange(3)) & 1
    left_maps = np.einsum("xi,ijl->xjl", nonzero_inputs, multiplication) & 1
    zero_divisors = sum(f2_rank(matrix) != 3 for matrix in left_maps)
    verified = {
        "source_sha256": SOURCE_SHA256,
        "tripartite": tripartite,
        "zero_divisors": zero_divisors,
        "reference_match": {
            "key": REFERENCE_KEY,
            "archive_sha256": ATQ_SHA256,
            "row_masks": masks,
            "rank": rank,
            "signature_equal": True,
        },
    }
    if certificate != verified:
        raise ValueError("Stored GF(8) certificate disagrees with the verified results")
    return verified


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", default=DEFAULT_SOURCE, type=Path, help="path to the pinned VarTodd .npy")
    args = parser.parse_args()
    try:
        certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
        verified = verify_certificate(args.source, certificate)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.exit(1, f"GF(8) certificate verification failed: {exc}\n")
    print(json.dumps(verified, indent=2))


if __name__ == "__main__":
    main()
