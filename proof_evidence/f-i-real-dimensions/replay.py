"""Re-evaluate the frozen real generators and verify the dimension and rank receipt."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from prepare import BASE, PROJECT, SOURCE_SHA, driver
from ranks import (check_conventions, compute, exterior_spans, read_entries, require,
                   scale2, scaled)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def controls(matrices):
    metric = [scale2(i) for i in range(28)]
    messages = {}
    def rejects(name, modified, weights, wanted):
        try:
            check_conventions(modified, weights)
        except ValueError as err:
            require(str(err) == wanted, f"{name} failed for an unexpected reason: {err}")
            messages[name] = str(err)
        else:
            raise ValueError(f"mutation passed: {name}")

    reversed_k = [*matrices[:23], scaled(matrices[23], -1)]
    rejects("change sign of K", reversed_k, metric, "quaternion orientation differs")
    rejects("pretend the diagonal pullback is orthonormal", matrices, [1]*28,
            "quaternion square is inconsistent with the metric")
    corrupted = [a.copy() for a in matrices]
    corrupted[0][0,14] *= -1
    rejects("change one realification entry", corrupted, metric, "literal matrix is not skew")
    for q, name in enumerate("IJK", 21):
        dimensions = exterior_spans([a for g,a in enumerate(matrices) if g != q])[0]
        require((dimensions["sp3sp1Subspace"], dimensions["W3"]) == (23,644),
                "unexpected ranks after omitting one quaternion generator")
        messages[f"omit {name}"] = {"two_form_rank":23, "three_form_rank":644}
    dimensions = exterior_spans(matrices[:22])[0]
    require((dimensions["sp3sp1Subspace"], dimensions["W3"]) == (22,616),
            "unexpected ranks after omitting J and K")
    messages["omit J and K"] = {"two_form_rank":22, "three_form_rank":616}
    return messages


def run(repo, lean):
    root = Path(__file__).resolve().parent
    receipt = json.loads((root / "receipt.json").read_text())
    cwd = repo / PROJECT
    version = subprocess.check_output([lean, "--version"], cwd=cwd, text=True).strip()
    require("version 4.35.0," in version, f"expected Lean 4.35.0: {version}")
    src = driver(repo).encode()
    require(digest(src) == receipt["generated_driver_sha256"], "driver digest differs")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "Extract.lean"
        f.write_bytes(src)
        data = subprocess.check_output([lean, "-j1", "--run", str(f)], cwd=cwd)
    require(digest(data) == receipt["integer_matrix_export_sha256"], "matrix digest differs")
    matrices = read_entries(data)
    actual = json.loads(json.dumps(dict(frozen_commit=BASE, frozen_Challenge_sha256=SOURCE_SHA,
        generated_driver_sha256=digest(src), integer_matrix_export_sha256=digest(data),
        result=compute(matrices), negative_controls=controls(matrices))))
    require(actual == receipt, "computed receipt differs")
    print(json.dumps(actual, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    run(args.repo.resolve(), args.lean)
