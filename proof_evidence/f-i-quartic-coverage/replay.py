"""Reconstruct and verify the frozen algebraic certificate in a temporary directory."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check import check, read_tables, verify
from prepare import BASE, SRC, prepare, source


def negative_controls(repo, tables):
    results = {}
    # Perturb one signed factor, one basis pivot, the scalar multiplier and an owner.
    for label, which, wanted in (
        ("wrong factor sign", 3, "row identity failed"),
        ("wrong pivot", 0, "bad echelon pivot"),
        ("zero row multiplier", 2, "nonpositive denominator"),
        ("duplicate owner", 4, "duplicate owner"),
    ):
        corrupt = tables.copy()
        corrupt[which] = tables[which].copy()
        if which == 3:
            first = next(i for i, f in enumerate(corrupt[3]) if f)
            corrupt[3][first] ^= 1
        elif which == 0:
            corrupt[0][0] -= 1
        elif which == 2:
            corrupt[2][0] = 0
        else:
            corrupt[4][0] = corrupt[4][1]
        try:
            verify(repo, corrupt)
        except ValueError as exc:
            check(wanted in str(exc), f"{label} failed for the wrong reason: {exc}")
            results[label] = str(exc)
        else:
            raise ValueError(f"{label} unexpectedly passed")
    return results


def run(repo, lean, controls):
    here = Path(__file__).resolve().parent
    saved = json.loads((here / "receipt.json").read_text())
    for name in saved["frozen_module_sha256"]:
        source(repo, name)
    workspace = repo / SRC.split("/src/Lemmas")[0]
    version = subprocess.check_output(
        [lean, "--version"], cwd=workspace, text=True
    ).strip()
    check("version 4.35.0," in version, "expected Lean 4.35.0")
    with tempfile.TemporaryDirectory() as temp:
        driver = Path(temp) / "Extract.lean"
        driver.write_text(prepare(repo))
        check(
            hashlib.sha256(driver.read_bytes()).hexdigest() == saved["driver_sha256"],
            "driver hash",
        )
        out = Path(temp) / "tables.txt"
        with out.open("wb") as f:
            subprocess.run(
                [lean, "-j1", "-s", "32768", "--run", str(driver)],
                cwd=workspace,
                stdout=f,
                check=True,
            )
        digest = hashlib.sha256(out.read_bytes()).hexdigest()
        check(digest == saved["result"]["tables_sha256"], "lookup table hash")
        tables = read_tables(out)
        result = verify(repo, tables)
        result.update(source_commit=BASE, tables_sha256=digest)
        check(result == saved["result"], "verification receipt differs")
        print(json.dumps(result, indent=2))
        if controls:
            results = negative_controls(repo, tables)
            check(
                results == saved["negative_controls"],
                "negative-control receipt differs",
            )
            print(json.dumps(results, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repo", type=Path, required=True)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--negative-controls", action="store_true")
    args = cli.parse_args()
    run(args.repo.resolve(), args.lean, args.negative_controls)
