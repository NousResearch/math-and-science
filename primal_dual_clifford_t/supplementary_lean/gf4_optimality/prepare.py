#!/usr/bin/env python3
"""Build a fresh GF(4) comparator input from the exact released Git objects."""
import argparse
import json
from pathlib import Path
import subprocess

PIN = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PROJECT = "primal_dual_clifford_t/lean/pdc-dual-parametric-gf2k"
HERE = Path(__file__).resolve().parent
EXACT = """(∀ cols : List Nat, HasSameSignature 6 gf2p2_target cols → 17 ≤ cols.length) ∧
    (∃ cols : List Nat, HasSameSignature 6 gf2p2_target cols ∧ cols.length = 17)"""
FLOOR = """(lower : ∀ cols : List Nat, HasSameSignature 6 gf2p2_target cols → 16 ≤ cols.length)"""
MODULE = "PdcParametricGF"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repo", type=Path, required=True, help="checkout containing the frozen commit")
    cli.add_argument("--mode", choices=["deduction", "composed"], required=True)
    cli.add_argument("dest", type=Path, help="new destination directory")
    args = cli.parse_args()

    def frozen(path):
        return subprocess.check_output(
            ["git", "-C", str(args.repo), "show", f"{PIN}:{PROJECT}/{path}"]
        ).decode()

    # The comparator challenge keeps only the definitions in the exact
    # proposition. Copy the original declaration text verbatim from both sides.
    def signature(source):
        names = ("bitAt", "symTensorAt", "HasSameSignature", "gf2p2_target")
        declarations = []
        for name in names:
            start = source.index(f"\ndef {name} ")+1
            end = source.index("\n\n", start)
            declarations.append(source[start:end])
        return "\n\n".join(declarations)

    defs = signature(frozen("src/Lemmas/Defs.lean"))
    if defs != signature(frozen("Challenge.lean")):
        raise ValueError("frozen challenge and solution definitions differ")
    common = f"import Std\n\nnamespace {MODULE}\n\n{defs}\n"
    name = "gf2p2_exact_optimum" if args.mode == "composed" else "GF4Certificate.optimal_of_lower"
    params = "" if args.mode == "composed" else " " + FLOOR
    statement = f"theorem {name}{params} :\n    {EXACT}"
    close = f"\nend {MODULE}\n"
    proof = (HERE / "Optimality.lean").read_text()
    files = {
        "Challenge.lean": common + "\n" + statement + " := by sorry\n" + close,
        "comparator.json": json.dumps({
            "challenge_module": "Challenge", "solution_module": "Main",
            "theorem_names": [f"{MODULE}.{name}"],
            "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
            "enable_nanoda": True,
        }, indent=2) + "\n",
        "lean-toolchain": frozen("lean-toolchain"),
        "src/Lemmas/Optimality.lean": proof,
    }
    if args.mode == "composed":
        for path in ("src/Lemmas/Defs.lean", "src/Lemmas/ParametricCore.lean",
                     "src/Lemmas/ConcreteGF.lean", "lake-manifest.json", "lakefile.toml",
                     "src/Statements.lean"):
            files[path] = frozen(path)
        files["src/Main.lean"] = ("import Lemmas.Optimality\nimport Lemmas.ConcreteGF\n\n"
            + f"namespace {MODULE}\n\n" + statement
            + " :=\n  GF4Certificate.optimal_of_lower gf2p2_beyond_iso_proof\n" + close)
    else:
        files["src/Lemmas/Defs.lean"] = common + close
        files["src/Main.lean"] = "import Lemmas.Optimality\n"
        files["lakefile.toml"] = ('name = "gf4_optimal_deduction"\nsrcDir = "src"\n'
            'defaultTargets = ["Main"]\n\n[[lean_lib]]\nname = "Lemmas"\n'
            'globs = ["Lemmas.+"]\n\n[[lean_lib]]\nname = "Main"\n'
            '\n[[lean_lib]]\nname = "Challenge"\nsrcDir = ".."\n')
        files["lake-manifest.json"] = json.dumps({"version":"1.3.0", "packagesDir":".lake/packages",
            "packages":[], "name":"gf4_optimal_deduction", "lakeDir":".lake",
            "fixedToolchain":False}, indent=2) + "\n"

    # Require a fresh directory so generated inputs cannot mix across modes.
    args.dest.mkdir(parents=True, exist_ok=False)
    for path, content in sorted(files.items()):
        dest = args.dest / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(content)


if __name__ == "__main__":
    main()
