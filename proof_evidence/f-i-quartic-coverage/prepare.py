"""Extract the original executable definitions used to construct the five lookup tables."""

from pathlib import Path
import argparse
import hashlib
import json
import subprocess

BASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
SRC = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas"


def source(repo, name):
    raw = subprocess.check_output(
        ["git", "-C", str(repo), "show", f"{BASE}:{SRC}/{name}.lean"]
    )
    pins = json.loads(Path(__file__).with_name("receipt.json").read_text())[
        "frozen_module_sha256"
    ]
    if hashlib.sha256(raw).hexdigest() != pins[name]:
        raise ValueError(f"frozen input digest differs for {name}")
    return raw.decode()


def prepare(repo):
    chunks = [
        """import Lean
import Std
abbrev ℕ := Nat
abbrev ℤ := Int
abbrev ℚ := Rat
abbrev Row (A : Type) := List (A × ℤ)
namespace C3Sparse"""
    ]

    def lines(name, *spans):
        ls = source(repo, name).splitlines()
        chunks.extend("\n".join(ls[a - 1 : b]) for a, b in spans)

    lines("SplitPairRows", (6, 36))
    lines("SplitTripleRows", (4, 4), (6, 8), (29, 29))
    lines("SplitRankGen", (4, 6), (39, 48))
    chunks.append("end C3Sparse\nnamespace FourSyz\nopen C3Sparse")
    lines("FourSyzygyRows", (4, 5), (7, 7), (11, 11), (27, 27))
    lines("FourSyzygyAnti", (13, 13), (16, 16))
    chunks.append("end FourSyz\nnamespace RelQ\nopen C3Sparse")
    lines("RelQuarticWitness", (5, 33), (41, 43))
    lines("RelQuarticOwners", (4, 9))
    chunks.append("""
def output : IO Unit := do
  let tables := generate 9072
  if tables.map Array.size != #[8036,8036,9072,9072] then throw (IO.userError "table size mismatch")
  let arrays := tables.push (makeOwners tables[3]!)
  for (v,h) in arrays.zipIdx do
    let t := mkLUT v 16 0 v.size
    IO.println s!"table {h} {v.size}"
    for i in [:v.size] do
      IO.println (t.atN i)
end RelQ
def main := RelQ.output
""")
    return "\n".join(chunks)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("repo", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    args.output.write_text(prepare(args.repo))
