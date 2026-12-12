"""Build a small executable from the frozen F I triangular-table definitions."""
from hashlib import sha256
from pathlib import Path
import subprocess


BASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PROJECT = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex"
MODULES = ("SplitSparseCheck","SplitPairRows","SplitTripleRows","SplitRankGen",
           "FourSyzygyRows","FourSyzygyAnti","FourSyzygyTable",
           "FourSyzygyReplay","FourSyzygyPart1")


def source(repo, name):
    return subprocess.check_output(["git","-C",str(repo),"show",
        f"{BASE}:{PROJECT}/src/Lemmas/{name}.lean"])


def driver(repo):
    parts = ["""import Lean
import Std
abbrev ℕ := Nat
abbrev ℤ := Int
abbrev ℚ := Rat
abbrev Row (A : Type) := List (A × ℤ)
"""]
    def lines(name, *spans):
        ls = source(repo,name).decode().splitlines()
        parts.extend("\n".join(ls[a-1:b]) for a,b in spans)
    lines("SplitSparseCheck",(5,6))
    lines("SplitPairRows",(6,36))
    lines("SplitTripleRows",(4,4),(6,8),(29,29))
    lines("SplitRankGen",(4,6),(37,45))
    lines("FourSyzygyRows",(4,5),(7,7),(11,11),(27,27))
    lines("FourSyzygyAnti",(12,13),(15,16))
    lines("FourSyzygyTable",(4,53))
    lines("FourSyzygyReplay",(4,7),(16,16))
    parts.append("""
def main : IO Unit := do
  for n in [:9072] do
    if !test n then throw (IO.userError s!"test failed at {n}")
    IO.println (T.atN n)
""")
    # Std prints Type* as Type _; only executable code is needed for closed T.
    return ("\n".join(parts)+"\n").replace("Type*","Type _").replace(
        "noncomputable def T :", "def T :").replace("noncomputable def test ","def test ").replace(
        "noncomputable def free ","def free ")


if __name__ == "__main__":
    import sys
    sys.stdout.write(driver(Path(sys.argv[1])))
