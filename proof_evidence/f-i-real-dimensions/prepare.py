"""Run the literal F I matrix definitions over the exact field Q(sqrt(2))."""

import hashlib
from pathlib import Path
import subprocess

BASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PROJECT = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex"
SOURCE_SHA = "c7f7f0f80eb20ee96a56c8558913e94a9c52fdba2066465b9a062ff7b1c74919"


def driver(repository):
    raw = subprocess.check_output(["git", "-C", str(repository), "show",
                                   f"{BASE}:{PROJECT}/Challenge.lean"])
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("Challenge.lean source digest differs")
    lines = raw.decode().splitlines()
    parts = [Path(__file__).with_name("surd.lean").read_text()]
    # Caching changes only how the finite function tables are looked up.
    def add(start, end, cached=()):
        chunk = "\n".join(lines[start - 1:end])
        for name in cached:
            chunk = chunk.replace(name, name + "Cached")
        parts.append(chunk)
    add(32, 118)
    parts.append("""
def primTable := Array.ofFn (fun t => Array.ofFn (primBasis t))
def primBasisCached (t : Fin 20) (c : Fin 14) := primTable[t]![c]!
def liftTable := Array.ofFn (fun g => Array.ofFn (fun t => Array.ofFn (sp3Lift20 g t)))
def sp3Lift20Cached (g : Fin 21) (t u : Fin 20) := liftTable[g]![t]![u]!
""")
    add(121, 143, ["primBasis", "sp3Lift20"])
    add(146, 148, ["primBasis"])
    parts.append("""
def jTable := Array.ofFn (fun t => Array.ofFn (quatJ14 t))
def quatJ14Cached (t c : Fin 14) := jTable[t]![c]!
""")
    add(151, 170, ["quatJ14"])
    parts.append("""
def scale (r : Fin 28) : S := if r.val % 14 < 8 then 1 else Real.sqrt 2

def main : IO Unit := do
  for g in List.finRange 24 do
    for i in List.finRange 28 do
      for j in List.finRange 28 do
        let a := if h : g.val < 21 then sp3Entry ⟨g.val, h⟩ i j
                 else sp1Entry ⟨(g.val - 21) % 3, Nat.mod_lt _ (by decide)⟩ i j
        let b := scale i * a * scale j
        if b.rad != 0 || b.re.den != 1 then
          throw (IO.userError "nonintegral pulled-back matrix entry")
        if b.re.num != 0 then IO.println s!"{g.val} {i.val} {j.val} {b.re.num}"
""")
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    import sys
    sys.stdout.write(driver(Path(sys.argv[1]).resolve()))
