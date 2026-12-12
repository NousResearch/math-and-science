"""Emit the source-bound E VIII conditional replay as a Lean file on stdout."""
from hashlib import sha256
from pathlib import Path
import re
import sys

PROJECT = Path(__file__).resolve().parent / "lean" / "e8-so16-instanton-elliptic-complex"
# Helper files are listed in dependency order. Each digest covers the entire file.
INPUTS = {
    "Challenge.lean": "c7b63051046768debe398e7a4084bf6db4ce07a5b01abb081b33d1a68301e261",
    "src/Lemmas/Model.lean": "60669956d256c8097ba081aaeda1d10099e13e49965a53e6e6dae732d4382802",
    "src/Lemmas/WedgeSquare.lean": "ea2efaa88c70c5bbc9cbd8742e4f635d2e42079cee22ea3515e44fc8ac808e16",
    "src/Lemmas/ProjectedComplex.lean": "9b5a1e743064d642eccd88ad4c6be3c5daa75508b943b9f05dbf18ec4298c392",
    "src/Lemmas/TupleDimension.lean": "aa837463e31ef165d95502619aaec4216d1595a586d3e2cc44da29bfd8a527cc",
    "src/Lemmas/SymbolLinear.lean": "39b0e5200859053a342130a2954e0d99ccdd8c76bd26f6e037807a5944a815b3",
    "src/Lemmas/ForwardExact.lean": "0c5f59c66e008b32f1c21fc3e4e12f6fe1038d2ea5928514ec9be5f190d024b4",
    "src/Lemmas/DualExact.lean": "f35b9fcde974f0c78b6a8d39c9eb5dcf386b712b52c8ffab464bfcdf36a7a78e",
    "src/Lemmas/Gap.lean": "f7ecc930b3c0b7a9cc3e829464a286dd113ee800970dc09fc4d42fd34ed39f21",
    "src/Lemmas/Gram.lean": "d72778f64c819eeb35e5a76c6de09a1ae435c01adb6b1666321dfa3218e51199",
    "src/Main.lean": "bf9a18c3bd15217a6fd1aed417a2bf95cde7e81b20caad7215b758d38e6a444d",
}
OUTPUT_SHA256 = "4ce364255cf104a35211471c78c932d2ec6d4d2f744969f2ad1520ed8c3c7f51"

def strip_imports(source):
    return re.sub(r"^import [^\n]*\n", "", source, flags=re.MULTILINE)

def main():
    sources = {}
    for name, expected in INPUTS.items():
        data = (PROJECT / name).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"Unexpected source digest for {name}")
        sources[name] = data.decode("utf-8")

    pieces = ["import Lemmas.Model\n"]
    available = {"Lemmas.Model"}
    for name, source in sources.items():
        if not name.startswith("src/Lemmas/") or name == "src/Lemmas/Model.lean":
            continue
        imports = set(re.findall(r"^import (.+)$", source, re.MULTILINE))
        if not imports.issubset(available):
            raise ValueError(f"Unresolved helper imports in {name}: {imports - available}")
        pieces.append("\nsection\n" + strip_imports(source) + "\nend\n")
        available.add("Lemmas." + Path(name).stem)

    main_source = strip_imports(sources["src/Main.lean"])
    changes = {
        "theorem main_theorem :":
            "theorem main_from_rank_and_dimension_bounds (checked : RealDims ∧ RealBounds) :",
        ":= real_bounds_dims": ":= checked",
    }
    for original, replacement in changes.items():
        if main_source.count(original) != 1:
            raise ValueError(f"Expected one occurrence of {original!r} in Main.lean")
        main_source = main_source.replace(original, replacement)

    pieces.append(main_source + "\n#print axioms E8So16InstantonComplex.main_from_rank_and_dimension_bounds\n")
    payload = "".join(pieces).encode("utf-8")
    if sha256(payload).hexdigest() != OUTPUT_SHA256:
        raise ValueError("Generated Lean source differs from the checked payload")
    sys.stdout.buffer.write(payload)

if __name__ == "__main__":
    main()
