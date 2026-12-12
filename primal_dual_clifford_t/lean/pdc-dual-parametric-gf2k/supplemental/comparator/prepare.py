"""Materialize the source-verified supplemental workspace in a fresh directory."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
destination = parser.parse_args().destination
here = Path(__file__).resolve().parent
workspace = here.parent.parent
expected = json.loads((here / "inputs.json").read_text())["sha256"]

# Check every source before creating the output directory.
sources = {}
for name, digest in expected.items():
    source = here / name
    if not source.is_file() and name in {"src/PackedChunk9.lean", "src/PackedChunk10.lean"}:
        source = here.parent / Path(name).name
    if not source.is_file():
        source = workspace / name
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source digest mismatch for {name}")
    sources[name] = source

destination.mkdir(parents=True, exist_ok=False)
for name, source in sources.items():
    target = destination / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
print(f"Verified and copied {len(sources)} files to {destination}")
