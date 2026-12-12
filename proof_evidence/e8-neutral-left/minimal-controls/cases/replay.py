"""Re-run the three small Lean 4.35.0 assembly controls, with isolated build products."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse
import json
import os
import subprocess

HERE = Path(__file__).resolve().parent

def digest(data):
    return sha256(data).hexdigest()

def run(bin_dir):
    pins = json.loads((HERE.parent / "receipt.json").read_text())["controls"]
    env = {**os.environ, "PATH":str(bin_dir) + os.pathsep + os.environ["PATH"], "LEAN_PATH":"."}
    version = subprocess.check_output([bin_dir/"lean","--version"],env=env,text=True)
    if "version 4.35.0," not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError("wrong Lean release")
    signature = None
    for lane, pin in pins.items():
        src = (HERE/lane/"Probe.lean").read_bytes()
        statement = src.split(b"theorem allFin816",1)[1].split(b":= by",1)[0]
        if signature is not None and signature != statement:
            raise ValueError("control statements differ")
        signature = statement
        if digest(src) != pin["source_sha256"]:
            raise ValueError(f"source digest differs for {lane}")
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path/"Probe.lean").write_bytes(src)
            kwargs = dict(cwd=path, env=env, timeout=45)
            axioms = subprocess.check_output([bin_dir/"lean","-j1","-o","Probe.olean","Probe.lean"],**kwargs)
            if axioms.strip() != b"'Probe.allFin816' depends on axioms: [propext, Quot.sound]":
                raise ValueError(f"unexpected compiler output for {lane}")
            export = subprocess.check_output([bin_dir/"leanexport","Probe","--","Probe.allFin816"],**kwargs)
            if digest(export) != pin["export_sha256"]:
                raise ValueError(f"export digest differs for {lane}")
            export_file = path/"Probe.ndjson"
            export_file.write_bytes(export)
            check = subprocess.run([bin_dir/"lean4lean","--import",export_file],**kwargs,
                                   capture_output=True)
            output = (check.stdout+check.stderr).decode().strip()
            if check.returncode != pin["lean4lean_exit"] or output != pin["checker_output"]:
                raise ValueError(f"wrong {lane} outcome {check.returncode}: {output}")
            print(f"{lane} ({check.returncode}): {output}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_bin", type=Path)
    args = parser.parse_args()
    run(args.lean_bin.resolve())
