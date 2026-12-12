"""Compare both published F4 source trees at their frozen revision using only Git and Python."""
import hashlib
import io
from pathlib import PurePosixPath
import re
import subprocess
import tarfile


REV = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
EXCEPTIONAL = "exceptional_instanton_symbols/lean/f4-instanton-elliptic-complex"
STANDALONE = "f4_instanton_elliptic_complex/lean"


def sources(path):
    tar = subprocess.check_output(["git", "archive", "--format=tar", REV, "--", path])
    with tarfile.open(fileobj=io.BytesIO(tar)) as f:
        return {str(PurePosixPath(member.name).relative_to(path)): f.extractfile(member).read()
                for member in f if member.isfile()}


def closure(files):
    modules = {p[4:-5].replace("/", "."): p for p in files if p.startswith("src/") and p.endswith(".lean")}
    modules["Challenge"] = "Challenge.lean"
    seen, pending = set(), ["Challenge", "Main"]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        for names in re.findall(rb"^import[ \t]+([^\r\n]+)", files[modules[module]], re.MULTILINE):
            pending.extend(n for n in names.decode().split("--")[0].split() if n in modules)
    return {modules[n] for n in seen}


e, f = sources(EXCEPTIONAL), sources(STANDALONE)
if len(e) != 140 or len(f) != 146 or any(f.get(p) != b for p, b in e.items()):
    raise SystemExit("F4 published file sets or contents differ from the expected subset")
c = closure(e)
if len(c) != 135 or c != closure(f):
    raise SystemExit("F4 local import closures disagree")
print("140 shared files are byte-identical; both Challenge + Main closures contain 135 local modules.")
for path in sorted(f.keys() - e.keys()):
    print("Standalone only:", path, hashlib.sha256(f[path]).hexdigest())
