"""Create or verify the canonical ZIP of the published exceptional Lean sources and receipts."""
import argparse
import hashlib
import io
from pathlib import Path
import subprocess
import sys
import zipfile


REVISION = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
EXPECTED_SHA256 = "0ccc6b83d7a3cb758ed448b5baa9dc31890fb4712c08aac49c712a963af91b5b"
PROJECT = "exceptional_instanton_symbols"
INPUTS = ("LICENSE", f"{PROJECT}/lean", f"{PROJECT}/receipts", f"{PROJECT}/verification.json")


def archive(repo):
    git = ["git", "-C", str(repo)]
    listing = subprocess.check_output(git + ["ls-tree", "-rz", "--full-tree", REVISION, "--", *INPUTS])
    entries = []
    for row in listing.split(b"\0"):
        if not row:
            continue
        metadata, name = row.split(b"\t", 1)
        mode, kind, oid = metadata.split()
        if (mode, kind) != (b"100644", b"blob"):
            raise ValueError(f"unexpected entry type for {name!r}")
        entries.append((name, oid))
    entries.sort()
    # One batch keeps the small release bundle independent of filesystem order,
    # Git checkout filters, current-branch files and the host's umask.
    blobs = io.BytesIO(subprocess.check_output(git + ["cat-file", "--batch"],
                                               input=b"".join(oid + b"\n" for _, oid in entries)))
    result = io.BytesIO()
    with zipfile.ZipFile(result, "w", compression=zipfile.ZIP_STORED) as z:
        for name, oid in entries:
            header = blobs.readline().split()
            if len(header) != 3 or header[:2] != [oid, b"blob"]:
                raise ValueError(f"unexpected Git object for {name!r}")
            size = int(header[2])
            data = blobs.read(size)
            if len(data) != size or blobs.read(1) != b"\n":
                raise ValueError(f"incomplete Git object for {name!r}")
            item = zipfile.ZipInfo(name.decode("ascii"), (1980, 1, 1, 0, 0, 0))
            item.create_system = 3
            item.create_version = item.extract_version = 20
            item.external_attr = 0o100644 << 16
            z.writestr(item, data)
    return result.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="checkout containing the release commit")
    operation = parser.add_mutually_exclusive_group(required=True)
    operation.add_argument("--output", type=Path, help="write a new verified ZIP at this path")
    operation.add_argument("--verify", type=Path, help="verify an existing ZIP without using Git")
    args = parser.parse_args()
    try:
        data = args.verify.read_bytes() if args.verify else archive(args.repo)
        actual = hashlib.sha256(data).hexdigest()
        if actual != EXPECTED_SHA256:
            raise ValueError(f"expected {EXPECTED_SHA256}, got {actual}")
        if args.output:
            f = args.output.open("xb")
            try:
                with f:
                    f.write(data)
            except OSError:
                args.output.unlink()
                raise
        print(f"{actual}  {args.verify or args.output}")
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        sys.exit(f"Archive check failed: {e}")


if __name__ == "__main__":
    main()
