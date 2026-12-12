"""Verify the original E VIII exports and replay one bundled checker on Linux."""
import argparse
import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent


def load(filename):
    return json.loads((HERE / filename).read_text())


def digest(filename):
    with filename.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def verify(filename, expected):
    actual = digest(filename)
    if actual != expected:
        raise SystemExit(f"SHA-256 mismatch for {filename.name}: {actual}, expected {expected}")


def limits():
    rows = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        if key in ("MemAvailable", "SwapFree"):
            rows[key] = int(value.split()[0])
    return rows


def descendants(pid):
    pending = [pid]
    while pending:
        child = pending.pop()
        root = Path("/proc") / str(child)
        try:
            children = (root / "task" / str(child) / "children").read_text().split()
            pending.extend(map(int, children))
            yield child, (root / "comm").read_text().strip()
        except (FileNotFoundError, ProcessLookupError):
            continue


def replay(args):
    toolchain = args.toolchain.resolve(strict=True)
    challenge = args.challenge.resolve(strict=True)
    solution = args.solution.resolve(strict=True)
    receipt = load("nanoda.json")
    release = load("release.json")
    checker = "nanoda_bin" if args.kernel == "nanoda" else args.kernel
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise SystemExit("bubblewrap is required")
    verify(challenge, receipt["challenge_sha256"])
    verify(solution, receipt["solution_sha256"])
    verify(Path(bwrap), receipt["bubblewrap_sha256"])
    verify(toolchain / "bin" / checker, release["binary_sha256"][checker])
    if args.verify_only:
        print(f"Verified both exports, bubblewrap and {checker}.")
        return 0

    sandbox_toolchain = "/tmp/toolchain"
    binary = f"{sandbox_toolchain}/bin/{checker}"
    export = "/tmp/tmp.XXcqDTTg"
    config = "/tmp/tmp.XXfoltfH"
    with tempfile.TemporaryDirectory() as tmp:
        staged = Path(tmp) / "config.json"
        shutil.copyfile(HERE / ("nanoda-config.json" if args.kernel == "nanoda" else "stock-config.json"), staged)
        command = [
            bwrap, "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root",
            "--tmpfs", "/run/user", "--tmpfs", "/tmp", "--dir", "/tmp/home",
            "--dev", "/dev", "--proc", "/proc", "--clearenv", "--tmpfs", "/run",
            "--tmpfs", "/var",
        ]
        if args.kernel in ("nanoda", "leanchecker-paranoid"):
            command += ["--ro-bind", str(staged), config]
        command += [
            "--ro-bind", str(solution), export,
            "--ro-bind", str(toolchain / "bin" / checker), binary,
            "--ro-bind", str(toolchain), sandbox_toolchain,
            "--setenv", "LEAN_ABORT_ON_PANIC", "1", "--setenv", "HOME", "/tmp/home",
            "--unshare-all", "--die-with-parent", "--new-session", "--chdir", "/tmp",
            "--", binary,
        ]
        if args.kernel == "nanoda":
            command.append(config)
            _, hard = resource.getrlimit(resource.RLIMIT_STACK)
            resource.setrlimit(resource.RLIMIT_STACK, (256 << 20, hard))
        elif args.kernel == "leanchecker-paranoid":
            command += ["--silent", "--from-export", export]
        else:
            stride = "1" if args.full_guest else "1000"
            command += ["--verified", "--jobs=1", "--progress=" + stride, export]
            if not args.full_guest:
                return subprocess.run(command, cwd="/tmp").returncode
        process = subprocess.Popen(command, cwd="/tmp")
        consecutive_low = 0
        while process.poll() is None:
            remaining = limits()
            low = remaining["MemAvailable"] < 384 * 1024 and remaining["SwapFree"] < 1024 * 1024
            consecutive_low = consecutive_low + 1 if low else 0
            if consecutive_low >= 3:
                for child, name in descendants(process.pid):
                    if name == checker[:15]:
                        print(f"Stopping {checker} at the declared RAM/swap guard.", file=sys.stderr, flush=True)
                        os.kill(child, signal.SIGTERM)
                        return process.wait()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                pass
        return process.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", choices=("nanoda", "con-ron", "leanchecker-paranoid"), required=True)
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--challenge", type=Path, required=True)
    parser.add_argument("--solution", type=Path, required=True)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--full-guest", action="store_true", help="For a con-ron repeat, print every check progress message and apply the guest RAM/swap guard")
    status = replay(parser.parse_args())
    return 128 - status if status < 0 else status


if __name__ == "__main__":
    sys.exit(main())
