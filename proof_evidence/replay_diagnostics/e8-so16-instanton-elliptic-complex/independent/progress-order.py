"""Recover the stride-one, single-worker con-ron check order from its installation transcript."""
import argparse
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("transcript", type=Path)
args = parser.parse_args()
pattern = re.compile(r"con-ron: (install|check) (\d+)/(\d+) (\S+) (.*?) t=[\d.]+s$")
install = []
checks = []
lines = args.transcript.read_text().splitlines()
for line in lines:
    m = pattern.fullmatch(line)
    if not m:
        continue
    phase, n, total, kind, name = m.groups()
    items = install if phase == "install" else checks
    if int(n) != len(items) + int(phase == "check"):
        raise SystemExit("Missing or duplicate stride-one record.")
    items.append((kind, name))
if len(install) != 66751:
    raise SystemExit("The complete frozen installation phase is required.")
# The installed primitive Nat operations take the phase-A check path in
# annot_step_defn; every other theorem, opaque and definition queues a phase-B check.
kind_names = {"def": "definition", "theorem": "theorem", "opaque": "opaque"}
nat_primitives = set("Nat.pred Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.div Nat.mod".split())
pending = [(kind_names[k], name) for k, name in install if k in kind_names and not (k == "def" and name in nat_primitives)]
if len(pending) != 65649 or pending[:len(checks)] != checks:
    first = next(((n, x, y) for n, (x, y) in enumerate(zip(pending, checks), 1) if x != y), None)
    raise SystemExit(f"Installation and completed-check records disagree: pending={len(pending)}, first mismatch={first!r}")
print(f"Validated {len(install):,} installations, {len(pending):,} pending records and {len(checks):,} emitted check records.")
if checks:
    print("Last reported check:", *checks[-1])
failed = [line for line in lines if line.startswith("con-ron: check failed at fold position ")]
if failed:
    pos = int(re.search(r"fold position (\d+)", failed[-1])[1])
    kind, name = install[pos]
    if (kind_names[kind], name) != checks[-1]:
        raise SystemExit("Failure at installation position does not identify the last reported check.")
    print(f"Single worker: {len(checks)-1:,} preceding successes, reported failure at installation position {pos:,}, {len(pending)-len(checks):,} unvisited checks.")
elif len(checks) < len(pending):
    print("Next in the serial schedule:", *pending[len(checks)])
