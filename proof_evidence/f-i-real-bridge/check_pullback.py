"""Match literal, scaled real F I two-forms to the frozen split generators."""
import argparse
import ast
from hashlib import sha256
from itertools import combinations
from math import gcd
import json
from pathlib import Path
import subprocess

RELEASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PATH = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex/src/Lemmas/SplitPairRows.lean"
SOURCE_HASH = "0fed4406f365bc66862c3946f3af26ba1bdd8f313c79a336bba01ff4058de980"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rank(rows, erased):
    # Exact row elimination over Q, retaining primitive integer vectors.
    basis = {}
    mask = 1 << erased
    for original in rows:
        row = {k:v for k,v in original.items() if not (k & mask)}
        while row:
            lead = min(row)
            if lead not in basis:
                basis[lead] = row
                break
            other = basis[lead]
            a, b = row[lead], other[lead]
            common = gcd(a,b)
            row = {k:(b//common)*row.get(k,0) - (a//common)*other.get(k,0)
                   for k in row.keys() | other.keys()}
            divisor = gcd(*row.values())
            row = {k:v//divisor for k,v in row.items() if v}
    return len(basis)


def lower_erasures(split):
    rows2 = [{} for _ in range(24)]
    rows3 = [{} for _ in range(24*28)]
    for (g,i,j), v in split.items():
        key = (1 << i) | (1 << j)
        rows2[g][key] = v
        for axis in range(28):
            if axis not in (i,j):
                sign = (-1)**((axis > i) + (axis > j))
                rows3[28*g+axis][key | (1 << axis)] = sign*v
    results = [(rank(rows2,axis),rank(rows3,axis)) for axis in range(28)]
    require(set(results) == {(24,620)}, "lower-degree coordinate ranks")
    return results


def check(repo, entries):
    source = subprocess.check_output(["git", "-C", str(repo), "show", f"{RELEASE}:{PATH}"])
    require(sha256(source).hexdigest() == SOURCE_HASH, "split source drift")
    text = source.decode().split("def pairData : Array (List ℤ) := #")[1].split("def decodePair")[0]
    tables = ast.literal_eval(text.strip())
    require(len(tables) == 24, "expected 24 generators")
    split = {}
    for g, table in enumerate(tables):
        for v in table:
            mag, pos = divmod(abs(v) - 1, 2048)
            i, j = divmod(pos, 64)
            require(0 <= i < j < 28 and (g,i,j) not in split, "invalid split table")
            split[g,i,j] = (mag+1) * (1 if v > 0 else -1)
    raw_entries = entries.read_bytes()
    real_digest = sha256(raw_entries).hexdigest()
    real = {}
    for line in raw_entries.decode().splitlines():
        g, i, j, v = map(int, line.split())
        require(0 <= g < 24 and 0 <= i < 28 and 0 <= j < 28 and
                v and (g,i,j) not in real, "invalid real table")
        real[g,i,j] = v
    require(all(real.get((g,j,i),0) == -v for (g,i,j),v in real.items()), "not alternating")
    count = nonzero = wrong_conjugations = 0
    for g in range(24):
        for i, j in combinations(range(28), 2):
            a, b = i % 14, j % 14
            e, f = (-1 if i < 14 else 1), (-1 if j < 14 else 1)
            # Columns of E after removing the sqrt(2) factors already included in real.
            def raw(r,c):
                return real.get((g,r,c),0)
            re = raw(a,b) - e*f*raw(14+a,14+b)
            im = f*raw(a,14+b) + e*raw(14+a,b)
            def S(h):
                return split.get((h,i,j),0)
            if g == 22:
                target = (2*(S(22)+S(23)),0)
            elif g == 23:
                target = (0,2*(S(23)-S(22)))
            elif (g < 9 and g % 3 == 1) or (9 <= g < 21 and g % 2 == 1):
                target = (2*S(g),0)
            else:
                target = (0,-2*S(g))
            require((re,im) == target, f"pullback mismatch at {(g,i,j)}")
            wrong_conjugations += (re,-im) != target
            nonzero += bool(re or im)
            count += 1
    require(count == 9072 and wrong_conjugations > 0, "missing negative control")
    require(real_digest == "5277e84f0fc4f5e2dd014100d1c612fb9ea6d2f09281a7157ca674632fa9450a",
            "literal real export hash differs")
    lower = lower_erasures(split)
    print(json.dumps(dict(release=RELEASE, real_entries_sha256=real_digest,
                          lower_degrees_erased_axes=len(lower), erased_ranks=lower[0],
                          checked_pairs=count, nonzero_pairs=nonzero,
                          conjugated_columns_mismatches=wrong_conjugations), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--real-entries", type=Path, default=Path(__file__).with_name("entries.txt"))
    args = parser.parse_args()
    check(args.repo, args.real_entries)
