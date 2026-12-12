"""Verify the original E VIII full217 or full269 pivot sequence in exact integer arithmetic."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re

PROJECT = "exceptional_instanton_symbols/lean/e8-so16-instanton-elliptic-complex/src/Lemmas"
INPUT_DIGESTS = {
    "Model.lean": "60669956d256c8097ba081aaeda1d10099e13e49965a53e6e6dae732d4382802",
    "AxisCharacter.lean": "9275776a9f39b9cfd87a212a8570eebfdfc9d6536039461cbf20b15771499f12",
    "AxisSparseMatrix.lean": "62e2b4b480c8b75ee905d78336dee957aadeda4a0448a449f941fe256997ecba",
    "QuarticSparseKeys.lean": "aaac331c4c180fa7fdd19b9cab3e81997f9e9874743f61dc448adbb058e8bd57",
    "QuarticSparseColumns.lean": "1a21e3b533faef68fefadf4511d7bcdf84d3df7b667e388efab80eaf20247b63",
    "QuarticSparseEntries.lean": "55f4a216253dc47bea5e63033bcb5154e9df47ee4e670f2307ba23fc3dd23bb5",
    "QuarticSparseCached.lean": "2db5807417770ae70227d28797540b85e1450567ce306a66e6b3500a228849b6",
    "SparseReplay.lean": "208178d772a6af2253bcde27831f8d1ecd7a9ded45bceb356e5f7c70221b2d18",
    "SparseIntegerRows.lean": "c6e8020ce7db65d34b4b4585d244491e2e03b2743c71658122ec0f2633e70e44",
    "QuarticSparseTwoSixtyNine.lean": "88f3009a5ed693d2b456cda74881931efd182849cadf48ad99909b49a7de8dbe",
    "QuarticSparseTrim.lean": "a7bbb65e8f62a6838dd1a74504257bf75a37bbc232a4240c9911d3b2e3879298",
    "QuarticSparseScan.lean": "4bc294a7bc9e24915a698e56068fc1548754af12f5650dee8dd6a6d08626196e",
    "QuarticSparseTwoSeventeen.lean": "823a5880059d366be00eea0f005e6d0446d20abeba53492a618c69d2255ec54a",
    "XorCoordinates.lean": "dd45ade97255a45596f589afec0d6a6ccc60c9168fcb4fac79fe475ef7e4266a",
    "QuarticBlocks.lean": "0ad4fc78360336dce6ab161d2dac54b1de4644a55636eff67ac207c7a6520def",
    "TwoSupport.lean": "4aa06686a7d25869d690310855cc6e905ec530d99c13c1bb0f79f835ab5ca24f",
}
CASES = {217: ("QuarticSparseTwoSeventeen.lean", "p", (2, 2, 2, 2, 2, 2, 2, 0)),
         269: ("QuarticSparseTwoSixtyNine.lean", "p269", (2, 2, 2, 2, 1, 1, 1, 1))}
PAIRS = list(combinations(range(8), 2))


def masks():
    """Frozen fastMask, mapping the physical axis index to an even eight-bit mask."""
    low = [2 * j + (j.bit_count() & 1) for j in range(64)]
    return low + [x ^ 255 for x in low]


def encoded_weight(mask):
    return sum(((mask >> j) & 1) << (3 * j) for j in range(8))


def spin_form(generator, axes):
    """Evaluate the source character on all 128 axes and retain i < j."""
    if generator < 8:
        occupied, pattern, jump, phase, minus = 0, 0, 255, 1 << generator, True
    else:
        a, b = PAIRS[(generator - 8) // 4]
        typ = (generator - 8) % 4
        ia, ib = 1 << a, 1 << b
        occupied = ia | ib
        pattern = (ib, ia, 0, occupied)[typ]
        jump, phase, minus = occupied ^ 255, (ia - 1) ^ (ib - 1), typ == 1
    sign_offset = ((jump & 170).bit_count() + int(minus)) % 2
    inverse = {m: i for i, m in enumerate(axes)}
    coeff = {}
    for j, mask in enumerate(axes):
        i = inverse[mask ^ jump]
        if (mask & occupied) != pattern or i >= j:
            continue
        parity = ((mask & (170 ^ phase)).bit_count() + sign_offset) % 2
        coeff[i, j] = 1 - 2 * parity
    return coeff


def packed_key(indices):
    return sum(v << (7 * i) for i, v in enumerate(sorted(indices)))


def source_columns(weight):
    axes = masks()
    weights = [encoded_weight(m) for m in axes]
    target = sum(v << (3 * i) for i, v in enumerate(weight))
    axis_pairs = {}
    for a, b in combinations(range(128), 2):
        axis_pairs.setdefault(weights[a] + weights[b], []).append((a, b))
    columns = []
    for g in range(120):
        form = spin_form(g, axes)
        masses = {weights[i] + weights[j] for i, j in form}
        if len(masses) != 1:
            raise ValueError(f"Nonhomogeneous generator {g}")
        for a, b in axis_pairs.get(target - masses.pop(), []):
            column = {}
            for (i, j), sign in form.items():
                if a in (i, j) or b in (i, j):
                    continue
                indices = a, b, i, j
                key = packed_key(indices)
                if key in column:
                    raise ValueError("Duplicate key in a raw column")
                inversions = (a > i) + (a > j) + (b > i) + (b > j)
                column[key] = sign * (1 - 2 * (inversions % 2))
            columns.append(column)
    return columns


def replay(columns, keys):
    """First nonzero pivot column; kill replaces x with p[i]*x - x[i]*p."""
    current = list(columns)
    steps = []
    for key in keys:
        pivot = next(((j, c) for j, c in enumerate(current) if c.get(key)), None)
        if pivot is None:
            steps.append(None)
            continue
        index, ref = pivot
        val = ref[key]
        steps.append((index, val))
        for j, col in enumerate(current):
            v = col.get(key)
            if not v:
                continue
            nxt = {k: val * c for k, c in col.items()}
            for k, c in ref.items():
                nxt[k] = nxt.get(k, 0) - v * c
                if not nxt[k]:
                    del nxt[k]
            if nxt.get(key):
                raise ValueError("Selected coordinate survived elimination")
            current[j] = nxt
    return steps, sum(map(len, current))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--rank", type=int, choices=sorted(CASES), default=217)
    args = parser.parse_args()
    filename, pivot_name, weight = CASES[args.rank]
    project = args.repo / PROJECT
    for dependency, expected in INPUT_DIGESTS.items():
        if sha256((project / dependency).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Unexpected frozen input: {dependency}")
    source = (project / filename).read_bytes()
    text = source.decode()
    mat = re.search(rf"def {pivot_name} : List \(Fin Size\) := \[([0-9,]+)\]", text)
    wt = ",".join(map(str, weight))
    if not mat or f"![{wt}]" not in text:
        raise SystemExit("Could not bind the pivot and weight declarations")
    pivots = list(map(int, mat[1].split(",")))
    columns = source_columns(weight)
    entries = [[(k, c) for k, c in sorted(col.items())] for col in columns]
    steps, residual = replay(columns, pivots)
    active = [p for p in steps if p is not None]
    if len(active) != args.rank or residual:
        raise SystemExit(f"Rank-{args.rank} certificate failed: {len(active)} active pivots, {residual} entries residual")
    shortened, bad_residual = replay(columns, pivots[:-1])
    if len([p for p in shortened if p is not None]) != args.rank - 1 or not bad_residual:
        raise SystemExit("One-pivot deletion negative control failed")
    result = {"columns": len(columns), "nonzero_initial_entries": sum(map(len, columns)), "initial_distinct_rows": len(set().union(*columns)),
              "matrix_serialization": "list of columns in source-generator then physical a<b order, each column a key-sorted list of [base-128 row key, integer coefficient]; compact UTF-8 JSON without trailing LF",
              "matrix_sha256": sha256(json.dumps(entries,separators=(",", ":")).encode()).hexdigest(),
              "supplied_pivots": len(pivots), "active_pivots": len(active), "final_nonzero_entries": residual,
              "pivot_values": dict(sorted(Counter(v for _, v in active).items())),
              "drop_last_pivot": {"active_pivots": args.rank - 1, "remaining_nonzero_entries": bad_residual}}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
