"""Read literal Lean-export tries, recover both integer sparse tables, and check transpose."""

import argparse
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from array import array
from collections import Counter
import hashlib
import gzip
import json
import sys


def read_export(lines):
    tags = bytearray()
    first = array("I")
    second = array("I")
    names = [""]
    definition_values = {}
    theorem_types = {}
    digest = hashlib.sha256()
    for data in lines:
        digest.update(data)
        record = json.loads(data)
        if "ie" in record:
            if record["ie"] != len(tags):
                raise ValueError("Unexpected expression order")
            tag, left, right = 0, 0, 0
            if "const" in record:
                tag, left = 1, record["const"]["name"]
            elif "app" in record:
                tag, left, right = 2, record["app"]["fn"], record["app"]["arg"]
            elif "natVal" in record:
                val = record["natVal"]
                if len(val) < 10 or len(val) == 10 and val <= "4294967295":
                    tag, left = 3, int(val)
            tags.append(tag)
            first.append(left)
            second.append(right)
        elif "in" in record:
            if record["in"] != len(names):
                raise ValueError("Unexpected name order")
            value = record.get("str") or record["num"]
            prefix = names[value["pre"]]
            name = value["str"] if "str" in value else str(value["i"])
            names.append(prefix + "." + name if prefix else name)
        elif "def" in record:
            item = record["def"]
            definition_values[item["name"]] = item["value"]
        elif "thm" in record:
            item = record["thm"]
            if names[item["name"]].startswith("E8So16InstantonComplex.Stream."):
                theorem_types[item["name"]] = item["type"]
    return (
        tags,
        first,
        second,
        names,
        definition_values,
        theorem_types,
    ), digest.hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def verify_literals(data, write_coordinates=None):
    """Evaluate only the literal constructors used in the two frozen definitions."""
    tags, left, right, names, defs, proofs = data

    def split(node):
        args = []
        while tags[node] == 2:
            args.append(right[node])
            node = left[node]
        require(
            tags[node] == 1,
            f"Expected a constant after application reduction, got kind {tags[node]}",
        )
        return names[left[node]], tuple(reversed(args)), left[node]

    def call(node, name, arity):
        actual, args, _ = split(node)
        require(
            actual == name and len(args) == arity,
            f"Expected {name}/{arity}, got {actual}/{len(args)}",
        )
        return args

    def nat_literal(node):
        require(tags[node] == 3, "Expected a bounded machine-readable Lean natVal")
        return left[node]

    @lru_cache(maxsize=None)
    def nat(node):
        if tags[node] == 3:
            return nat_literal(node)
        label, args, _ = split(node)
        if label == "HAdd.hAdd":
            a, b, c, inst, u, v = call(node, label, 6)
            for ty in (a, b, c):
                call(ty, "Nat", 0)
            op, operands, _ = split(inst)
            require(
                op == "instHAdd" and len(operands) == 2,
                "Unsupported Nat addition instance: " + op,
            )
            call(operands[0], "Nat", 0)
            call(operands[1], "instAddNat", 0)
            return nat(u) + nat(v)
        ty, raw, inst = call(node, "OfNat.ofNat", 3)
        call(ty, "Nat", 0)
        (arg,) = call(inst, "instOfNatNat", 1)
        require(arg == raw, "Nat instance and literal differ")
        return nat_literal(raw)

    @lru_cache(maxsize=None)
    def fin_type(node, bound):
        (bound_node,) = call(node, "Fin", 1)
        require(nat(bound_node) == bound, "Wrong Fin dimension")

    @lru_cache(maxsize=None)
    def row_type(node, bound):
        (pair,) = call(node, "List", 1)
        ft, it = call(pair, "Prod", 2)
        fin_type(ft, bound)
        call(it, "Int", 0)

    @lru_cache(maxsize=None)
    def fin(node, bound):
        ty, raw, inst = call(node, "OfNat.ofNat", 3)
        fin_type(ty, bound)
        n, nonzero, arg = call(inst, "Fin.instOfNat", 3)
        nz, nargs, nhead = split(nonzero)
        if nz == "Nat.instNeZeroSucc":
            require(
                len(nargs) == 1 and nat(nargs[0]) + 1 == bound,
                "Wrong positive-bound certificate",
            )
        else:
            require(
                not nargs and nhead in proofs, "Unexpected positive-bound certificate"
            )
            name, par, _ = split(proofs[nhead])
            require(
                name == "NeZero" and nat(par[-1]) == bound,
                "Wrong declared positive-bound certificate type: " + name,
            )
        require(
            nat(n) == bound and raw == arg,
            "Fin instance does not match the bound and value",
        )
        val = nat_literal(raw)
        require(val < bound, "Noncanonical Fin numeral")
        return val

    @lru_cache(maxsize=None)
    def integer(node):
        name, args, _ = split(node)
        if name == "Neg.neg":
            ty, inst, absval = call(node, name, 3)
            call(ty, "Int", 0)
            call(inst, "Int.instNegInt", 0)
            return -integer(absval)
        ty, raw, inst = call(node, "OfNat.ofNat", 3)
        call(ty, "Int", 0)
        (num,) = call(inst, "instOfNat", 1)
        require(num == raw, "Int instance and literal differ")
        return nat_literal(raw)

    def row(node, bound):
        entries = []
        while True:
            name, args, _ = split(node)
            if name == "List.nil":
                require(len(args) == 1, "Malformed list terminator")
                ft, it = call(args[0], "Prod", 2)
                fin_type(ft, bound)
                call(it, "Int", 0)
                return entries
            pairty, pair, node = call(node, "List.cons", 3)
            ft, it = call(pairty, "Prod", 2)
            fin_type(ft, bound)
            call(it, "Int", 0)
            ft, it, k, v = call(pair, "Prod.mk", 4)
            fin_type(ft, bound)
            call(it, "Int", 0)
            entries.append((fin(k, bound), integer(v)))

    prefix = "E8So16InstantonComplex.Stream"

    def traverse(node, bound):
        name, args, head = split(node)
        if name.startswith("dataBlock.") and not args:
            yield from traverse(defs[head], bound)
        elif name == prefix + ".Trie.tip":
            require(len(args) == 1, "Malformed trie tip")
            row_type(args[0], bound)
        else:
            ty, left_child, key, value, right_child = call(
                node, prefix + ".Trie.node", 5
            )
            row_type(ty, bound)
            yield from traverse(left_child, bound)
            yield nat(key), row(value, bound)
            yield from traverse(right_child, bound)

    def table(name, bound):
        full = prefix + "." + name
        index = names.index(full)
        entries = list(traverse(defs[index], bound))
        keys = [k for k, _ in entries]
        require(
            all(x < y for x, y in zip(keys, keys[1:])),
            "Unsorted or repeated binary-search key in " + full,
        )
        return dict(entries)

    size = 268435456
    source = table("source", size)
    tree = table("tree", 816)
    require(list(source) == list(range(816)), "Unexpected source column keys")
    require(all(0 <= j < size for j in tree), "Transposed trie has an out-of-range key")

    # val adds all coefficients with a matching row index.
    def aggregate(raw, swap=False):
        values = Counter()
        for k, entries in raw.items():
            for i, a in entries:
                key = (i, k) if swap else (k, i)
                values[key] += a
        return values

    A = aggregate(source, True)
    B = aggregate(tree)

    def counts(first, second):
        forward = sum(
            first[key, index] != second[key, index]
            for index, entries in source.items()
            for key, _ in entries
        )
        reverse = sum(
            first[key, index] != second[key, index]
            for key, entries in tree.items()
            for index, _ in entries
        )
        return forward, reverse

    left_errors, right_errors = counts(A, B)
    require(
        (left_errors, right_errors) == (0, 0),
        "Literal left or right entry checks failed",
    )
    require(A == B, "Sparse tables differ")
    altered = B.copy()
    perturbed = next(p for p, v in sorted(B.items()) if v)
    altered[perturbed] += 1
    control = counts(A, altered)
    require(min(control) > 0, "Perturbation failed to invalidate both directions")
    result = {
        "source_columns": len(source),
        "transpose_row_keys": len(tree),
        "finite_row_bound": size,
        "source_raw_pairs": sum(map(len, source.values())),
        "transpose_raw_pairs": sum(map(len, tree.values())),
        "distinct_nonzero_coordinates": sum(bool(v) for v in A.values()),
        "column_to_row_mismatches": left_errors,
        "row_to_column_mismatches": right_errors,
        "coefficient_histogram": dict(sorted(Counter(A.values()).items())),
        "negative_control": {
            "coordinate_row_column": perturbed,
            "change": 1,
            "mismatches_left_right": control,
        },
    }
    tsv = b"".join(
        f"{key}\t{index}\t{value}\n".encode("ascii")
        for (key, index), value in sorted(A.items())
        if value
    )
    result["nonzero_coordinate_tsv_sha256"] = hashlib.sha256(tsv).hexdigest()
    require(
        result["nonzero_coordinate_tsv_sha256"] == COORDINATE_SHA256,
        "Coordinate witness digest changed",
    )
    if write_coordinates:
        with write_coordinates.open("xb") as raw:
            with gzip.GzipFile(
                filename="", fileobj=raw, mode="wb", mtime=0, compresslevel=9
            ) as compressed:
                compressed.write(tsv)
    result.update(rank_report(source, tree, B))
    return result


def rank_report(source, tree, values):
    coordinates = {k: frozenset((k // (128**j)) % 128 for j in range(4)) for k in tree}
    require(
        all(len(indices) == 4 for indices in coordinates.values()), "Non-wedge row key"
    )

    def exact_rank(dropped=None):
        # Integer row elimination preserves the rational row span. Scaling a surviving
        # row by its gcd limits coefficient growth without altering that span.
        pivots = {}
        for key, entries in tree.items():
            if dropped is not None and dropped in coordinates[key]:
                continue
            row = {
                index: values[key, index] for index, _ in entries if values[key, index]
            }
            while row:
                column = min(row)
                if column not in pivots:
                    pivots[column] = row
                    break
                basis = pivots[column]
                x, y = basis[column], row[column]
                combined = {
                    j: x * row.get(j, 0) - y * basis.get(j, 0)
                    for j in row.keys() | basis.keys()
                }
                divisor = 0
                for coefficient in combined.values():
                    divisor = gcd(divisor, coefficient)
                row = {
                    j: coefficient // divisor
                    for j, coefficient in combined.items()
                    if coefficient
                }
        return len(pivots)

    prime = 65521
    require(
        all(prime % i for i in range(2, isqrt(prime) + 1)), "Composite modular control"
    )

    def modular_rank(dropped=None):
        # Independent orientation, order and field: eliminate the original 816 columns,
        # in reverse order, using their largest surviving physical row as the pivot.
        basis = {}
        for index in reversed(source):
            vector = {}
            for key, coefficient in source[index]:
                if dropped is None or dropped not in coordinates[key]:
                    vector[key] = (vector.get(key, 0) + coefficient) % prime
            vector = {k: value for k, value in vector.items() if value}
            while vector:
                pivot = max(vector)
                scalar = vector[pivot]
                if pivot not in basis:
                    inv = pow(scalar, -1, prime)
                    basis[pivot] = {
                        k: (value * inv) % prime for k, value in vector.items()
                    }
                    break
                for k, value in basis[pivot].items():
                    diff = (vector.get(k, 0) - scalar * value) % prime
                    if diff:
                        vector[k] = diff
                    else:
                        vector.pop(k, None)
        return len(basis)

    result = {"exact_rational_rank": exact_rank()}
    result["rational_rank_by_deleted_axis"] = [exact_rank(axis) for axis in range(128)]
    result["deletion_rank_histogram"] = dict(
        sorted(Counter(result["rational_rank_by_deleted_axis"]).items())
    )
    complete_modular = modular_rank()
    deleted_modular = [modular_rank(axis) for axis in range(128)]
    require(
        complete_modular == result["exact_rational_rank"]
        and deleted_modular == result["rational_rank_by_deleted_axis"],
        "Modular and exact ranks disagree",
    )
    result["modular_control"] = {
        "prime": prime,
        "intact_rank": complete_modular,
        "axis_ranks_agree": len(deleted_modular),
    }
    return result


COORDINATE_SHA256 = "322888393048c974ae1fab6bb3a596b90c727f33a272bc7836221a70506a4f78"
COORDINATE_GZIP_SHA256 = (
    "4aa08f4062569bc3f91ab50760efd4ab34260dc0ef7f3d3eec0abc706deeb6a3"
)
ORIGINAL_EXPORT_SHA256 = (
    "ad3b308042d3c4550debb66810488d3babbdc45406ba15db9cad3eada990b96b"
)


def replay_coordinates(path):
    packed = path.read_bytes()
    packed_sha = hashlib.sha256(packed).hexdigest()
    require(
        packed_sha == COORDINATE_GZIP_SHA256, "Compressed coordinate SHA-256 mismatch"
    )
    raw = gzip.decompress(packed)
    require(
        hashlib.sha256(raw).hexdigest() == COORDINATE_SHA256,
        "Coordinate TSV SHA-256 mismatch",
    )
    source = {i: [] for i in range(816)}
    tree = {}
    values = {}
    for line in raw.splitlines():
        key, index, coefficient = map(int, line.split(b"\t"))
        source[index].append((key, coefficient))
        tree.setdefault(key, []).append((index, coefficient))
        values[key, index] = coefficient
    return {
        "scope": "Numerical ranks from the bundled canonical integer coordinates",
        "compressed_coordinate_sha256": packed_sha,
        "nonzero_coordinate_tsv_sha256": COORDINATE_SHA256,
        **rank_report(source, tree, values),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "export",
        nargs="?",
        help="Original full solution NDJSON, or - for standard input",
    )
    parser.add_argument(
        "--coordinates",
        type=Path,
        help="Replay ranks from the bundled verified coordinate TSV gzip",
    )
    parser.add_argument(
        "--write-coordinates",
        type=Path,
        help="Extract the canonical TSV gzip to a new file in full-export mode",
    )
    args = parser.parse_args()
    if args.coordinates:
        if args.export or args.write_coordinates:
            parser.error("--coordinates takes only a coordinate gzip")
        print(json.dumps(replay_coordinates(args.coordinates), indent=2))
        return
    if args.export is None or args.export == "-":
        data, sha = read_export(sys.stdin.buffer)
    else:
        with Path(args.export).open("rb") as handle:
            data, sha = read_export(handle)
    if sha != ORIGINAL_EXPORT_SHA256:
        raise SystemExit(
            "Expected the frozen full E VIII solution export, observed SHA-256 " + sha
        )
    print(
        json.dumps(
            {
                "solution_export_sha256": sha,
                **verify_literals(data, args.write_coordinates),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
