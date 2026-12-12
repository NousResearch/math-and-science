"""Compare named theorem expression DAGs across three pinned Lean 3.1.0 exports."""
import argparse
from array import array
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile


PREFIX = "_private.Lemmas.RelQuarticCover.0.F4Sp3Sp1InstantonComplex.RelQ."
THEOREMS = ("small", "val_enrich", "enrich_cons")
ARCHIVE_SHA = "5b6b6044fd86c6f922e523c40cd37fd279f6d78c3b2a23473f05420a5dbd45a0"
SOLUTION_ARCHIVE_SHA = "e24aa0489eaafae846bcf95a36cfea67c6b0a2b892abc80e83d49d470c3ede59"
EXPECTED = {
    "original": "3051b4bf1e59423666635bc88fb54605a146d33497b5914204b0a727c1b0ca23",
    "pr3": "1d15067813dafee25c2a59dd01b980062695471e0beb951c7203d7b9099479de",
    "combined": "4c8445c46d5fe08c7befd540ab5f8df3b2abdacac17e87f747660d9f6d41a4cd",
}
INDEX = re.compile(rb'"i([enl])":([0-9]+)')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_root_indices(stream, expected_sha):
    """Pass once through the export. Retain offsets and only the target name prefixes."""
    names = {0: ""}
    wanted = {PREFIX + name for name in THEOREMS}
    indices = {"n": array("Q", [0]), "l": array("Q", [0]), "e": array("Q")}
    roots = {}
    off = 0
    raw_hash = hashlib.sha256()
    for raw in stream:
        raw_hash.update(raw)
        idx = INDEX.search(raw)
        if idx:
            namespace = idx[1].decode()
            index = int(idx[2])
            require(index == len(indices[namespace]), "Unexpected export-table numbering")
            indices[namespace].append(off)
            if namespace == "n":
                row = json.loads(raw)
                child = row.get("str", row.get("num"))
                parent = names.get(child["pre"])
                if parent is not None:
                    component = child["str"] if "str" in child else str(child["i"])
                    full = parent + "." + component if parent else component
                    if any(n == full or n.startswith(full + ".") for n in wanted):
                        names[index] = full
        elif raw.startswith(b'{"thm":'):
            decl = json.loads(raw)["thm"]
            name = names.get(decl["name"])
            if name in wanted:
                short = name[len(PREFIX):]
                require(short not in roots, "Duplicate named theorem")
                roots[short] = {field: decl[field] for field in ("type", "value", "levelParams")}
        off += len(raw)
    require(raw_hash.hexdigest() == expected_sha, "Wrong raw export digest")
    return indices, roots


def describe(kind, index, row):
    """Each pair denotes a child reference. Every other field is a tagged scalar."""
    if index == 0 and kind in ("n", "l"):
        return ("name.anonymous" if kind == "n" else "level.zero"), []
    key, = (k for k in row if k != "i" + kind)
    value = row[key]
    if kind == "n":
        if key == "str":
            args = [("n", value["pre"]), value["str"]]
        elif key == "num":
            args = [("n", value["pre"]), value["i"]]
        else:
            raise ValueError(key)
    elif kind == "l":
        if key == "param":
            args = [("n", value)]
        elif key == "succ":
            args = [("l", value)]
        elif key in ("max", "imax"):
            args = [("l", n) for n in value]
        else:
            raise ValueError(key)
    elif key in ("bvar", "natVal", "strVal"):
        args = [value]
    elif key == "sort":
        args = [("l", value)]
    elif key == "const":
        args = [("n", value["name"]), *(("l", n) for n in value["us"])]
    elif key == "app":
        args = [("e", value["fn"]), ("e", value["arg"])]
    elif key in ("lam", "forallE"):
        args = [("n", value["name"]), value["binderInfo"], ("e", value["type"]), ("e", value["body"])]
    elif key == "letE":
        args = [("n", value["name"]), value["nondep"], ("e", value["type"]),
                ("e", value["value"]), ("e", value["body"])]
    elif key == "proj":
        args = [("n", value["typeName"]), value["idx"], ("e", value["struct"])]
    else:
        raise ValueError(key)
    return kind + "." + key, args


def fingerprint(stream, expected_sha):
    indices, roots = read_root_indices(stream, expected_sha)
    todo = [("e", decl[f]) for decl in roots.values() for f in ("type", "value")]
    todo += [("n", i) for decl in roots.values() for i in decl["levelParams"]]
    nodes = {}
    while todo:
        ref = todo.pop()
        if ref in nodes:
            continue
        kind, index = ref
        row = None
        if kind == "e" or index != 0:
            stream.seek(indices[kind][index])
            row = json.loads(stream.readline())
        tag, args = describe(kind, index, row)
        nodes[ref] = (tag, args)
        todo.extend(a for a in args if isinstance(a, tuple))
    hashes, with_binder_names = {}, {}
    for kind in "nle":  # Names, universe levels, expressions; each table is topological.
        for ref in sorted(r for r in nodes if r[0] == kind):
            tag, args = nodes[ref]
            for table, fields in (
                (with_binder_names, args),
                (hashes, args[1:] if tag in ("e.lam", "e.forallE", "e.letE") else args),
            ):
                content = [tag, *(table[a] if isinstance(a, tuple) else a for a in fields)]
                canonical = json.dumps(content, ensure_ascii=False, separators=(",", ":")).encode()
                table[ref] = hashlib.sha256(canonical).hexdigest()
    return {
        name: {
            "level_parameter_name_sha256": [hashes["n", n] for n in decl["levelParams"]],
            "type_sha256": hashes["e", decl["type"]],
            "proof_value_sha256": hashes["e", decl["value"]],
            "proof_including_binder_names_sha256": with_binder_names["e", decl["value"]],
        }
        for name, decl in sorted(roots.items())
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("focused_archive", type=Path)
    parser.add_argument("combined_archive", type=Path)
    parser.add_argument("--existing-raw", type=Path, help="Reuse an already decompressed combined export")
    args = parser.parse_args()
    require(file_sha(args.focused_archive) == ARCHIVE_SHA, "Wrong focused archive")
    require(file_sha(args.combined_archive) == SOLUTION_ARCHIVE_SHA, "Wrong combined archive")
    result = {}
    for variant in ("original", "pr3"):
        member = variant + ".ndjson"
        raw = subprocess.check_output(["gtar", "--zstd", "-xOf", args.focused_archive, member])
        result[variant] = fingerprint(io.BytesIO(raw), EXPECTED[variant])
    stream = args.existing_raw.open("rb") if args.existing_raw else tempfile.TemporaryFile()
    with stream:
        if args.existing_raw is None:
            subprocess.run(["zstd", "-qdc", "--", args.combined_archive], stdout=stream, check=True)
            stream.seek(0)
        result["combined"] = fingerprint(stream, EXPECTED["combined"])
    original, patched, combined = (result[k] for k in ("original", "pr3", "combined"))
    require(set(original) == {"small", "val_enrich"}, "Wrong frozen private theorems")
    require(set(patched) == set(THEOREMS), "Missing PR #3 private theorem")
    require(set(combined) == set(patched), "Missing combined private theorem")
    for name in patched:
        for field in ("type_sha256", "proof_value_sha256", "level_parameter_name_sha256"):
            require(patched[name][field] == combined[name][field],
                    "Combined private theorem differs from PR #3: " + name + " " + field)
    for name, old in original.items():
        require(old["type_sha256"] == patched[name]["type_sha256"]
                and old["level_parameter_name_sha256"] == patched[name]["level_parameter_name_sha256"],
                "Changed type or level parameters for " + name)
        require(old["proof_value_sha256"] != patched[name]["proof_value_sha256"],
                "Original proof control did not discriminate " + name)
    print(json.dumps({
        "comparison": "Constructor-sensitive SHA-256 expression DAGs, modulo display names of local binders; constant references retain their qualified names and universe arguments.",
        "declaration_prefix": PREFIX,
        "focused_archive_sha256": ARCHIVE_SHA,
        "combined_archive_sha256": SOLUTION_ARCHIVE_SHA,
        "raw_sha256": EXPECTED,
        "theorems": result,
    }, indent=2))


if __name__ == "__main__":
    main()
