"""Regenerate the historical Lean inventory from immutable release Git objects."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


REV = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
EXCEPTIONAL = "exceptional_instanton_symbols"
CLIFFORD = "primal_dual_clifford_t"
MANIFEST = f"{EXCEPTIONAL}/verification.json"
MILESTONE = f"{CLIFFORD}/results/milestone0_summary.json"
DUAL = f"{CLIFFORD}/results/dual_verified_report.json"
OUTPUT = Path(__file__).with_name("0cd09ee.json")

# These README lines explicitly report completed runs. Instructions to replay a
# comparator elsewhere in those same documents do not report a historical run.
PROSE = {
    "classical_instanton_symbols": [("plain", 54, 0), ("paranoid", 55, None)],
    "deterministic_factoring_l12_almost_all": [("paranoid", 94, 0)],
    "f4_instanton_elliptic_complex": [("paranoid", 53, 0), ("plain", 54, 0)],
    "msrd_full_blocks_dim4_m2": [("plain", 47, 0)],
    "nikolaevskiy_steady_roll_instability": [("paranoid", 39, None)],
    "post_seth_attention_spread_barrier": [("plain", 68, 0), ("paranoid", 69, 0)],
    "rendezvous_k_sets": [("paranoid", 58, 0)],
    "spectral_turan_icosahedron": [("plain", 49, 0)],
    "spectral_wegner_3_over_sqrt2": [("plain", 43, 0)],
}
PLAIN = ["Lean default", "nanoda"]
PARANOID = sorted(PLAIN + ["Lean paranoid", "lean4lean", "con-leche", "con-ron"])
ALIASES = {"lean-default": "Lean default", "leanchecker-paranoid": "Lean paranoid"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Snapshot:
    def __init__(self, repo):
        self.repo = repo
        self.files = {}
        self.trees = {}
        self.inputs = set()
        self.cache = {}
        for item in self.git("ls-tree", "-rz", "-t", "--full-tree", REV).split(b"\0"):
            if item:
                header, path = item.decode().split("\t", 1)
                _, kind, oid = header.split()
                (self.trees if kind == "tree" else self.files)[path] = oid

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.repo), *args])

    def read(self, path):
        self.inputs.add(path)
        oid = self.files[path]
        if oid not in self.cache:
            self.cache[oid] = self.git("cat-file", "blob", oid)
        return self.cache[oid]

    def document(self, path):
        return json.loads(self.read(path))

    def check_checkout(self):
        # Compare actual bytes, including files Git might mark assume-unchanged.
        for path in sorted(self.inputs):
            data = (self.repo / path).read_bytes()
            blob_oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            if blob_oid != self.files[path]:
                raise ValueError(f"checkout differs from release: {path}")


def verdicts(lines):
    states = {}
    for line in lines:
        m = re.fullmatch(r"(.+?) kernel (accepts|rejected) the solution", line)
        if m:
            name, marker = m.groups()
            value = "accepted" if marker == "accepts" else "rejected"
            # Preserve both outcomes if a repeated checker disagrees with itself.
            old = states.get(name)
            states[name] = "mixed" if old and old != value else value
    return states


def transcript(s, path, cfg):
    data = s.read(path)
    lines = data.decode().splitlines()
    exported = {}
    for line in lines:
        m = re.fullmatch(r"Exporting #\[(.*)\] from (\S+)", line)
        if m:
            exported[m[2]] = set(m[1].split(", "))
    targets = set(cfg["theorem_names"])
    if not all(targets <= exported.get(cfg[k], set())
               for k in ("challenge_module", "solution_module")):
        raise ValueError(f"{path}: missing configured targets in printed exports")
    invocations = {}
    for line in lines:
        start = re.fullmatch(r"Running (.+?) kernel on solution", line)
        if start:
            invocations.setdefault(start[1], []).append("started_without_verdict")
        end = re.fullmatch(r"(.+?) kernel (accepts|rejected) the solution", line)
        if end:
            events = invocations.get(end[1], [])
            if not events or events[-1] != "started_without_verdict":
                raise ValueError(f"{path}: verdict without matching invocation: {line}")
            events[-1] = "accepted" if end[2] == "accepts" else "rejected"
    return {"path": path, "sha256": sha(data), "checker_invocations": invocations,
            "final_success_marker": "Your solution is okay!" in lines,
            "both_exports_name_targets": True}


def check_roots(digests, record):
    return all(digests[k] == record[field] for k, field in
               [("Challenge.lean", "challenge_sha256"),
                ("src/Main.lean", "solution_sha256")])


def exceptional_runs(s, case, digests, cfg):
    runs = []
    for n, run in enumerate(case["comparator_runs"]):
        item = {"mode": run["mode"], "source": MANIFEST, "run_index": n,
                "reported_exit": run["exit"], "reported_accepted": run["accepted"]}
        if run.get("log_file"):
            raw = transcript(s, f"{EXCEPTIONAL}/{run['log_file']}", cfg)
            if raw["sha256"] != run["log_sha256"]:
                raise ValueError(f"transcript hash mismatch: {raw['path']}")
            item.update(evidence="raw", transcript=raw)
        else:
            item.update(evidence="manifest_only",
                        reported_checker_verdicts=verdicts(run["observations"]))
        runs.append(item)
    return {"source": MANIFEST, "manifest_root_hashes_match": check_roots(digests, case),
            "source_note": case.get("comparator_source_note"), "runs": runs}


def clifford_runs(s, name, digests):
    milestone = s.document(MILESTONE)["lean_projects"][name]
    runs = []
    ids = {}
    for p in s.document(DUAL)["projects"]:
        if p["project_id"] == name:
            for mode, r in p["verifications"].items():
                entry = {"mode": mode, "evidence": "manifest_only", "source": DUAL,
                         "reported_exit": r["exit_code"], "reported_status": r["status"],
                         "reported_checkers": [ALIASES.get(k, k) for k in r["kernels"]],
                         "verification_id": r["verification_id"],
                         "manifest_root_hashes_match": check_roots(digests, p)}
                ids[r["verification_id"]] = entry
                runs.append(entry)
    rid = milestone["verification_id"]
    item = {"mode": milestone["mode"], "reported_exit": milestone["exit_code"],
            "reported_checkers": [ALIASES.get(k, k) for k in milestone["kernels"]],
            "verification_id": rid, "manifest_root_hashes_match": check_roots(digests, milestone)}
    if rid in ids:
        if any(ids[rid][k] != v for k, v in item.items()):
            raise ValueError(f"conflicting summary for {name}, record {rid}")
        ids[rid]["also_reported_in"] = MILESTONE
    else:
        item.update(evidence="manifest_only", source=MILESTONE)
        runs.append(item)
    return {"runs": runs}


def standalone_runs(s, project, digests, cfg):
    path = f"{project}/README.md"
    content = s.read(path).decode()
    rawpath = f"{project}/receipts/comparator-paranoid.log"
    runs = []
    for mode, line, code in PROSE[project]:
        item = {"mode": mode, "source": path, "line": line, "reported_exit": code,
                "reported_checkers": PARANOID if mode == "paranoid" else PLAIN}
        if mode == "paranoid" and rawpath in s.files:
            item.update(evidence="raw", transcript=transcript(s, rawpath, cfg))
        else:
            item["evidence"] = "prose_only"
        runs.append(item)
    binding = {k: v for k, v in digests.items()
               if k in ("Challenge.lean", "src/Main.lean") and v in content}
    result = {"readme_matching_root_digests": sorted(binding), "runs": runs}
    sums = f"{project}/SHA256SUMS.txt"
    if sums in s.files:
        pairs = dict(re.findall(r"^([0-9a-f]{64}) [ *](.+)$",
                                s.read(sums).decode(), re.MULTILINE))
        paths = [n for n in [f"lean/{k}" for k in digests] + ["receipts/comparator-paranoid.log"]
                 if pairs.get(sha(s.read(f"{project}/{n}"))) == n]
        result["matching_checksum_entries"] = {"source": sums, "paths": paths}
    return result


def build(s):
    cases = {c["project"]: (k, c) for k, c in s.document(MANIFEST)["cases"].items()}
    registries = dict(re.findall(r"^  - `([^`]+)` — \[[^\]]+\]\((https://palomar-registry\.org/[^)]+)\)",
                                 s.read("README.md").decode(), re.MULTILINE))
    dependencies, entries = {}, []
    for config_path in sorted(p for p in s.files if p.endswith("/comparator.json")):
        workspace = config_path.rsplit("/", 1)[0]
        project = workspace.split("/")[0]
        name = workspace.split("/")[-1]
        s.inputs.update(p for p in s.files if p.startswith(workspace + "/"))
        cfg = s.document(config_path)
        roots = ["Challenge.lean", "src/Main.lean", "comparator.json",
                 "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        digests = {k: sha(s.read(f"{workspace}/{k}")) for k in roots}
        lock = s.document(f"{workspace}/lake-manifest.json")
        pins = {r["name"]: {"url": r["url"], "revision": r["rev"]} for r in lock["packages"]}
        dependency_id = sha(json.dumps(pins, sort_keys=True).encode())
        dependencies[dependency_id] = pins
        if project == EXCEPTIONAL:
            key, case = cases[name]
            historical = exceptional_runs(s, case, digests, cfg)
            historical["case"] = key
        elif project == CLIFFORD:
            historical = clifford_runs(s, name, digests)
        else:
            historical = standalone_runs(s, project, digests, cfg)
        entries.append({"workspace": workspace, "git_tree": s.trees[workspace],
                        "files_sha256": digests, "toolchain": s.read(f"{workspace}/lean-toolchain").decode().strip(),
                        "dependency_set": dependency_id, "comparator": cfg,
                        "release_readme_registry_url": registries.get(project),
                        "historical": historical})
    raw_paths = {run["transcript"]["path"] for e in entries
                 for run in e["historical"]["runs"] if "transcript" in run}
    if raw_paths != {p for p in s.files if "/receipts/" in p and p.endswith(".log")}:
        raise ValueError("receipt coverage differs from the pinned tree")
    return {"revision": REV, "dependency_sets": dependencies, "workspaces": entries,
            "archived_checker_binary_sha256": None, "archived_export_sha256": None}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path.cwd(), help="repository containing the release commit")
    ap.add_argument("--inventory", type=Path, default=OUTPUT)
    ap.add_argument("--write", action="store_true", help="write the generated inventory")
    ap.add_argument("--check-checkout", action="store_true",
                    help="also compare tracked source and evidence paths in this checkout to the release")
    args = ap.parse_args()
    try:
        root = subprocess.check_output(["git", "-C", str(args.repo), "rev-parse", "--show-toplevel"])
        s = Snapshot(Path(root.decode().strip()))
        inventory = build(s)
        data = (json.dumps(inventory, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()
        if args.check_checkout:
            s.check_checkout()
        if args.write:
            args.inventory.write_bytes(data)
        elif args.inventory.read_bytes() != data:
            raise ValueError("inventory differs from regeneration")
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as e:
        detail = e.output.decode().strip() if isinstance(e, subprocess.CalledProcessError) else str(e)
        sys.exit(f"Inventory check failed: {detail or 'Git could not read or match the release inputs'}")
    print(f"{len(inventory['workspaces'])} workspaces indexed at {REV}")


if __name__ == "__main__":
    main()
