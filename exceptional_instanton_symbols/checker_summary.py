"""Regenerate the exceptional cases' historical README table from the release Git objects."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


REV = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PROJECT = "exceptional_instanton_symbols"
HOST = "https://github.com/NousResearch/math-and-science"
BLOB = f"{HOST}/blob/{REV}/{PROJECT}"
BEGIN = "<!-- BEGIN frozen exceptional checker summary -->"
END = "<!-- END frozen exceptional checker summary -->"
CHECKERS = ["Lean default", "Lean paranoid", "nanoda", "lean4lean", "con-leche", "con-ron"]
EARLIER = "receipts/E-VIII-plain.log"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def outcomes(data):
    """Keep each invocation, including a checker that starts and then disappears."""
    events = {}
    for line in data.decode().splitlines():
        start = re.fullmatch(r"Running (.+) kernel on solution", line)
        stop = re.fullmatch(r"(.+) kernel (accepts|rejected) the solution", line)
        if start:
            name = start[1]
            if name not in CHECKERS:
                raise ValueError(f"Unknown checker {name}")
            events.setdefault(name, []).append("...")
        elif stop:
            name = stop[1]
            if not events.get(name) or events[name][-1] != "...":
                raise ValueError(f"Unexpected checker verdict: {line}")
            events[name][-1] = "+" if stop[2] == "accepts" else "−"
    return events


def render(repo):
    prefix = f"{REV}:{PROJECT}/"
    manifest = json.loads(git(repo, "show", prefix + "verification.json"))
    trees = {}
    for row in git(repo, "ls-tree", prefix + "lean").decode().splitlines():
        meta, name = row.split("\t")
        trees[name] = meta.split()[2]
    available = set(git(repo, "ls-tree", "--name-only", prefix + "receipts").decode().splitlines())
    seen = set()
    accepted = {checker: set() for checker in CHECKERS}
    full = set()
    detail = []
    earlier = []
    unarchived = 0
    for case, record in manifest["cases"].items():
        project = record["project"]
        tree = trees.pop(project)
        for filename, field in [("Challenge.lean", "challenge_sha256"), ("src/Main.lean", "solution_sha256")]:
            data = git(repo, "show", prefix + f"lean/{project}/{filename}")
            if sha256(data).hexdigest() != record[field]:
                raise ValueError(f"Unexpected root digest: {project}/{filename}")
        source = f"[`{tree[:10]}`]({HOST}/tree/{REV}/{PROJECT}/lean/{project})"
        for run in record["comparator_runs"]:
            if not run.get("log_file"):
                unarchived += 1
                continue
            path = run["log_file"]
            data = git(repo, "show", prefix + path)
            if sha256(data).hexdigest() != run["log_sha256"] or path in seen:
                raise ValueError(f"Invalid or repeated transcript: {path}")
            seen.add(path)
            target = record["namespace"] + ".main_theorem"
            exports = {module for names, module in re.findall(
                r"^Exporting #\[(.*)\] from (Challenge|Main)$", data.decode(), re.MULTILINE)
                if target in names.split(", ")}
            if exports != {"Challenge", "Main"} or not path.endswith(f"-{run['mode']}.log"):
                raise ValueError(f"Transcript target or mode disagrees with {case}: {path}")
            events = outcomes(data)
            success = "Your solution is okay!" in data.decode().splitlines()
            status = run["exit"]
            row = [case, run["mode"], source] + [
                " ".join(events.get(k, [])) or "·" for k in CHECKERS
            ] + ["?" if status is None else str(status), f"[log]({BLOB}/{path})"]
            if path == EARLIER:
                if "predate removal of an unused declaration" not in record.get("comparator_source_note", ""):
                    raise ValueError("E VIII earlier-source attribution is missing")
                row[2] = "earlier, tree unknown"
                earlier.append(row)
                continue
            detail.append(row)
            for checker, attempts in events.items():
                if "+" in attempts:
                    accepted[checker].add(case)
            if (run["mode"] == "paranoid" and status == 0 and success
                    and all(events.get(k) and all(x == "+" for x in events[k]) for k in CHECKERS)):
                full.add(case)
    if trees or seen != {"receipts/" + p for p in available} or len(earlier) != 1:
        raise ValueError("Case, transcript, or source-scope coverage is incomplete")
    total = len(manifest["cases"])
    def count(k):
        return f"{len(accepted[k])}/{total}"
    lines = [
        BEGIN,
        "",
        f"At [release `{REV[:7]}`]({HOST}/tree/{REV}), {len(detail)} transcripts are associated "
        f"with the published case sources. **{count('Lean default')}** cases have a recorded Lean default "
        f"acceptance and **{count('Lean paranoid')}** have a Lean paranoid acceptance. "
        f"The other acceptance counts are **{count('nanoda')}** for nanoda, **{count('lean4lean')}** "
        f"for lean4lean, **{count('con-leche')}** for con-leche and **{count('con-ron')}** for con-ron.",
        "",
        f"**{len(full)}/{total}** completed a six-check paranoid run with all invocations accepted, "
        f"the comparator's final success message and manifest-reported exit 0 ({', '.join(sorted(full))}). "
        f"The {unarchived} additional manifest entries without raw logs are excluded. "
        "E VIII’s plain run belongs to an earlier source snapshot.",
        "",
        "<details><summary>Historical transcripts and source associations</summary>",
        "",
        f"Each linked tree identifies the frozen workspace in Git. The [manifest]({BLOB}/verification.json) "
        "associates it with the listed logs and supplies the per-file and transcript SHA-256 digests. "
        "The logs themselves print no complete runtime source digest. Each checker column shows "
        "one symbol per invocation, in order. `+` means accepted, `−` means rejected, `...` means "
        "started without a printed verdict and `·` means no recorded start. The manifest supplies "
        "the process exit. `?` means unknown.",
        "",
        "| Case | Mode | Source | Lean default | Lean paranoid | nanoda | lean4lean | con-leche | con-ron | Exit | Transcript |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | ---: | --- |",
    ]
    for row in detail + earlier:
        lines.append("| " + " | ".join(row) + " |")
    lines.extend([
        "",
        "</details>",
        "",
        END,
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update only the generated README block")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent,
                        help="local Git checkout containing the release objects")
    parser.add_argument("--readme", type=Path, default=Path(__file__).with_name("README.md"))
    args = parser.parse_args()
    current = args.readme.read_text(encoding="utf-8")
    if current.count(BEGIN) != 1 or current.count(END) != 1:
        parser.exit(1, "Expected one pair of README markers\n")
    before, _, tail = current.partition(BEGIN)
    _, end, after = tail.partition(END)
    if not end:
        parser.exit(1, "README markers are out of order\n")
    updated = before + render(args.repo) + after
    if args.write:
        args.readme.write_text(updated, encoding="utf-8")
    elif current != updated:
        parser.exit(1, "README checker summary differs from the release evidence\n")
    print(f"Verified historical checker summary at {REV}")


if __name__ == "__main__":
    main()
