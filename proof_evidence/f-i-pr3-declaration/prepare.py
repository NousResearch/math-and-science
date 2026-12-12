"""Reproduce two reduced proof environments from their pinned Git inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

BASE = "0cd09ee741e400dbb8fa2f08b53485259d3eca32"
PR = "8a69f727c82956ed844b17b0c5f9137ded4dc877"
SCOPE = "exceptional_instanton_symbols/lean/f4-sp3-sp1-instanton-elliptic-complex"
COVER = "src/Lemmas/RelQuarticCover.lean"
THEOREM = "F4Sp3Sp1InstantonComplex.RelQ.audit_val_enrich"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def run(repo, output, pr_file):
    def source(revision, path):
        if revision == PR and path == COVER and pr_file:
            data = pr_file.read_bytes()
            if blob(data) != "8f4f889878da231cf385bb959ce4cf654d81c716":
                raise ValueError("PR #3 file differs from the pinned Git blob")
            return data
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{revision}:{SCOPE}/{path}"])

    source_path = lambda name: f"src/Lemmas/{name}.lean"
    def span(version, path, start, finish, output_path):
        data = source(version, path)
        raw = data.decode("utf-8")
        s = raw.index(start)
        e = raw.index(finish, s)
        a = len(raw[:s].encode())
        b = len(raw[:e].encode())
        copied = data[a:b]
        return copied.decode(), {
            "commit": version, "file": f"{SCOPE}/{path}", "git_blob": blob(data),
            "source_sha256": sha(data), "source_byte_offsets_half_open": [a,b],
            "source_unicode_offsets_half_open": [s,e],
            "source_line_first": 1 + raw.count("\n",0,s),
            "source_next_line": 1 + raw.count("\n",0,e),
            "chunk_sha256": sha(copied), "output_file": output_path,
        }

    for label,version,start in [("original",BASE,"private lemma small"),("pr3",PR,"private lemma enrich_cons")]:
        target = output / label
        (target / "src/Lemmas").mkdir(parents=True,exist_ok=True)
        extracted = []
        support_path = "src/Lemmas/Support.lean"
        cover_path = "src/Lemmas/RelQuarticCover.lean"
        def take(path, begin, end, output_path, revision=BASE):
            txt, trace = span(revision,path,begin,end,output_path)
            extracted.append((txt,trace))
            return txt

        support = (
            "import Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Mathlib.Data.Nat.ModEq\n\n"
            "namespace F4Sp3Sp1InstantonComplex.ZRows\n"
            + take(source_path("SplitSparseCheck"), "abbrev Row (A", "def scale {", support_path)
            + "end F4Sp3Sp1InstantonComplex.ZRows\n\nnamespace F4Sp3Sp1InstantonComplex.C3Sparse\nopen ZRows\n"
            + take(source_path("SplitTripleRows"), "lemma valCons {", "lemma lift_spec ", support_path)
            + "end F4Sp3Sp1InstantonComplex.C3Sparse\n\nnamespace F4Sp3Sp1InstantonComplex.RelQ\n"
            + take(source_path("RelQuarticWitness"),"abbrev ZL :=","private def den ",support_path)
            + "end F4Sp3Sp1InstantonComplex.RelQ\n"
        )
        block = take(COVER,start,"private theorem ins_small",cover_path,version)
        original = source(BASE,COVER).decode()
        signature = next(l for l in original.splitlines() if l.startswith("private theorem val_enrich "))
        signature = signature.replace("private theorem val_enrich","theorem audit_val_enrich").split(" := by")[0]
        intro = "namespace F4Sp3Sp1InstantonComplex.RelQ\nopen C3Sparse ZRows\nnoncomputable section\n"
        end = "end\nend F4Sp3Sp1InstantonComplex.RelQ\n"
        contents = {
            support_path:support,
            cover_path:"import Lemmas.Support\n"+intro+block+signature+" := val_enrich r h k hk\n"+end,
            "src/Main.lean":"import Lemmas.RelQuarticCover\n",
            "src/Statements.lean":"import Lemmas.Support\n",
            "Challenge.lean":"import Lemmas.Support\n"+intro+signature+" := by sorry\n"+end,
        }
        for path, text in contents.items():
            (target/path).write_bytes(text.encode())
        for path in ["lean-toolchain","lake-manifest.json","lakefile.toml"]:
            (target/path).write_bytes(source(BASE,path))
        cfg=json.loads(source(BASE,"comparator.json"))
        cfg["theorem_names"]=[THEOREM]
        (target/"comparator.json").write_text(json.dumps(cfg,indent=2)+"\n")
        offsets=[]
        for fragment, trace in extracted:
            data=(target/trace["output_file"]).read_bytes()
            chunk=fragment.encode()
            assert data.count(chunk)==1
            start_byte=data.index(chunk)
            trace["output_byte_offsets_half_open"]=[start_byte,start_byte+len(chunk)]
            offsets.append(trace)
        binding={"variant":label,"source_commit":version,"source_chunks":offsets,
            "generated_files_sha256":{
                p.relative_to(target).as_posix():sha(p.read_bytes()) for p in sorted(target.rglob("*"))
                if p.is_file() and ".lake" not in p.relative_to(target).parts and p.name!="binding.json"}}
        (target/"binding.json").write_text(json.dumps(binding,indent=2)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--pr-file",type=Path,help="Exact PR #3 changed source file when its Git commit is unavailable locally")
    args=parser.parse_args()
    if args.output.exists():
        raise SystemExit("Choose a new output directory to preserve earlier receipts")
    run(args.repo,args.output,args.pr_file)
