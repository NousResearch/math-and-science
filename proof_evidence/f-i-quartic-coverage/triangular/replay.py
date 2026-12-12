"""Reconstruct the F I triangular certificate, check its identities and certify its rank."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import check, decode, identity, packed_tsv, quartics, require
from generate import generate
from prepare import BASE, MODULES, PROJECT, driver, source

HERE = Path(__file__).resolve().parent


def controls(repo, values):
    n = 2160
    r = decode(values[n])
    rows = quartics(repo)
    tail_forward = [r[0], (n, r[1][1]), *r[2:]]
    bad_pivot = [(n+1, r[0][1]), *r[1:]]
    cases = [(bad_pivot,"pivot mismatch"), (tail_forward,"nontriangular relation")]
    for mutated, expected in cases:
        try:
            identity(n,mutated,rows)
        except ValueError as exc:
            require(str(exc)==expected, f"unexpected mutation outcome: {exc}")
        else:
            raise ValueError(f"mutation passed: {expected}")
    omitted = values.copy()
    omitted[n] = 0
    try:
        check(repo, omitted)
    except ValueError as exc:
        require(str(exc) == f"free quartic {n} dependent mod 101",
                f"unexpected modular mutation outcome: {exc}")
    else:
        raise ValueError("one omitted relation incorrectly passed the free rank check")
    return {"wrong_leading_row_rejected": True, "forward_reference_rejected": True,
            "omitted_relation_rejected_by_mod_101_at": n}


def replay(repo, rank_helper, lean):
    provenance=json.loads((HERE/"provenance.json").read_text())
    receipt=json.loads((HERE/"receipt.json").read_text())
    for name in MODULES:
        require(sha256(source(repo,name)).hexdigest()==receipt["source_sha256"][name],
                f"frozen source hash differs for {name}")
    packet = HERE/"four-syzygy-table.tsv.gz"
    compressed=packet.read_bytes()
    require(sha256(compressed).hexdigest()==provenance["compressed_tsv_sha256"],"gzip digest")
    archived=gzip.decompress(compressed)
    require(sha256(archived).hexdigest()==provenance["decompressed_tsv_sha256"],"table digest")
    values, origins=generate(repo)
    require(packed_tsv(values)==archived,"reconstructed rational table differs")
    result={"frozen_commit":BASE,"relation_origins":origins,"rank_and_identities":check(repo,values),
            "negative_controls":controls(repo,values)}
    require(result==receipt["result"],"independent replay differs")

    # Reconstruct the generators from the six-dimensional matrices as a second route.
    helper=rank_helper.resolve()
    saved_numeric=(HERE/"numeric-result.json").read_bytes()
    require(sha256(saved_numeric).hexdigest()==provenance["numeric_result_sha256"],"numeric receipt hash")
    secondary=subprocess.check_output([sys.executable,"-B",str(HERE/"test-values.py"),
        "--repo",str(repo),"--table",str(packet),"--rank-helper",str(helper)])
    require(json.loads(secondary)==json.loads(saved_numeric),"six-dimensional reconstruction differs")

    if lean:
        version=subprocess.check_output([lean,"--version"],cwd=repo/PROJECT,text=True)
        require("4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version,
                "expected Lean 4.35.0 at the frozen toolchain commit")
        with TemporaryDirectory() as temp:
            path=Path(temp)/"Evaluate.lean"
            raw=driver(repo).encode()
            require(sha256(raw).hexdigest()==receipt["literal_driver_sha256"],"native driver hash")
            path.write_bytes(raw)
            output=subprocess.check_output([lean,"-j1","-s","32768","--run",str(path)],cwd=repo/PROJECT)
            require(sha256(output).hexdigest()==receipt["literal_dense_output_sha256"],
                    "native source output digest")
            require([int(n) for n in output.splitlines()]==values,"literal table differs")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--rank-helper",type=Path,default=HERE.parent/"direct_rank.py")
    parser.add_argument("--lean",help="also elaborate the original syzTable%% macro and evaluate all tests")
    args=parser.parse_args()
    replay(args.repo.resolve(),args.rank_helper,args.lean)
