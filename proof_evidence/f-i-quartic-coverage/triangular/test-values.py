"""Independently check FourSyz.test against the extracted original Lean table."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import gzip
from pathlib import Path
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo",required=True,type=Path)
parser.add_argument("--table",required=True,type=Path)
parser.add_argument("--rank-helper",required=True,type=Path)
opt=parser.parse_args()
from importlib.util import spec_from_file_location, module_from_spec
if sha256(opt.rank_helper.read_bytes()).hexdigest()!="83b11e46d711127f02ee3ec2908d8a1d488a099511b477e5d074a65db122dfab":
    raise SystemExit("Unexpected source-bound direct_rank.py helper")
spec=spec_from_file_location("direct_rank",opt.rank_helper)
rank=module_from_spec(spec)
spec.loader.exec_module(rank)
table_bytes=opt.table.read_bytes()
if table_bytes[:2]==b"\x1f\x8b":table_bytes=gzip.decompress(table_bytes)
if sha256(table_bytes).hexdigest()!="06a277c85cb3da9db54114af9afeee2e4d779304c530e01f48d95a4efa0de00d":
    raise SystemExit("Original literal table failed its SHA-256 check")
src={name:rank.source(opt.repo,name) for name in rank.PINS}
forms=rank.reconstruct(src)
rank.check_pair_data(src["SplitPairRows"],forms)
lexrows=list(rank.quartic_rows(forms))
colexrows=[None]*9072
for serial,(i,j) in enumerate(combinations(range(28),2)):
    start=(j*(j-1)//2+i)*24
    colexrows[start:start+24]=lexrows[24*serial:24*serial+24]
if not all(isinstance(r,dict) for r in colexrows):raise SystemExit("Pair enumeration omitted rows")
def unpack(x):
    terms=[]
    while x:
        x,chunk=divmod(x,2**32)
        k,v=divmod(chunk,2**16)
        terms.append((k,-(v//2) if v%2 else v//2))
    return terms
def residual(terms):
    r=Counter()
    for k,v in terms:
        for c,w in colexrows[k].items():r[c]+=v*w
    return {k:w for k,w in r.items() if w}
rows={}
for s in table_bytes.decode("ascii").splitlines():
    n,x=map(int,s.split())
    if not 0<=n<9072 or n in rows or x<=0:raise SystemExit("Invalid populated table position")
    terms=unpack(x)
    if not 1<=len(terms)<=256 or terms[0][0]!=n or terms[0][1]==0 or any(k>=n or v==0 for k,v in terms[1:]):
        raise SystemExit(f"Malformed triangular relation {n}")
    if residual(terms):raise SystemExit(f"Nonzero quartic relation at index {n}")
    rows[n]=terms
if len(rows)!=1036:raise SystemExit("Unexpected populated count")
n=next(n for n in rows if colexrows[n])
head,*tail=rows[n]
altered=[(head[0],head[1]+1)]+tail
bad=residual(altered)
if bad!=colexrows[n] or not bad:raise SystemExit("The one-coefficient negative control failed")
scope={i:t for i,t in rows.items() if 2016<=i<3024}
print(json.dumps({"domain":9072,"structural_zero_tips":9072-len(rows),"populated_relations":len(rows),
                  "integer_coordinates_in_relations":sum(map(len,rows.values())),
                  "max_terms":max(map(len,rows.values())),"greatest_rows":[i for i,t in rows.items() if len(t)==max(map(len,rows.values()))],
                  "expensive_segment":{"begin_inclusive":2016,"end_exclusive":3024,"zero":1008-len(scope),"nonzero":len(scope),"max_terms":max(map(len,scope.values())),"greatest_rows":[i for i,t in scope.items() if len(t)==max(map(len,scope.values()))]},
                  "violations":0,"negative_control":{"index":n,"changed_pivot_coefficient_from":head[1],"changed_to":head[1]+1,"nonzero_residual_coordinates":len(bad)}},indent=2))
