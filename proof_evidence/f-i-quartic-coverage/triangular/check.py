"""Independently verify FourSyz.test and the rank of its uneliminated quartics."""
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path

from prepare import source


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def two_forms(repo):
    text = source(repo,"SplitPairRows").decode().split(
        "def pairData : Array (List ℤ) := #",1)[1].split("def decodePair",1)[0]
    forms=[]
    for row in ast.literal_eval(text.strip()):
        entries={}
        for packed in row:
            mag,pos=divmod(abs(packed)-1,2048)
            a,b=divmod(pos,64)
            require(0<=a<b<28 and (a,b) not in entries, "bad two-form coefficient")
            entries[a,b]=(mag+1)*(1 if packed>0 else -1)
        forms.append(entries)
    require(len(forms)==24,"form count")
    return forms


def quartics(repo):
    forms=two_forms(repo)
    rows=[]
    for j in range(28):
        for i in range(j):
            for g,form in enumerate(forms):
                require(len(rows)==24*(j*(j-1)//2+i)+g, "quartic indexing")
                row={}
                for (a,b),v in form.items():
                    indices=(i,j,a,b)
                    if len(set(indices))!=4:
                        continue
                    inversions=sum(x>y for k,x in enumerate(indices) for y in indices[k+1:])
                    k=tuple(sorted(indices))
                    require(k not in row,"duplicate coordinate in one exterior row")
                    row[k]=v*(-1)**inversions
                rows.append(row)
    return rows


def decode(x):
    pairs=[]
    while x:
        x,word=divmod(x,1<<32)
        key,signed=divmod(word,65536)
        pairs.append((key,(-1 if signed%2 else 1)*(signed//2)))
    require(len(pairs)<=256,"unpackR fuel exhausted")
    return pairs


def identity(n, relation, quartic):
    require(relation and relation[0][0]==n and relation[0][1]!=0,"pivot mismatch")
    require(all(k<n for k,_ in relation[1:]),"nontriangular relation")
    residual=Counter()
    for k,m in relation:
        for t,z in quartic[k].items():
            residual[t]+=z*m
    require(not any(residual.values()), "integer exterior coefficient mismatch")


def add_mod(basis, row, prime):
    x={k:v%prime for k,v in row.items() if v%prime}
    while x:
        k=min(x)
        c=x[k]
        prior=basis.get(k)
        if prior is None:
            inv=pow(c,-1,prime)
            basis[k]={i:(z*inv)%prime for i,z in x.items()}
            return True
        for i,z in prior.items():
            r=(x.get(i,0)-c*z)%prime
            if r:
                x[i]=r
            elif i in x:
                del x[i]
    return False


def packed_tsv(data):
    return ''.join(f'{n}\t{v}\n' for n,v in enumerate(data) if v).encode()


def stats(relations, start, end):
    selected=[(n,r) for n,r in enumerate(relations) if start<=n<end and r]
    most=max(len(r) for _,r in selected)
    return {"tested":end-start,"zero_lookups":end-start-len(selected),
            "nonzero_relations":len(selected),"total_relation_terms":sum(len(r) for _,r in selected),
            "longest_relation_terms":most,
            "longest_relation_rows":[n for n,r in selected if len(r)==most],
            "max_abs_coefficient":max(abs(v) for _,r in selected for _,v in r)}


def check(repo, data):
    require(len(data)==9072 and all(v>=0 for v in data),"table domain")
    forms=quartics(repo)
    relations=[decode(v) for v in data]
    for n,r in enumerate(relations):
        if r: identity(n,r,forms)
    prime=101
    pivots={}
    for n,row in enumerate(forms):
        if not data[n]:
            require(add_mod(pivots,row,prime), f"free quartic {n} dependent mod {prime}")
    return {"full":stats(relations,0,9072),"part1_2016_inclusive_3024_exclusive":stats(relations,2016,3024),
            "free_row_rank_mod_101":len(pivots),
            "raw_exterior_terms":sum(map(len,forms)),
            "ordered_nonzero_lookup_tsv_sha256":sha256(packed_tsv(data)).hexdigest()}


if __name__=="__main__":
    import sys, json
    repo=Path(sys.argv[1])
    values=[int(v) for v in Path(sys.argv[2]).read_text().splitlines()]
    print(json.dumps(check(repo,values),indent=2))
