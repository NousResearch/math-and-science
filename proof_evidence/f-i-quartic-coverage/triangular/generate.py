"""Independently reconstruct the ordered FourSyz rational relation table."""
from fractions import Fraction
from math import lcm

from check import require, two_forms


def subtract_multiple(a, factor, b):
    for k,v in b.items():
        w=a.get(k,0)-factor*v
        if w:
            a[k]=w
        else:
            a.pop(k,None)


def cubic_kernel(forms):
    pivots={}
    kernel=[]
    for j in range(28):
        for g,form in enumerate(forms):
            x={tuple(sorted((j,a,b))):v*(-1)**((j>a)+(j>b))
               for (a,b),v in form.items() if j not in (a,b)}
            y={24*j+g:1}
            while x:
                lead=min(x)
                prior=pivots.get(lead)
                if prior is None:
                    pivots[lead]=(x,y)
                    break
                a,b=prior
                factor=Fraction(x[lead],a[lead])
                subtract_multiple(x,factor,a)
                subtract_multiple(y,factor,b)
            else:
                kernel.append(y)
    return kernel


def code(i,j,g):
    return 24*(j*(j-1)//2+i)+g


def reduce_into(basis, row):
    while row:
        k=max(row)
        w=basis.get(k)
        if w is None:
            basis[k]=row
            return
        subtract_multiple(row,Fraction(row[k],w[k]),w)


def encode(row):
    den=lcm(*(v.denominator for v in row.values()))
    value=0
    for k,v in sorted(row.items()):
        z=v.numerator*(den//v.denominator)
        word=(k<<16)+2*abs(z)+(z<0)
        require(0<=k<9072 and 0<2*abs(z)+(z<0)<65536, "encoded word overflow")
        value=(value<<32)+word
    return value


def generate(repo):
    forms=two_forms(repo)
    kernel=cubic_kernel(forms)
    basis={}
    for relation in kernel:
        for j in range(28):
            lifted={}
            for k,v in relation.items():
                i,g=divmod(k,24)
                if j<i:
                    lifted[code(j,i,g)]=v
                elif i<j:
                    lifted[code(i,j,g)]=-v
            reduce_into(basis,lifted)
    lifted_rank=len(basis)
    commutators={}
    for g,fg in enumerate(forms):
        for h in range(g+1,24):
            fh=forms[h]
            row={code(i,j,h):v for (i,j),v in fg.items()}
            row.update({code(i,j,g):-v for (i,j),v in fh.items()})
            reduce_into(commutators,dict(row))
            reduce_into(basis,row)
    values=[0]*9072
    for n,r in basis.items():
        values[n]=encode(r)
    return values,{"cubic_kernel_dimension":len(kernel),"lifted_cubic_generators":28*len(kernel),
                   "lifted_cubic_rank":lifted_rank,"commutativity_generators":276,
                   "commutativity_rank":len(commutators),"combined_relation_rank":len(basis),
                   "intersection_dimension":lifted_rank+len(commutators)-len(basis)}


if __name__=="__main__":
    import sys
    from pathlib import Path
    from hashlib import sha256
    from check import packed_tsv
    v,stats=generate(Path(sys.argv[1]))
    print(stats)
    print(sha256(packed_tsv(v)).hexdigest())
