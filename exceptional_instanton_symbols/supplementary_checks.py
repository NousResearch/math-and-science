"""Independent exact calculations for the accompanying paper. Python 3.9+, no packages."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial, gcd, prod
from fractions import Fraction


def require(truth, msg):
    if not truth:
        raise ValueError(msg)


def sign(s, t):
    return (-1) ** sum(a > b for a in s for b in t)


def wedge(t, f):
    return {tuple(sorted(t+p)): c*sign(t,p) for p,c in f.items() if not set(p).intersection(t) and c}


def insert(piv, v):
    """Store a primitive pivot or reduce to zero; rational span is invariant."""
    v = dict(v)
    while v:
        r = max(v)
        if r not in piv:
            piv[r] = v
            return
        u = piv[r]
        a, b = u[r], v[r]
        v = {i: a*v.get(i,0)-b*u.get(i,0) for i in v.keys() | u.keys()}
        v = {i:c for i,c in v.items() if c}
        g = gcd(*v.values())
        v = {i:c//g for i,c in v.items()}


def rank(cols):
    piv = {}
    for v in cols:
        insert(piv,v)
    return len(piv)


def su8():
    subsets = list(combinations(range(8),4))
    idx = {s:i for i,s in enumerate(subsets)}
    dual = [tuple(a for a in range(8) if a not in s) for s in subsets]
    generators = []
    for a,b in [(k,k) for k in range(7)]+[(a,b) for a in range(8) for b in range(8) if a!=b]:
        f = {}
        for j,s in enumerate(subsets):
            if a==b:
                h = int(a in s)-int(7 in s); m=j
            elif b in s and a not in s:
                u=tuple(z for z in s if z!=b); m=idx[tuple(sorted((*u,a)))]
                h=(-1)**(s.index(b)+sum(z<a for z in u))
            else:
                continue
            i=idx[dual[m]]
            if h and i<j:
                f[i,j]=h*sign(subsets[i],dual[i])
        w=tuple(1+int(t==b)-int(t==a) for t in range(8))
        require(all(tuple(int(t in subsets[i])+int(t in subsets[j]) for t in range(8))==w for i,j in f), 'mixed incidence in generator')
        generators.append((w,f))
    def orbit(w):
        return factorial(len(w))//prod(factorial(n) for n in Counter(w).values())
    def calc(k,deleted):
        piv=defaultdict(dict)
        for t in combinations(range(int(deleted),70),k-2):
            wt=tuple(sum(a in subsets[i] for i in t) for a in range(8))
            for w,f in generators:
                z=tuple(x+y for x,y in zip(w,wt))
                key=tuple(sorted(z[:4])+sorted(z[4:])) if deleted else tuple(sorted(z))
                if key != z:
                    continue
                v=wedge(t, {p:c for p,c in f.items() if not deleted or 0 not in p})
                if v:
                    insert(piv[z],v)
        multiplicity={z:orbit(z[:4])*orbit(z[4:]) if deleted else orbit(z) for z in piv}
        return sum(len(piv[z])*m for z,m in multiplicity.items()),sum(multiplicity.values()),len(piv)
    checks=[((63,57,2),(63,57,5)),((4340,1526,4),(4277,1510,30)),((145355,12139,14),(141078,11970,135))]
    for k,target in enumerate(checks,2):
        got=calc(k,False),calc(k,True)
        require(got==target,'E V rank mismatch')
        print('E V',k,'full/deleted (ideal rank, occupied profiles, orbits):',*got)


def cayley_plane():
    """Build the sixteen cubic F II wedge blocks in the paper's Fano basis."""
    cycles = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6),
              (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    # L_a sends e_i to oct_sign[a,i] times e_(a XOR i).
    oct_sign = {(0, a): 1 for a in range(8)}
    for a in range(1, 8):
        oct_sign[a, 0] = 1
        oct_sign[a, a] = -1
    for a, b, c in cycles:
        for i, j in [(a, b), (b, c), (c, a)]:
            oct_sign[i, j] = 1
            oct_sign[j, i] = -1

    def gamma(a, column):
        if a == 8:
            return column, 1 if column < 8 else -1
        unit = column % 8
        target = unit ^ a
        if column < 8:   # Lower block L_a transpose.
            return target + 8, oct_sign[a, target]
        return target, oct_sign[a, unit]

    columns = defaultdict(list)
    for a, b in combinations(range(9), 2):
        form = {}
        for j in range(16):
            mid, first_sign = gamma(b, j)
            i, second_sign = gamma(a, mid)
            if i < j:
                form[i, j] = first_sign * second_sign
        for k in range(16):
            col = wedge((k,), form)
            blocks = {i ^ j ^ l for i, j, l in col}
            require(len(blocks) == 1, 'F II column crosses XOR blocks')
            columns[blocks.pop()].append(col)

    for h in range(16):
        triples = [t for t in combinations(range(16), 3) if t[0] ^ t[1] ^ t[2] == h]
        require((len(triples), len(columns[h])) == (35, 36), 'F II block size')
        rows = [[col.get(t, 0) for col in columns[h]] for t in triples]
        gram = [[sum(x*y for x, y in zip(r, s)) for s in rows] for r in rows]
        for i, r in enumerate(gram):
            for j, s in enumerate(gram):
                require(22*r[j] - sum(x*y for x, y in zip(r, s)) == 72*(i == j),
                        'F II scaled right-inverse identity')
        # Signs coincide modulo two. Count column vectors in a 35-dimensional target.
        binary_columns = {tuple(col.get(t, 0) % 2 for t in triples) for col in columns[h]}
        require(len(binary_columns) == 15, 'F II mod-two column count')
    print('F II: all 16 cubic blocks give 72 I, with 15 distinct columns per block mod 2')


def type_g():
    # Apply x_i -> sqrt(3) x_i for i<4 to the six two-forms in the paper.
    forms=[{(0,5):3,(1,4):-3,(2,7):3,(3,6):-3,(4,7):-2,(5,6):-2},
           {(0,4):-3,(1,5):-3,(2,6):-3,(3,7):-3,(4,6):-2,(5,7):2},
           {(0,1):9,(2,3):9,(4,5):1,(6,7):1},
           {(0,3):3,(1,2):-3,(4,7):1,(5,6):-1},
           {(0,2):-3,(1,3):-3,(4,6):-1,(5,7):-1},
           {(0,1):3,(2,3):-3,(4,5):1,(6,7):-1}]
    I=[wedge((i,),f) for i in range(8) for f in forms]
    require((rank(forms),rank(I),rank(I[:0]+[wedge((i,),f) for i in range(8) for f in forms[:3]]))==(6,40,24),'G ideal or semisimple factor')
    for a,want in [(0,(7,15)),(4,(7,14))]:
        w=lambda k:[wedge((a,),{p:1}) for p in combinations(range(8),k)]
        got=rank(forms+w(1))-6,rank(I+w(2))-40
        require(got==want,'G axis');print('G axis',a,'ranks',*got,'defect',22-sum(got))
    beta={(0,1):6,(0,7):-1,(1,6):1}
    require(rank(I+[wedge((4,),beta)])==40 and rank(forms+[wedge((4,),{(i,):1}) for i in range(8)]+[beta])==14,'G cocycle or nonboundary')
    rhs=defaultdict(int)
    for a,g,c in ((0,3,6),(2,2,3),(2,5,-3),(4,2,2),(4,5,6),(6,0,2)):
        for p,k in wedge((a,),forms[g]).items(): rhs[p]+=c*k
    require({p:k for p,k in rhs.items() if k}=={p:6*k for p,k in wedge((4,),beta).items()},'G explicit boundary identity')
    # Contract after the diagonal basis change. On vectors this is the dual
    # transformation; diagonal rescaling leaves coordinate lines unchanged.
    for vector,want in [({0:1},5),({4:1},5),({0:1,6:2},6)]:
        tangents=[]
        for f in forms:
            v=defaultdict(int)
            for (i,j),c in f.items():
                v[j]+=vector.get(i,0)*c;v[i]-=vector.get(j,0)*c
            tangents.append({k:n for k,n in v.items() if n})
        require(rank(tangents)==want,'G stabilizer dimension')


def balances():
    quad=[(42,36,825,1470,10010,28638,27204),(40,38,742,1480,8400,27375,25933),
          (32,46,450,1440,3520,20803,19409),(70,63,2352,4340,50400,145355,141078),
          (64,69,1947,4352,37312,132731,128448),(128,120,8008,15232,326144,951956,936844),
          (112,136,6080,15120,212800,823788,808804),(28,24,354,644,2632,8036,7416)]
    for n,m,q2,w,q3,f,d in quad:
        r1,r2,r3=n-1,comb(n-1,2)-m,comb(n-1,3)-f+d
        require(r1+r2==q2 and r2+r3==q3,'axis rank balance')
    for n,m,q2,w,q3 in [r[:5] for r in quad]+[(26,52,273,1326,1274),(54,79,1352,4212,20592),(16,36,84,560,0),(8,6,22,40,16)]:
        require(w==n*(m-1) and q3+w==comb(n,3) and q2+m==comb(n,2),'dimension balance')
    require(1-Fraction(6,5)*2*Fraction(7,27)==Fraction(17,45),'transverse bound')
    print('12 dimension balances; 8 axis rank balances; E VII bound 17/45')

if __name__=='__main__':
    balances();cayley_plane();type_g();su8()
