#!/usr/bin/env python3
"""Check the E IX quaternionic generators and reduced dimension arithmetic."""
from itertools import combinations
from math import comb


def require(condition, subject):
    if not condition:
        raise ValueError(subject)


def sp1_complex(g, row, col):
    """The g>=133 branches of e7sp1Complex in the frozen E IX challenge."""
    rs, r56 = divmod(row, 56)
    cs, c56 = divmod(col, 56)
    if r56 != c56:
        return 0, 0
    if g == 133:
        return 0, (1 if rs == 0 else -1) if rs == cs else 0
    if g == 134:
        return (cs-rs if rs != cs else 0), 0
    return 0, int(rs != cs)


def sp1_real(g, row, col):
    """Translate e7sp1Entry, including the partner112 signs."""
    r0, c0 = row % 56, col % 56
    partner, sign = (84+c0, 1) if c0 < 28 else (56+c0-28, -1)
    a, b = sp1_complex(g, r0, c0)
    c, d = sp1_complex(g, r0, partner)
    if row < 56:
        return a+sign*c if col < 56 else -(b-sign*d)
    return b+sign*d if col < 56 else a-sign*c


def signed_permutation(g):
    mapping = []
    for col in range(112):
        terms = [(row, sp1_real(g,row,col)) for row in range(112) if sp1_real(g,row,col)]
        require(len(terms) == 1 and abs(terms[0][1]) == 1, (g, col))
        mapping.append(terms[0])
    require(len({r for r, sign in mapping}) == 112, (g, 'permutation'))
    return mapping


def compose(left, right):
    return [(left[row][0], sign * left[row][1]) for row,sign in right]


def check_sp1():
    matrices = [signed_permutation(g) for g in range(133, 136)]
    minus_identity = [(i, -1) for i in range(112)]
    require(all(compose(m,m) == minus_identity for m in matrices), 'generator squares')
    for a,b in combinations(matrices, 2):
        require(compose(a,b) == [(r,-s) for r,s in compose(b,a)], 'anticommutation')
    print('E IX: the three 112-dimensional generators square to -I and anticommute pairwise.')


def dimensions():
    cases = [('E III',32,45,1440,(451,3520,31,419,1)),
             ('E VII',54,78,4212,(1353,20592,53,1299,1)),
             ('E IX',112,133,14896,(6083,213024,111,5972,0))]
    for name,n,dim_h,dim_i3,expected in cases:
        q2 = comb(n,2)-dim_h
        q3 = comb(n,3)-dim_i3
        d1 = n-1
        h2 = int(name != 'E IX')
        d2 = q2-d1-h2
        require((q2,q3,d1,d2,h2)==expected, name)
        print(name, f'Q2={q2}, Q3={q3}, ranks={d1}/{d2}, dim H2={h2}')
        if name == 'E IX':
            total = 2*(1+n+q2+q3)
            require(total == 438440 and total < 2**55 and 2*d2 == 11944, 'E IX completion')
            print(f'E IX: palindromic rank {total}, middle order {2*d2}.')


if __name__ == '__main__':
    check_sp1()
    dimensions()
