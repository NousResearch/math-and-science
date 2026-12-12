#!/usr/bin/env python3
"""Check the retained type G factor at the three lines identified in issue #35."""
from itertools import combinations
from pathlib import Path
from verify_g_rank_locus import (
    echelon, exterior, generators, require, wedge_at,
)


def quaternion_matrices(forms):
    result = []
    for form in forms:
        entries = {}
        for (i, j), value in form.items():
            require((i < 4) == (j < 4), 'no mixed sqrt(3) entries in removed triple')
            scale = 3 if i < 4 else 1
            require(value % scale == 0, 'integer orthonormal generator')
            entries[i, j] = value // scale
            entries[j, i] = -value // scale
        result.append([[entries.get((i,j), 0) for j in range(8)] for i in range(8)])
    return result


def multiply(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(8)) for j in range(8)] for i in range(8)]


def main(root):
    base = root / 'exceptional_instanton_symbols/lean/g2-so4-instanton-obstruction'
    forms = generators(base / 'Challenge.lean')
    require(generators(base / 'src/Lemmas/Data.lean') == forms, 'matching generator definitions')
    retained, removed = forms[:3], forms[3:]
    minus_identity = [[-(i == j) for j in range(8)] for i in range(8)]
    mats = quaternion_matrices(removed)
    require(all(multiply(m,m) == minus_identity for m in mats), 'removed generators square to -I')
    for a,b in combinations(mats, 2):
        ab, ba = multiply(a,b), multiply(b,a)
        require(all(m+n == 0 for ar,br in zip(ab,ba) for m,n in zip(ar,br)), 'anticommutation')
    for label, i2, expected in (('reduced',retained,(10,42)), ('full',forms,(13,54))):
        i3 = [exterior(i,f) for i in range(8) for f in i2]
        base = (len(echelon(i2)),len(echelon(i3)))
        require(base == ((3,24) if label=='reduced' else (6,40)), (label, 'ideal dimensions'))
        for s,t in ((0,1), (3,1), (3,-1)):
            augmented = tuple(len(echelon(ideal + [wedge_at(s,t,{k:1}) for k in combinations(range(8), d)]))
                              for d,ideal in ((1,i2),(2,i3)))
            require(augmented == expected, (label, s, t, 'augmented ranks', augmented))
            print(f'{label}: (s,t)=({s},{t}), ideal ranks {base}, augmented ranks {augmented}')
    print('Removed generators square to -I and anticommute pairwise in the original metric.')


if __name__ == '__main__':
    main(Path(__file__).resolve().parents[1])
