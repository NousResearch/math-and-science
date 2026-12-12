#!/usr/bin/env python3
"""Verify the type G pencil on span(x_0, x_6) from the frozen Lean data."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import re


def require(condition, label):
    if not condition:
        raise ValueError(label)


def generators(source):
    forms = [{} for _ in range(6)]
    table = source.read_text().split("def so4Upper", 1)[1].split("def so4Entry", 1)[0]
    for g, i, j, value in re.findall(
        r'^\s*\| (\d), (\d), (\d) => (-?(?:Real\.sqrt 3|\d+))$',
        table, re.M,
    ):
        g, i, j = map(int, (g, i, j))
        # e^i maps to sqrt(3) x_i for i < 4, and to x_i otherwise.
        power = (i < 4) + (j < 4) + ('Real.sqrt' in value)
        require(i < j and power % 2 == 0 and (i,j) not in forms[g], (g, i, j, value))
        coefficient = (-1 if value.startswith('-') else 1) if 'Real.sqrt' in value else int(value)
        forms[g][i, j] = coefficient * 3 ** (power // 2)
    require([len(form) for form in forms] == [6, 6, 4, 4, 4, 4], 'generator coverage')
    return forms


def exterior(axis, form):
    return {tuple(sorted((axis, *key))): value * (-1) ** sum(i < axis for i in key)
            for key, value in form.items() if axis not in key}


def contract(vector, form):
    result = {}
    for (i, j), value in form.items():
        result[i,] = result.get((i,), 0) - vector.get(j, 0) * value
        result[j,] = result.get((j,), 0) + vector.get(i, 0) * value
    return result


def reduce(column, basis):
    remaining = {k: Q(v) for k, v in column.items() if v}
    for pivot in sorted(basis, reverse=True):
        if coefficient := remaining.get(pivot, 0):
            for k, value in basis[pivot].items():
                updated = remaining.get(k, 0) - coefficient * value
                if updated:
                    remaining[k] = updated
                else:
                    remaining.pop(k, None)
    return remaining


def echelon(columns):
    basis = {}
    for column in columns:
        if reduced := reduce(column, basis):
            pivot = max(reduced)
            basis[pivot] = {k: v / reduced[pivot] for k, v in reduced.items()}
    return basis


def wedge_at(s, t, form):
    a, b = exterior(0, form), exterior(6, form)
    return {key: s * a.get(key, 0) + t * b.get(key, 0) for key in a.keys() | b.keys()}


def determinant(matrix):
    result = Q(1)
    for i, row in enumerate(matrix):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], row
            result = -result
        row = matrix[i]
        result *= row[i]
        for following in matrix[i + 1:]:
            ratio = Q(following[i]) / row[i]
            for c in range(i + 1, len(matrix)):
                following[c] -= ratio * row[c]
    return result


def check_minor(ideal, rows, columns, expected):
    basis = echelon(ideal)
    size = len(rows)
    require(size == len(columns), 'square minor')
    require(not set(rows) & basis.keys(), 'quotient basis rows')
    # The determinant is homogeneous of degree `size` and is fixed by its
    # `size + 1` evaluations at (s,t)=(1,0),...,(1,size).
    for t in range(size + 1):
        coords = [reduce(wedge_at(1, t, {key: 1}), basis) for key in columns]
        matrix = [[col.get(row, 0) for col in coords] for row in rows]
        require(determinant(matrix) == expected(1, t), (size, t, 'minor identity'))


def tuples(labels):
    return [tuple(map(int, label)) for label in labels.split()]


def main(root):
    base = root / 'exceptional_instanton_symbols/lean/g2-so4-instanton-obstruction'
    i2 = generators(base / 'Challenge.lean')
    require(i2 == generators(base / 'src/Lemmas/Data.lean'), 'challenge and solution generators')
    from_paper = [
        {(0,5):3,(1,4):-3,(2,7):3,(3,6):-3,(4,7):-2,(5,6):-2},
        {(0,4):-3,(1,5):-3,(2,6):-3,(3,7):-3,(4,6):-2,(5,7):2},
        {(0,1):9,(2,3):9,(4,5):1,(6,7):1},
        {(0,3):3,(1,2):-3,(4,7):1,(5,6):-1},
        {(0,2):-3,(1,3):-3,(4,6):-1,(5,7):-1},
        {(0,1):3,(2,3):-3,(4,5):1,(6,7):-1},
    ]
    require(i2 == from_paper, 'normalized Lean generators match paper')
    i3 = [exterior(i, form) for i in range(8) for form in i2]
    require((len(echelon(i2)), len(echelon(i3))) == (6, 40), 'ideal dimensions')
    require(all((0, 6) not in form for form in i2), 'plane is abelian')
    tangent = [contract({0: 1, 6: 2}, form) for form in i2]
    tangent_matrix = [[col.get((r,), 0) for col in tangent] for r in (1, 2, 3, 4, 5, 7)]
    require(determinant(tangent_matrix) == 3240, 'tangent determinant at regular point')
    require(len(echelon(contract({0: 1}, form) for form in i2)) == 5, 'singular x_0 axis')

    check_minor(i2, tuples('01 02 03 04 05 06 07'), tuples('1 2 3 4 5 6 7'),
                lambda s, t: s**5 * (s*s - Q(9, 16)*t*t))
    check_minor(i2, tuples('06 16 23 26 27 36 37'), tuples('0 1 2 3 4 5 7'),
                lambda s, t: Q(27, 8)*t**7)
    check_minor(i3, tuples('012 013 014 015 016 017 023 024 025 026 027 034 035 036 037'),
                tuples('12 13 14 15 16 17 23 24 25 26 27 34 35 36 37'),
                lambda s, t: s**9 * (s*s-9*t*t)**2 * (s*s-Q(9,16)*t*t))
    check_minor(i3, tuples('012 013 014 015 016 023 024 025 026 027 034 035 036 037 123'),
                tuples('01 02 03 04 05 07 12 13 14 15 17 24 25 34 35'),
                lambda s, t: -Q(81, 4)*s**4*t**7*(s*s-9*t*t)**2)

    for s, t, expected_d2 in ((1, 0, 15), (0, 1, 14), (3, 1, 14), (3, -1, 14)):
        # Independent rank calculation in the ambient exterior spaces, without
        # choosing a quotient basis or using the displayed minors.
        ranks = tuple(len(echelon(ideal + [wedge_at(s, t, {k: 1}) for k in combinations(range(8), d)]))
                      - len(echelon(ideal)) for d, ideal in ((1, i2), (2, i3)))
        print(f'(s,t)=({s},{t}): rank(d1), rank(d2) = {ranks}')
        require(ranks == (7, expected_d2), (s, t, 'full augmented rank'))
    print('The two pinned generator tables, the tangent ranks, and all four homogeneous minors agree.')


if __name__ == '__main__':
    main(Path(__file__).resolve().parents[1])
