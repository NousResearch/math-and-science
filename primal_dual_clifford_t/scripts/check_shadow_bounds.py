"""Verify exact obstructions to self-orthogonal [n, 3k, >=2k+2] binary codes."""
from fractions import Fraction
from math import comb

# Each (j, y) contributes y/binomial(n,j) times the indicated inequality.
# A positive lower coefficient on every allowed nonzero weight bounds |C|-1.
CERTIFICATES = {
    4: (32,
        [(1, 1684), (2, 12808), (3, 54680), (4, 92857),
         (5, 100000), (28, 28571)],
        [(0, 87), (1, 1462), (2, 10837), (3, 37438),
         (4, 50000)],
    ),
    5: (38,
        [(1, 203), (2, 1501), (3, 9770), (5, 100000),
         (34, 36165)],
        [(3, 2239), (4, 16374), (5, 78632)],
    ),
    6: (48,
        [(1, 466), (2, 4831), (3, 35993), (5, 545220),
         (6, 1000000), (7, 777778), (44, 157388)],
        [(0, 15), (1, 405), (2, 4021), (3, 29964),
         (4, 124501), (5, 382429), (6, 481481)],
    ),
    7: (54,
        [(1, 53), (2, 659), (3, 5921), (4, 28098),
         (5, 138532), (6, 356518), (7, 1000000)],
        [(3, 1033), (4, 3568), (5, 51460), (6, 160685),
         (7, 773265)],
    ),
    8: (64,
        [(1, 1186), (2, 17197), (3, 176924), (4, 1064986),
         (5, 5768382), (6, 20235117), (7, 57626047), (9, 79879880),
         (56, 100000000), (60, 48497)],
        [(0, 30), (1, 1036), (2, 14624), (3, 147922),
         (4, 892338), (5, 4529972), (6, 15016105), (7, 37806227),
         (8, 48648649)],
    ),
    9: (70,
        [(1, 122), (2, 1674), (4, 138860), (5, 1096707),
         (7, 17314233), (8, 28045527), (9, 100000000), (64, 3288330),
         (67, 23665)],
        [(5, 258125), (6, 1277955), (7, 6542280), (8, 18921983),
         (9, 61776979), (66, 34486), (67, 2480), (68, 176)],
    ),
    10: (81,
        [(1, 168), (3, 42685), (4, 364031), (5, 2625676),
         (6, 13219030), (9, 489827856), (70, 1000000000), (71, 887323944),
         (73, 182712715), (74, 57511303), (79, 3138)],
        [(3, 34747), (4, 289380), (5, 2017055), (6, 9819490),
         (71, 422535211), (72, 274647887), (73, 124348833), (74, 40016478),
         (79, 2593), (80, 142), (81, 3)],
    ),
}


def krawtchouk(n, j, i):
    """Coefficient of x^j in (1-x)^i (1+x)^(n-i)."""
    return sum((-1)**s * comb(i, s) * comb(n-i, j-s)
               for s in range(max(0, i+j-n), min(i, j)+1))


def verify(k, n, macwilliams, shadow):
    size = 1 << (3*k)
    weights = range(2*k+2, n+1, 2)
    coefficients = {i: Fraction(0) for i in weights}
    constant = 0
    for is_shadow, multipliers in ((False, macwilliams), (True, shadow)):
        for j, numerator in multipliers:
            if not (0 <= j <= n and numerator > 0):
                raise ValueError((k, j, numerator))
            constant += numerator
            multiplier = Fraction(numerator, comb(n, j))
            for i in weights:
                value = krawtchouk(n, j, i)
                if is_shadow:
                    row = -((-1)**(i//2)) * value
                else:
                    row = size * int(i == j) - value
                coefficients[i] += multiplier * row
    minimum = min(coefficients.values())
    if minimum <= 0 or constant >= minimum * (size-1):
        raise ValueError(f"Certificate failed at k={k}, n={n}")
    return 1 + int(constant // minimum)


if __name__ == "__main__":
    for k, (n, macwilliams, shadow) in CERTIFICATES.items():
        cap = verify(k, n, macwilliams, shadow)
        print(f"k={k}: length {n} would require {2**(3*k)} words, cap {cap}; T >= {n+1}")
