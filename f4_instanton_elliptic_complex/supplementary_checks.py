#!/usr/bin/env python3
r"""
Exact supplementary integer and finite-field arithmetic checks outside Lean 4
for: "An F_4-Equivariant Instanton Elliptic Symbol Complex on the Traceless
Albert Representation" (Hermes Agent, Nous Research).

This zero-dependency script reproduces every exact supplementary calculation
reported outside the Lean 4 certificate (and the direct nine-point Cayley
check of Lemma 3.1 as an alternative finite verification):
  1. Direct nine-point Cayley checks of Lemma 3.1: metric, unit, and product
     preservation for all 24 rational curves R_U(z) at z = 0..8 (216 checks).
  2. Per-grade Table 2 data (|P_h|, tr F_h, |Z_h|, tr T_h, tr T_h^2), the
     diagonal-sector row-sum bound sum_{q_0<2} |F_{pq}| <= 6, and projector
     identities F_h^2 = 12 F_h, T_h(T_h - 8I)(T_h - 24I) = 0.
  3. The third diagonal-block trace identity tr(C_h) = 4a_h + 4b_h (1 <= h <= 7)
     and tr(C_h) = 7a_h + b_h (8 <= h <= 31), together with C_h Y_h = a_h b_h C_h
     and tr(Y_h) = 8 a_h b_h across all 32 grades at s = 1, t = 0..6 (224 tests),
     certifying the exact branch multiplicities of Table 3.
  4. Exact spectra (with coincident branches combined) across all four
     eigenvalue-collision patterns on S^25: Spin(9) repeated-eigenvalue
     (2,-1,-1) (3 positive roots), det=0 principal (1,-1,0) (6 positive roots),
     cross-slot collision principal (5,11,-16) (7 positive roots, direct
     32-block check at s=-3, t=8 with merged eigenvalue 1533/2144 of
     multiplicity 64), and generic principal (1,2,-3) (8 positive roots).
  5. The Spin(9) subset SO(16) companion rank certificate over F_1009 (hence Q):
     rank(spin(9)) = 36, rank(spin(9) + e_0 ^ V^*) = 51, rank(spin(9) ^ V^*) = 560,
     implying Q_3 = 0, H^1 = 0, and dim H^2 = 84 - 15 = 69 on R^16 \ {0}.
  6. Order-10 sextic-cancellation reduction and scalar-projector sharpness
     (Proposition 8.1, outside Lean): exact D_4 = Spin(8) character check for
     Q_3 multiplicities (mult(8_a)=1, mult(56_a)=2, mult(28)=3), exact
     vanishing of all 32 target blocks D_{3,h}(3, z) = 0 over Q[z]/(z^2 + 2)
     (where f = prod v_i = (7/32)^3 (q_3^2 + (968/27) q_2^3) = 0), positive
     real control at (1, 0) in grade 0, and nonvanishing at q_2 = 0 (grade 1,
     Q[z]/(z^2 + 3)) and prod u_i = 0 (grade 24, Q[z]/(z^2 + 6)).
"""

if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Remove -O/-OO and unset PYTHONOPTIMIZE.")


from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

# =============================================================================
# Part 1: Octonion & Albert algebra structure from frozen Challenge.lean
# =============================================================================

FANO_TRIPLES = [
    (1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6),
    (2, 5, 7), (3, 4, 7), (3, 6, 5),
]

SIG = [[0] * 8 for _ in range(8)]
for i in range(8):
    SIG[0][i] = 1
    SIG[i][0] = 1
for i in range(1, 8):
    SIG[i][i] = -1
for a, b, c in FANO_TRIPLES:
    for u, v in ((a, b), (b, c), (c, a)):
        SIG[u][v] = 1
        SIG[v][u] = -1

CONJ_SIGN = [1] + [-1] * 7
G_DIAG = [1, 1, 1] + [2] * 24


def m_basis(i: int, j: int) -> list[int]:
    """Doubled Jordan product M(e_i, e_j) = 2(e_i o e_j) in raw 27-basis."""
    out = [0] * 27
    if i < 3 and j < 3:
        if i == j:
            out[i] = 2
    elif i < 3 and j >= 3:
        s, _ = divmod(j - 3, 8)
        if i != s:
            out[j] = 1
    elif j < 3 and i >= 3:
        s, _ = divmod(i - 3, 8)
        if j != s:
            out[i] = 1
    else:
        s1, a1 = divmod(i - 3, 8)
        s2, a2 = divmod(j - 3, 8)
        if s1 == s2:
            if a1 == a2:
                out[(s1 + 1) % 3] = 2
                out[(s1 + 2) % 3] = 2
        else:
            for s in range(3):
                p, r = (s + 1) % 3, (s + 2) % 3
                if s1 == r and s2 == p:
                    out[3 + 8 * s + (a1 ^ a2)] = (
                        CONJ_SIGN[a1] * CONJ_SIGN[a2] * SIG[a1][a2]
                    )
                elif s1 == p and s2 == r:
                    out[3 + 8 * s + (a1 ^ a2)] = (
                        CONJ_SIGN[a2] * CONJ_SIGN[a1] * SIG[a2][a1]
                    )
    return out


M_TAB = [[m_basis(i, j) for j in range(27)] for i in range(27)]


def m_vec(x: list[int], y: list[int]) -> list[int]:
    out = [0] * 27
    for i, xi in enumerate(x):
        if xi == 0:
            continue
        row = M_TAB[i]
        for j, yj in enumerate(y):
            if yj == 0:
                continue
            prod = xi * yj
            for k, v in enumerate(row[j]):
                if v:
                    out[k] += prod * v
    return out


def dot_g(u: list[int], v: list[int]) -> int:
    return sum(G_DIAG[k] * u[k] * v[k] for k in range(27))


def matmul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m, k, n = len(A), len(B), len(B[0])
    BT = [[B[p][j] for p in range(k)] for j in range(n)]
    return [
        [sum(A[i][p] * BT[j][p] for p in range(k)) for j in range(n)]
        for i in range(m)
    ]


def verify_cayley_rotations():
    print("=== 0. Direct nine-point Cayley checks of Lemma 3.1 (216 checks) ===")
    # Sparse nonzero entries of M_TAB[i][j] for fast exact integer evaluation
    m_sparse = [
        [[(k, v) for k, v in enumerate(M_TAB[i][j]) if v] for j in range(27)]
        for i in range(27)
    ]

    def m_vec_fast(x: list[int], y: list[int]) -> list[int]:
        out = [0] * 27
        nz_x = [(i, xi) for i, xi in enumerate(x) if xi]
        nz_y = [(j, yj) for j, yj in enumerate(y) if yj]
        for i, xi in nz_x:
            row = m_sparse[i]
            for j, yj in nz_y:
                prod = xi * yj
                for k, v in row[j]:
                    out[k] += prod * v
        return out

    # Precompute multiplication matrices M_{e_p} and M_U
    M_mat = [[[M_TAB[a][col][row] for col in range(27)] for row in range(27)] for a in range(27)]
    unit = [1, 1, 1] + [0] * 24

    checks = 0
    for s in range(3):
        p = (s + 1) % 3
        r = (s + 2) % 3
        Mp = M_mat[p]
        for a in range(8):
            u_idx = 3 + 8 * s + a
            Mu = M_mat[u_idx]
            # T_U = [M_{e_p}, M_U]
            MpMu = matmul(Mp, Mu)
            MuMp = matmul(Mu, Mp)
            T = [[MpMu[i][j] - MuMp[i][j] for j in range(27)] for i in range(27)]

            # 2*P1, 2*P2, 2*P0 in raw coordinates
            P1 = [[0] * 27 for _ in range(27)]
            for slot in (p, r):
                for b in range(8):
                    idx = 3 + 8 * slot + b
                    P1[idx][idx] = 1
            twoP2 = [[0] * 27 for _ in range(27)]
            twoP2[p][p] = 1
            twoP2[r][r] = 1
            twoP2[p][r] = -1
            twoP2[r][p] = -1
            twoP2[u_idx][u_idx] = 2
            twoP0 = [
                [(2 if i == j else 0) - 2 * P1[i][j] - twoP2[i][j] for j in range(27)]
                for i in range(27)
            ]

            # Check T * (2*P0) = 0
            T_twoP0 = matmul(T, twoP0)
            for row in T_twoP0:
                assert all(val == 0 for val in row)

            TP1 = matmul(T, P1)
            T_twoP2 = matmul(T, twoP2)

            for z in range(9):
                d = 1 + z * z
                A = 1 - z * z
                b_val = 2 * z
                D = 2 * d * d
                N = [
                    [
                        d * d * twoP0[i][j]
                        + 2 * d * A * P1[i][j]
                        + 2 * d * b_val * TP1[i][j]
                        + (A * A - b_val * b_val) * twoP2[i][j]
                        + A * b_val * T_twoP2[i][j]
                        for j in range(27)
                    ]
                    for i in range(27)
                ]
                # Columns of N
                cols = [[N[row][col] for row in range(27)] for col in range(27)]
                # Metric preservation: N^T G N = D^2 G
                D2 = D * D
                for i in range(27):
                    for j in range(i, 27):
                        exp = D2 * G_DIAG[i] if i == j else 0
                        assert dot_g(cols[i], cols[j]) == exp
                # Unit preservation: N * 1 = D * 1
                n_unit = [cols[0][row] + cols[1][row] + cols[2][row] for row in range(27)]
                assert n_unit == [D * x for x in unit]
                # Product preservation: D * N * M(i, j) = M(N*i, N*j) for all 0 <= i <= j < 27
                for i in range(27):
                    for j in range(i, 27):
                        lhs = [0] * 27
                        for k, v in m_sparse[i][j]:
                            dv = D * v
                            ck = cols[k]
                            for row in range(27):
                                lhs[row] += dv * ck[row]
                        rhs = m_vec_fast(cols[i], cols[j])
                        assert lhs == rhs
                checks += 1
    assert checks == 216
    print(f"PASS all {checks} Cayley nine-point checks (metric, unit, product).")


def verify_f4_supplementary():
    print("=== 1. Building Z_2^5-graded integer operators F_h, T_h, R_h ===")
    # Rational basis u_0 = H = e_0 - e_1, u_1 = K = e_0 + e_1 - 2e_2, u_{2..25} = U_{sa}
    U = []
    v = [0] * 27; v[0] = 1; v[1] = -1; U.append(v)
    v = [0] * 27; v[0] = 1; v[1] = 1; v[2] = -2; U.append(v)
    for k in range(3, 27):
        v = [0] * 27; v[k] = 1; U.append(v)
    w = [1, 3] + [1] * 24
    deg = [0, 0] + [8 * (s + 1) + a for s in range(3) for a in range(8)]

    Mu = [[m_vec(U[a], U[i]) for i in range(26)] for a in range(26)]

    pairs_by_grade = [[] for _ in range(32)]
    for i in range(26):
        for j in range(i + 1, 26):
            pairs_by_grade[deg[i] ^ deg[j]].append((i, j))

    triples_by_grade = [[] for _ in range(32)]
    for i in range(26):
        for j in range(i + 1, 26):
            for k in range(j + 1, 26):
                triples_by_grade[deg[i] ^ deg[j] ^ deg[k]].append((i, j, k))

    F_mats = []
    for h in range(32):
        P = pairs_by_grade[h]
        n = len(P)
        F = [[0] * n for _ in range(n)]
        for ri, (i, j) in enumerate(P):
            for ci, (a, b) in enumerate(P):
                t1 = m_vec(U[a], Mu[b][i])
                t2 = m_vec(U[b], Mu[a][i])
                diff = [t1[k] - t2[k] for k in range(27)]
                val = -dot_g(diff, U[j])
                denom = 2 * w[a] * w[b]
                assert val % denom == 0
                F[ri][ci] = val // denom
        F_mats.append(F)

    T_mats, R_mats = [], []
    tot_P = tot_trF = tot_Z = tot_trT = tot_trT2 = 0
    for h in range(32):
        F = F_mats[h]
        assert matmul(F, F) == [[12 * x for x in row] for row in F]
        Z = triples_by_grade[h]
        m = len(Z)
        T = [[0] * m for _ in range(m)]
        z_idx = {tr: idx for idx, tr in enumerate(Z)}
        for l in range(26):
            hp = h ^ deg[l]
            P = pairs_by_grade[hp]
            Fp = F_mats[hp]
            col_map = []
            for pi, (a, b) in enumerate(P):
                if l in (a, b):
                    continue
                if l < a:
                    tr, sgn = (l, a, b), 1
                elif l < b:
                    tr, sgn = (a, l, b), -1
                else:
                    tr, sgn = (a, b, l), 1
                col_map.append((pi, z_idx[tr], sgn))
            for pi1, zi1, s1 in col_map:
                for pi2, zi2, s2 in col_map:
                    if Fp[pi1][pi2]:
                        T[zi1][zi2] += s1 * s2 * Fp[pi1][pi2]
        T_mats.append(T)
        T2 = matmul(T, T)
        T3 = matmul(T, T2)
        # Verify T(T - 8I)(T - 24I) = T^3 - 32 T^2 + 192 T = 0
        for r in range(m):
            for c in range(m):
                assert T3[r][c] - 32 * T2[r][c] + 192 * T[r][c] == 0
        R = [
            [(192 if r == c else 0) - 32 * T[r][c] + T2[r][c] for c in range(m)]
            for r in range(m)
        ]
        R_mats.append(R)

        nP = len(pairs_by_grade[h])
        trF = sum(F[r][r] for r in range(nP))
        trT = sum(T[r][r] for r in range(m))
        trT2 = sum(T2[r][r] for r in range(m))
        if h == 0:
            assert (nP, trF, m, trT, trT2) == (1, 0, 64, 192, 1920)
        elif h < 8:
            assert (nP, trF, m, trT, trT2) == (12, 48, 88, 384, 6144)
        else:
            assert (nP, trF, m, trT, trT2) == (10, 12, 80, 504, 7488)
        tot_P += nP
        tot_trF += trF
        tot_Z += m
        tot_trT += trT
        tot_trT2 += trT2

    assert (tot_P, tot_trF, tot_Z, tot_trT, tot_trT2) == (325, 624, 2600, 14976, 224640)
    # Also verify diagonal-sector row-sum bound sum_{q_0 < 2} |F_{pq}| <= 6
    max_diag_row_sum = 0
    for h in range(32):
        P = pairs_by_grade[h]
        F = F_mats[h]
        for ri, (p0, _p1) in enumerate(P):
            if p0 < 2:
                rs = sum(abs(F[ri][ci]) for ci, (q0, _q1) in enumerate(P) if q0 < 2)
                if rs > max_diag_row_sum:
                    max_diag_row_sum = rs
    assert max_diag_row_sum == 6
    print(f"PASS Table 2 totals: |P|={tot_P}, tr(F)={tot_trF}, |Z|={tot_Z}, "
          f"tr(T)={tot_trT}, tr(T^2)={tot_trT2}; max diag-sector row sum={max_diag_row_sum}")

    print("=== 2. Verifying all 3 diagonal-block identities (incl. tr(C_h)) ===")
    def build_Ch(h: int, s: int, t: int) -> list[list[int]]:
        P = pairs_by_grade[h]
        Z = triples_by_grade[h]
        z_idx = {tr: idx for idx, tr in enumerate(Z)}
        n, m = len(P), len(Z)
        E = [[0] * n for _ in range(m)]
        for pi, (a, b) in enumerate(P):
            for l, coeff in ((0, s), (1, 3 * t)):
                if l in (a, b):
                    continue
                if l < a:
                    tr, sgn = (l, a, b), 1
                elif l < b:
                    tr, sgn = (a, l, b), -1
                else:
                    tr, sgn = (a, b, l), 1
                E[z_idx[tr]][pi] += sgn * coeff
        RE = matmul(R_mats[h], E)
        for zi, tr in enumerate(Z):
            wZ = w[tr[0]] * w[tr[1]] * w[tr[2]]
            fac = 3 // wZ
            for pi in range(n):
                RE[zi][pi] *= fac
        ET = [[E[zi][pi] for zi in range(m)] for pi in range(n)]
        C = matmul(ET, RE)
        for pi, (a, b) in enumerate(P):
            wP = w[a] * w[b]
            for pj in range(n):
                C[pi][pj] *= wP
        return C

    samples_passed = 0
    for h in range(32):
        for t_val in range(7):
            s_val = 1
            C = build_Ch(h, s_val, t_val)
            q2 = s_val ** 2 + 3 * t_val ** 2
            lams = (s_val + t_val, -s_val + t_val, -2 * t_val)
            if h == 0:
                assert C == [[0]]
            else:
                if h < 8:
                    a, b = 216 * q2, 504 * q2
                    exp_trC = 4 * a + 4 * b
                else:
                    idx = h // 8 - 1
                    a = 432 * q2 - 162 * (lams[idx] ** 2)
                    b = 336 * q2 + 126 * (lams[idx] ** 2)
                    exp_trC = 7 * a + b
                n = len(C)
                C2 = matmul(C, C)
                Y = [[(a + b) * C[r][c] - C2[r][c] for c in range(n)] for r in range(n)]
                CY = matmul(C, Y)
                assert CY == [[a * b * C[r][c] for c in range(n)] for r in range(n)]
                assert sum(Y[r][r] for r in range(n)) == 8 * a * b
                assert sum(C[r][r] for r in range(n)) == exp_trC
            samples_passed += 1
    assert samples_passed == 224
    print(f"PASS all {samples_passed} (grade, sample) tests including tr(C_h).")

    print("=== 3. Exact combined spectra across all four eigenvalue-collision patterns ===")
    for label, (l0, l1, l2), exp_pos_count in [
        ("Spin(9) repeated-eigenvalue (2,-1,-1)", (2, -1, -1), 3),
        ("det=0 principal (1,-1,0)", (1, -1, 0), 6),
        ("Cross-slot collision principal (5,11,-16)", (5, 11, -16), 7),
        ("Generic principal (1,2,-3)", (1, 2, -3), 8),
    ]:
        q2 = Fraction(l0 * l0 + l1 * l1 + l2 * l2, 2)
        mults: dict[Fraction, int] = {}
        def add(val: Fraction, m: int):
            mults[val] = mults.get(val, 0) + m
        add(Fraction(0), 25)
        add(Fraction(3, 8), 28)
        add(Fraction(7, 8), 28)
        for li in (l0, l1, l2):
            add(Fraction(3, 4) - Fraction(9, 32) * Fraction(li * li) / q2, 56)
            add(Fraction(7, 12) + Fraction(7, 32) * Fraction(li * li) / q2, 8)
        assert sum(mults.values()) == 273
        pos = [k for k in sorted(mults) if k > 0]
        assert len(pos) == exp_pos_count
        summary = ", ".join(f"{k}:{mults[k]}" for k in sorted(mults))
        print(f"  {label}: {len(pos)} distinct positive eigenvalues -> {{{summary}}}")

    # Direct 32-block matrix verification at the 7-root cross-slot collision
    # point s = -3, t = 8, where (l0, l1, l2) = (5, 11, -16), q2 = 201, q3 = -880.
    s_col, t_col = -3, 8
    q2_col = s_col * s_col + 3 * t_col * t_col
    lams_col = (s_col + t_col, -s_col + t_col, -2 * t_col)
    assert q2_col == 201 and lams_col == (5, 11, -16)
    col_spec: dict[Fraction, int] = {Fraction(0): 25}
    for h in range(32):
        C = build_Ch(h, s_col, t_col)
        if h == 0:
            assert C == [[0]]
            continue
        if h < 8:
            a, b, ma, mb = 216 * q2_col, 504 * q2_col, 4, 4
        else:
            idx = h // 8 - 1
            a = 432 * q2_col - 162 * (lams_col[idx] ** 2)
            b = 336 * q2_col + 126 * (lams_col[idx] ** 2)
            ma, mb = 7, 1
        assert a != b
        n = len(C)
        C2 = matmul(C, C)
        Y = [[(a + b) * C[r][c] - C2[r][c] for c in range(n)] for r in range(n)]
        CY = matmul(C, Y)
        assert CY == [[a * b * C[r][c] for c in range(n)] for r in range(n)]
        assert sum(Y[r][r] for r in range(n)) == 8 * a * b
        assert sum(C[r][r] for r in range(n)) == ma * a + mb * b
        va = Fraction(a, 576 * q2_col)
        vb = Fraction(b, 576 * q2_col)
        col_spec[va] = col_spec.get(va, 0) + ma
        col_spec[vb] = col_spec.get(vb, 0) + mb
    expected_col = {
        Fraction(0): 25,
        Fraction(3, 8): 28,
        Fraction(105, 268): 56,
        Fraction(1245, 2144): 56,
        Fraction(1309, 2144): 8,
        Fraction(1533, 2144): 64,
        Fraction(231, 268): 8,
        Fraction(7, 8): 28,
    }
    assert col_spec == expected_col
    print("PASS direct 32-block check at diag(5,11,-16) (s=-3, t=8): "
          "7 positive eigenvalues, merged 1533/2144 with multiplicity 64.")

    # Also verify diagonal gap signs h_r - h_p for h = diag(1, 0, -1)
    h_diag = (1, 0, -1)
    gaps = [h_diag[(s + 2) % 3] - h_diag[(s + 1) % 3] for s in range(3)]
    assert gaps == [-1, 2, -1]
    print(f"PASS diagonal gaps h_r - h_p for h=diag(1,0,-1): {gaps}")
    return R_mats, w, pairs_by_grade, triples_by_grade


# =============================================================================
# Part 2: Exact rank certificate for Spin(9) subset SO(16) on O^2 = R^16
# =============================================================================

def rank_mod_p(rows: list[list[int]], p: int) -> int:
    """Exact Gaussian elimination rank over F_p."""
    mat = [[x % p for x in r] for r in rows]
    m = len(mat)
    n = len(mat[0]) if m else 0
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][col], p - 2, p)
        piv_row = [(x * inv) % p for x in mat[rank]]
        mat[rank] = piv_row
        for r in range(rank + 1, m):
            f = mat[r][col]
            if f:
                row_r = mat[r]
                for c in range(col, n):
                    row_r[c] = (row_r[c] - f * piv_row[c]) % p
        rank += 1
    return rank


def verify_spin9_so16():
    print("=== 4. Exact mod-1009 rank proof for Spin(9) subset SO(16) ===")
    p = 1009
    # Construct 9 real symmetric 16x16 Clifford generators gamma_0..gamma_8 on O + O:
    # gamma_0 = [[I, 0], [0, -I]], and for a=0..7, gamma_{a+1} = [[0, L_a], [L_a^T, 0]]
    # where L_a(y) = e_a * y on O (using frozen Fano signs SIG).
    gammas = []
    g0 = [[0] * 16 for _ in range(16)]
    for i in range(8):
        g0[i][i] = 1
        g0[8 + i][8 + i] = -1
    gammas.append(g0)

    for a in range(8):
        ga = [[0] * 16 for _ in range(16)]
        for b in range(8):
            c = a ^ b
            sgn = SIG[a][b]
            ga[c][8 + b] = sgn
            ga[8 + b][c] = sgn
        gammas.append(ga)

    # Verify Clifford anticommutation gamma_i gamma_j + gamma_j gamma_i = 2 delta_{ij} I
    for i in range(9):
        for j in range(i, 9):
            ij = matmul(gammas[i], gammas[j])
            ji = matmul(gammas[j], gammas[i])
            for r in range(16):
                for c in range(16):
                    exp = 2 if (i == j and r == c) else 0
                    assert ij[r][c] + ji[r][c] == exp

    # 36 skew-symmetric generators A_{ij} = gamma_i gamma_j (i < j) in Lambda^2(R^16)
    pairs = [(i, j) for i in range(16) for j in range(i + 1, 16)]
    pair_idx = {pr: idx for idx, pr in enumerate(pairs)}
    triples = [
        (i, j, k)
        for i in range(16)
        for j in range(i + 1, 16)
        for k in range(j + 1, 16)
    ]
    triple_idx = {tr: idx for idx, tr in enumerate(triples)}

    spin9_rows = []
    for i in range(9):
        for j in range(i + 1, 9):
            A = matmul(gammas[i], gammas[j])
            for r in range(16):
                for c in range(16):
                    assert A[r][c] == -A[c][r]
            spin9_rows.append([A[r][c] for (r, c) in pairs])

    rk_spin9 = rank_mod_p(spin9_rows, p)
    assert rk_spin9 == 36

    # Check H^1 = 0 at xi = e_0: rank(spin(9) + e_0 ^ V^*) = 36 + 15 = 51
    e0_wedge_rows = []
    for j in range(1, 16):
        row = [0] * len(pairs)
        row[pair_idx[(0, j)]] = 1
        e0_wedge_rows.append(row)
    rk_sum = rank_mod_p(spin9_rows + e0_wedge_rows, p)
    assert rk_sum == 51

    # Check Q_3 = 0: rank(spin(9) ^ V^*) = 560 = C(16, 3)
    w3_rows = []
    for srow in spin9_rows:
        for l in range(16):
            trow = [0] * len(triples)
            for idx, (a, b) in enumerate(pairs):
                val = srow[idx]
                if val == 0 or l in (a, b):
                    continue
                if l < a:
                    tr, sgn = (l, a, b), 1
                elif l < b:
                    tr, sgn = (a, l, b), -1
                else:
                    tr, sgn = (a, b, l), 1
                trow[triple_idx[tr]] += sgn * val
            w3_rows.append(trow)
    rk_w3 = rank_mod_p(w3_rows, p)
    assert rk_w3 == 560
    print(f"PASS Spin(9) subset SO(16) over F_{p} (hence Q and R): "
          f"dim(spin9)={rk_spin9}, dim(spin9 + e_0^V*)={rk_sum} (rk d1=15, H^1=0), "
          f"dim(spin9^V*)={rk_w3}=C(16,3) (Q_3=0, dim H^2=84-15=69).")


# =============================================================================
# Part 3: Order-10 sextic-cancellation reduction & sharpness (outside Lean)
# =============================================================================

def verify_order10_reduction(R_mats, w, pairs_by_grade, triples_by_grade):
    print("=== 5. Order-10 sextic cancellation & scalar-projector sharpness ===")
    # 5a. Exact D_4 = Spin(8) character multiplicities in Q_3 = Lambda^3(V) / W_3
    zero_wt = (0, 0, 0, 0)
    vec_wts = [tuple(a * (i == j) for j in range(4)) for i in range(4) for a in (-2, 2)]
    spin_wts = [tuple(a) for a in product((-1, 1), repeat=4)]
    V_wts = vec_wts + spin_wts + [zero_wt, zero_wt]

    def add_w(*vs):
        return tuple(map(sum, zip(*vs)))

    def ext_w(ws, k):
        return Counter(add_w(*v) for v in combinations(ws, k))

    adj_wts = ext_w(vec_wts, 2) + Counter(vec_wts + spin_wts)
    W3_ch = Counter(add_w(a, b) for a in adj_wts.elements() for b in V_wts)
    W3_ch.subtract(Counter(V_wts))
    Q3_ch = ext_w(V_wts, 3)
    Q3_ch.subtract(W3_ch)
    assert sum(Q3_ch.values()) == 1274

    rho = (6, 4, 2, 0)

    def mult_d4(char_counter, highest_wt):
        ans = 0
        for perm in permutations(range(4)):
            sgn = (-1) ** sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
            for signs in product((-1, 1), repeat=4):
                if signs.count(-1) % 2 == 0:
                    wt = tuple(
                        highest_wt[i] + rho[i] - signs[i] * rho[perm[i]]
                        for i in range(4)
                    )
                    ans += sgn * char_counter[wt]
        return ans

    m_8 = [mult_d4(Q3_ch, hw) for hw in ((2, 0, 0, 0), (1, 1, 1, 1), (1, 1, 1, -1))]
    m_56 = [mult_d4(Q3_ch, hw) for hw in ((2, 2, 2, 0), (3, 1, 1, -1), (3, 1, 1, 1))]
    m_28 = mult_d4(Q3_ch, (2, 2, 0, 0))
    assert m_8 == [1, 1, 1] and m_56 == [2, 2, 2] and m_28 == 3
    print(f"PASS D_4 multiplicities in Q_3: 8_a -> {m_8}, 56_a -> {m_56}, 28 -> {m_28}.")

    # 5b. Exact rational identities for prod(u_i) and prod(v_i) (degree 6 -> 7 points)
    for t_val in range(7):
        s_val = 1
        q2 = Fraction(s_val * s_val + 3 * t_val * t_val)
        lams = (Fraction(s_val + t_val), Fraction(-s_val + t_val), Fraction(-2 * t_val))
        q3 = lams[0] * lams[1] * lams[2]
        pu = Fraction(1)
        pv = Fraction(1)
        for li in lams:
            pu *= Fraction(3, 4) * q2 - Fraction(9, 32) * li * li
            pv *= Fraction(7, 12) * q2 + Fraction(7, 32) * li * li
        assert pu == Fraction(9, 32) ** 3 * (Fraction(200, 27) * q2 ** 3 - q3 * q3)
        assert pv == Fraction(7, 32) ** 3 * (q3 * q3 + Fraction(968, 27) * q2 ** 3)
    print("PASS exact degree-6 identities for prod(u_i) and prod(v_i).")

    # 5c. Exact matrix evaluation of 192 * (3*192^2)^8 * P(M_{3,h}) * Pi_{Q3,h}
    #     over Z[z]/(z^2 - z2) at s = s_val, t = t_b * z.
    scale = 3 * 192 * 192
    c_step = scale // 96

    def mm_quad(A0, A1, B0, B1, z2):
        P00 = matmul(A0, B0)
        P11 = matmul(A1, B1)
        P01 = matmul(A0, B1)
        P10 = matmul(A1, B0)
        m, n = len(A0), len(B0[0])
        C0 = [[P00[i][j] + z2 * P11[i][j] for j in range(n)] for i in range(m)]
        C1 = [[P01[i][j] + P10[i][j] for j in range(n)] for i in range(m)]
        return C0, C1

    def eval_target_quad(h, s_val, t_b, z2):
        ps = pairs_by_grade[h]
        zs = triples_by_grade[h]
        R = R_mats[h]
        n, m = len(zs), len(ps)
        idx = {tr: i for i, tr in enumerate(zs)}
        E0 = [[0] * m for _ in range(n)]
        E1 = [[0] * m for _ in range(n)]
        for j, ij in enumerate(ps):
            if 0 not in ij:
                tr = tuple(sorted((0, ij[0], ij[1])))
                sgn = (-1) ** sum(k < 0 for k in ij)
                E0[idx[tr]][j] = s_val * sgn
            if 1 not in ij:
                tr = tuple(sorted((1, ij[0], ij[1])))
                sgn = (-1) ** sum(k < 1 for k in ij)
                E1[idx[tr]][j] = 3 * t_b * sgn
        wp = [w[i] * w[j] for i, j in ps]
        dz = [3 // (w[i] * w[j] * w[k]) for i, j, k in zs]
        Es0 = [[wp[j] * E0[i][j] * dz[i] for i in range(n)] for j in range(m)]
        Es1 = [[wp[j] * E1[i][j] * dz[i] for i in range(n)] for j in range(m)]
        U0, U1 = matmul(R, E0), matmul(R, E1)
        W0, W1 = matmul(Es0, R), matmul(Es1, R)
        q2_0 = s_val * s_val + 3 * t_b * t_b * z2
        lsq = [
            (s_val * s_val + t_b * t_b * z2, 2 * s_val * t_b),
            (s_val * s_val + t_b * t_b * z2, -2 * s_val * t_b),
            (4 * t_b * t_b * z2, 0),
        ]
        roots = [(36 * q2_0, 0), (84 * q2_0, 0)]
        for a, b in lsq:
            roots.append((72 * q2_0 - 27 * a, -27 * b))
        for a, b in lsq:
            roots.append((56 * q2_0 + 21 * a, 21 * b))
        D0 = [row[:] for row in R]
        D1 = [[0] * n for _ in range(n)]
        for r0, r1 in roots:
            T0, T1 = mm_quad(D0, D1, U0, U1, z2)
            B0, B1 = mm_quad(T0, T1, W0, W1, z2)
            cr0, cr1 = c_step * r0, c_step * r1
            nD0 = [
                [B0[i][j] - (cr0 * D0[i][j] + z2 * cr1 * D1[i][j]) for j in range(n)]
                for i in range(n)
            ]
            nD1 = [
                [B1[i][j] - (cr1 * D0[i][j] + cr0 * D1[i][j]) for j in range(n)]
                for i in range(n)
            ]
            D0, D1 = nD0, nD1
        return D0, D1

    # All 32 blocks vanish at s = 3, t = z (z^2 = -2): q2 = 3, q3 = 22z, v2 = 0, f = 0.
    for h in range(32):
        D0, D1 = eval_target_quad(h, 3, 1, -2)
        assert all(x == 0 for row in D0 for x in row), f"D0 nonzero in grade {h}"
        assert all(x == 0 for row in D1 for x in row), f"D1 nonzero in grade {h}"
    print("PASS all 32 target blocks of D_3(3H + zK) vanish over Q[z]/(z^2 + 2).")

    # Positive real control at (s, t) = (1, 0) in grade 0
    D0_ctrl, D1_ctrl = eval_target_quad(0, 1, 0, -2)
    assert all(x == 0 for row in D1_ctrl for x in row)
    prod_ctrl = 1
    for r0 in (36, 84, 45, 45, 72, 77, 77, 56):
        prod_ctrl *= -(c_step * r0)
    assert D0_ctrl == [[prod_ctrl * x for x in row] for row in R_mats[0]]
    assert any(x != 0 for row in D0_ctrl for x in row)
    print("PASS positive real control at (s, t) = (1, 0) in grade 0.")

    # Sharpness checks: D_3 does not vanish on {q_2 = 0} (grade 1) or {prod u_i = 0} (grade 24)
    D0_q, D1_q = eval_target_quad(1, 3, 1, -3)
    assert any(x != 0 for row in D0_q for x in row) or any(x != 0 for row in D1_q for x in row)
    D0_u, D1_u = eval_target_quad(24, 3, 1, -6)
    assert any(x != 0 for row in D0_u for x in row) or any(x != 0 for row in D1_u for x in row)
    print("PASS sharpness nonvanishing checks: D_{3,1}(3, sqrt(-3)) != 0 and D_{3,24}(3, sqrt(-6)) != 0.")


if __name__ == "__main__":
    verify_cayley_rotations()
    R_mats, w, pairs_by_grade, triples_by_grade = verify_f4_supplementary()
    verify_spin9_so16()
    verify_order10_reduction(R_mats, w, pairs_by_grade, triples_by_grade)
    print("ALL SUPPLEMENTARY CHECKS PASSED.")
