"""Part 2: Exact-Q 2D Affine-Center Parameter-Box Radii-Polynomial Verifier on R_2.

ZERO external dependencies (pure stdlib `fractions`, `math`).
Uses exact 1st-order 2D Taylor Models (`QJet2`) in (u, v) = (q - qc, r - rc) in [-hq, hq] x [-hr, hr]:
  f(u, v) in c0 + cu * u + cv * v + rem
so affine approximate centers:
  a_bar(u, v) = a0 + u*aq + v*ar
  (lam_bar, p_bar)(u, v) = (lam0, p0) + u*(lam_q, p_q) + v*(lam_r, p_r)
cancel BOTH 0th-order AND 1st-order residuals identically, yielding O(h^2) Y0 bounds (100x-1000x smaller!)
and allowing large certified 2D parameter boxes across all of R_2 = {q in [9/10, 11/10], r_c(q)+1/100 <= r <= 1/4}.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


if not __debug__:
    raise RuntimeError("Part 2 and point witness verification require Python assertions. Run without -O or PYTHONOPTIMIZE.")


def q_round_out(x: Fraction, max_den: int = 1 << 40) -> tuple[Fraction, Fraction]:
    if x.denominator <= max_den:
        return x, x
    den = max_den
    num_lo = (x.numerator * den) // x.denominator
    num_hi = num_lo if (x.numerator * den) % x.denominator == 0 else num_lo + 1
    return Fraction(num_lo, den), Fraction(num_hi, den)


def q_ub(x: Fraction, max_den: int = 1 << 36) -> Fraction:
    return q_round_out(x, max_den)[1]


def q_lb(x: Fraction, max_den: int = 1 << 36) -> Fraction:
    return q_round_out(x, max_den)[0]


def q_sqrt_ub(s: Fraction, bits: int = 32) -> Fraction:
    if s < 0:
        raise ValueError(f"Negative radicand {s}")
    if s == 0:
        return Fraction(0)
    p, q = s.numerator, s.denominator
    shift = max(0, ((q.bit_length() - p.bit_length()) // 2) + bits)
    scaled = ((p << (2 * shift)) + q - 1) // q
    m = math.isqrt(scaled)
    if m * m < scaled:
        m += 1
    u = Fraction(m, 1 << shift)
    assert u * u >= s
    return u


def q_sqrt_lb(s: Fraction, bits: int = 32) -> Fraction:
    if s < 0:
        raise ValueError(f"Negative radicand {s}")
    if s == 0:
        return Fraction(0)
    p, q = s.numerator, s.denominator
    shift = max(0, ((q.bit_length() - p.bit_length()) // 2) + bits)
    scaled = (p << (2 * shift)) // q
    m = math.isqrt(scaled)
    l = Fraction(m, 1 << shift)
    assert l * l <= s
    return l


def float_to_dyadic(x: float, bits: int = 24) -> Fraction:
    """Round float to exact dyadic with `bits` SIGNIFICANT binary digits (works across all scales 1e-30..1e30!)."""
    if x == 0.0:
        return Fraction(0)
    m, e = math.frexp(x)
    k = int(round(m * (1 << bits)))
    shift = e - bits
    return Fraction(k << shift, 1) if shift >= 0 else Fraction(k, 1 << (-shift))


@dataclass(frozen=True)
class QI:
    lo: Fraction
    hi: Fraction

    @classmethod
    def pt(cls, v: int | Fraction) -> "QI":
        f = Fraction(v)
        return cls(f, f)

    def tighten(self, max_den: int = 1 << 40) -> "QI":
        lo = q_round_out(self.lo, max_den)[0] if self.lo.denominator > max_den else self.lo
        hi = q_round_out(self.hi, max_den)[1] if self.hi.denominator > max_den else self.hi
        return QI(lo, hi)

    def __add__(self, o: "QI | int | Fraction") -> "QI":
        if not isinstance(o, QI):
            o = QI.pt(o)
        return QI(self.lo + o.lo, self.hi + o.hi).tighten()

    def __sub__(self, o: "QI | int | Fraction") -> "QI":
        if not isinstance(o, QI):
            o = QI.pt(o)
        return QI(self.lo - o.hi, self.hi - o.lo).tighten()

    def __neg__(self) -> "QI":
        return QI(-self.hi, -self.lo)

    def __mul__(self, o: "QI | int | Fraction") -> "QI":
        if not isinstance(o, QI):
            o = QI.pt(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return QI(min(p), max(p)).tighten()

    def __rmul__(self, o: "int | Fraction") -> "QI":
        return QI.pt(o) * self

    def sq(self) -> "QI":
        if self.lo <= 0 <= self.hi:
            return QI(Fraction(0), max(self.lo * self.lo, self.hi * self.hi)).tighten()
        a, b = self.lo * self.lo, self.hi * self.hi
        return QI(min(a, b), max(a, b)).tighten()

    def abs_ub(self) -> Fraction:
        return max(abs(self.lo), abs(self.hi))


@dataclass(frozen=True)
class QJet2:
    """Exact 1st-order 2D Taylor Model: f(u, v) in c0 + cu*u + cv*v + rem on [-hq, hq] x [-hr, hr]."""
    c0: Fraction
    cu: Fraction
    cv: Fraction
    rem: QI

    @classmethod
    def const(cls, v: int | Fraction) -> "QJet2":
        return cls(Fraction(v), Fraction(0), Fraction(0), QI.pt(0))

    def lin_iv(self, hq: Fraction, hr: Fraction) -> QI:
        rad = abs(self.cu) * hq + abs(self.cv) * hr
        return QI(self.c0 - rad, self.c0 + rad).tighten()

    def total_iv(self, hq: Fraction, hr: Fraction) -> QI:
        return self.lin_iv(hq, hr) + self.rem

    def abs_ub(self, hq: Fraction, hr: Fraction) -> Fraction:
        return abs(self.c0) + abs(self.cu) * hq + abs(self.cv) * hr + self.rem.abs_ub()

    def add(self, o: "QJet2") -> "QJet2":
        return QJet2(self.c0 + o.c0, self.cu + o.cu, self.cv + o.cv, self.rem + o.rem)

    def sub(self, o: "QJet2") -> "QJet2":
        return QJet2(self.c0 - o.c0, self.cu - o.cu, self.cv - o.cv, self.rem - o.rem)

    def scale(self, s: Fraction) -> "QJet2":
        return QJet2(s * self.c0, s * self.cu, s * self.cv, s * self.rem)

    def mul(self, o: "QJet2", hq: Fraction, hr: Fraction) -> "QJet2":
        c0 = self.c0 * o.c0
        cu = self.c0 * o.cu + self.cu * o.c0
        cv = self.c0 * o.cv + self.cv * o.c0
        uu = self.cu * o.cu
        vv = self.cv * o.cv
        uv = self.cu * o.cv + self.cv * o.cu
        q_lo = (uu * (hq * hq) if uu < 0 else Fraction(0)) + (vv * (hr * hr) if vv < 0 else Fraction(0)) - abs(uv) * hq * hr
        q_hi = (uu * (hq * hq) if uu > 0 else Fraction(0)) + (vv * (hr * hr) if vv > 0 else Fraction(0)) + abs(uv) * hq * hr
        r_new = QI(q_lo, q_hi).tighten()
        if o.rem.lo != 0 or o.rem.hi != 0:
            r_new = r_new + self.lin_iv(hq, hr) * o.rem
        if self.rem.lo != 0 or self.rem.hi != 0:
            r_new = r_new + self.rem * o.total_iv(hq, hr)
        # Prevent bit-length growth in c0, cu, cv while staying 100% rigorous (push rounding error into rem!):
        max_d = 1 << 44
        if c0.denominator > max_d or cu.denominator > max_d or cv.denominator > max_d:
            c0_lo, c0_hi = q_round_out(c0, max_d)
            cu_lo, cu_hi = q_round_out(cu, max_d)
            cv_lo, cv_hi = q_round_out(cv, max_d)
            c0_m = c0_lo
            cu_m = cu_lo
            cv_m = cv_lo
            e0 = c0_hi - c0_lo
            eu = (cu_hi - cu_lo) * hq
            ev = (cv_hi - cv_lo) * hr
            r_new = r_new + QI(-eu - ev, e0 + eu + ev)
            return QJet2(c0_m, cu_m, cv_m, r_new)
        return QJet2(c0, cu, cv, r_new)

    def sq(self, hq: Fraction, hr: Fraction) -> "QJet2":
        return self.mul(self, hq, hr)


def _odd_get_jet(jets: list[QJet2], idx: int) -> QJet2 | None:
    N = len(jets)
    if idx == 0 or abs(idx) > N:
        return None
    if idx > 0:
        return jets[idx - 1]
    j = jets[-idx - 1]
    return QJet2(-j.c0, -j.cu, -j.cv, -j.rem)


def verify_roll_box_affine_q(
    q_lo: Fraction,
    q_hi: Fraction,
    r_lo: Fraction,
    r_hi: Fraction,
    nu: Fraction,
    a0: list[Fraction],
    aq: list[Fraction],
    ar: list[Fraction],
    A_N: list[list[Fraction]],
    Aq_N: list[list[Fraction]] | None = None,
    Ar_N: list[list[Fraction]] | None = None,
) -> dict:
    """Exact-Q 2D Radii-Polynomial certification for steady roll with affine center a_bar(u,v) = a0 + u*aq + v*ar
    and optional affine approximate inverse A_N(u,v) = A_N + u*Aq_N + v*Ar_N (giving O(h^2) Z0 even at onset!)."""
    N = len(a0)
    assert len(aq) == N and len(ar) == N and len(A_N) == N
    use_aff_A = (Aq_N is not None and Ar_N is not None)
    qc = (q_lo + q_hi) / 2
    rc = (r_lo + r_hi) / 2
    hq = (q_hi - q_lo) / 2
    hr = (r_hi - r_lo) / 2

    s_np1 = q_lo * (N + 1)
    assert s_np1 > 1
    s2m1 = s_np1 * s_np1 - Fraction(1)
    assert s2m1 * s2m1 > r_hi
    lam_np1_min = (s_np1 ** 2) * (s2m1 * s2m1 - r_hi)
    mu_N = q_ub(Fraction(N + 1) / lam_np1_min)

    nu_pow = [nu ** k for k in range(2 * N + 2)]
    q_jet = QJet2(qc, Fraction(1), Fraction(0), QI.pt(0))
    r_jet = QJet2(rc, Fraction(0), Fraction(1), QI.pt(0))
    q2_jet = q_jet.sq(hq, hr)
    a_jets = [QJet2(a0[k], aq[k], ar[k], QI.pt(0)) for k in range(N)]
    a_norm_ub = q_ub(sum(a_jets[k].abs_ub(hq, hr) * nu_pow[k + 1] for k in range(N)))

    if use_aff_A:
        A_jets = [[QJet2(A_N[i][j], Aq_N[i][j], Ar_N[i][j], QI.pt(0)) for j in range(N)] for i in range(N)]
        A_abs_ub = [[abs(A_N[i][j]) + abs(Aq_N[i][j]) * hq + abs(Ar_N[i][j]) * hr for j in range(N)] for i in range(N)]
    else:
        A_jets = None
        A_abs_ub = [[abs(A_N[i][j]) for j in range(N)] for i in range(N)]

    conv_jets: list[QJet2] = [QJet2.const(0)] * (2 * N + 1)
    for k in range(1, 2 * N + 1):
        acc = QJet2.const(0)
        for m in range(-N, N + 1):
            jm = _odd_get_jet(a_jets, m)
            if jm is None:
                continue
            jk = _odd_get_jet(a_jets, k - m)
            if jk is None:
                continue
            acc = acc.add(jm.mul(jk, hq, hr))
        conv_jets[k] = acc

    F_fin_jets: list[QJet2] = []
    lam_jets: list[QJet2] = []
    for k in range(1, N + 1):
        k2 = Fraction(k * k)
        s_jet = q2_jet.scale(k2)
        sm1 = s_jet.sub(QJet2.const(1))
        lam_jet = s_jet.mul(sm1.sq(hq, hr).sub(r_jet), hq, hr)
        lam_jets.append(lam_jet)
        term1 = lam_jet.mul(a_jets[k - 1], hq, hr)
        term2 = q_jet.scale(Fraction(k, 2)).mul(conv_jets[k], hq, hr)
        F_fin_jets.append(term1.add(term2))

    Y0_fin = Fraction(0)
    for i in range(N):
        if use_aff_A:
            acc = QJet2.const(0)
            arow = A_jets[i]
            for j in range(N):
                acc = acc.add(arow[j].mul(F_fin_jets[j], hq, hr))
            Y0_fin += acc.abs_ub(hq, hr) * nu_pow[i + 1]
        else:
            row = A_N[i]
            c0 = Fraction(0); cu = Fraction(0); cv = Fraction(0)
            r_lo_s = Fraction(0); r_hi_s = Fraction(0)
            for j in range(N):
                aij = row[j]
                if aij == 0:
                    continue
                fj = F_fin_jets[j]
                c0 += aij * fj.c0; cu += aij * fj.cu; cv += aij * fj.cv
                if aij > 0:
                    r_lo_s += aij * fj.rem.lo; r_hi_s += aij * fj.rem.hi
                else:
                    r_lo_s += aij * fj.rem.hi; r_hi_s += aij * fj.rem.lo
            Y0_fin += (abs(c0) + abs(cu) * hq + abs(cv) * hr + max(abs(r_lo_s), abs(r_hi_s))) * nu_pow[i + 1]

    Y0_tail = Fraction(0)
    for k in range(N + 1, 2 * N + 1):
        c_ub = conv_jets[k].abs_ub(hq, hr)
        if c_ub > 0:
            sk = (q_lo * k) ** 2
            lam_k_min = sk * ((sk - Fraction(1)) ** 2 - r_hi)
            Y0_tail += (q_hi * k * c_ub / (Fraction(2) * lam_k_min)) * nu_pow[k]
    Y0 = q_ub(Y0_fin + Y0_tail)

    DF_jets: list[list[QJet2]] = [[QJet2.const(0)] * N for _ in range(N)]
    for k in range(1, N + 1):
        qk_jet = q_jet.scale(Fraction(k))
        for j in range(1, N + 1):
            jm = _odd_get_jet(a_jets, k - j)
            jp = _odd_get_jet(a_jets, k + j)
            if jm is not None and jp is not None:
                diff = jm.sub(jp)
            elif jm is not None:
                diff = jm
            elif jp is not None:
                diff = jp.scale(Fraction(-1))
            else:
                diff = None
            val = qk_jet.mul(diff, hq, hr) if diff is not None else QJet2.const(0)
            if k == j:
                val = val.add(lam_jets[k - 1])
            DF_jets[k - 1][j - 1] = val

    Z0 = Fraction(0)
    for j in range(N):
        col_sum = Fraction(0)
        for i in range(N):
            if use_aff_A:
                acc = QJet2.const(1 if i == j else 0)
                arow = A_jets[i]
                for k in range(N):
                    acc = acc.sub(arow[k].mul(DF_jets[k][j], hq, hr))
                col_sum += acc.abs_ub(hq, hr) * nu_pow[i + 1]
            else:
                row = A_N[i]
                c0 = Fraction(1) if i == j else Fraction(0)
                cu = Fraction(0); cv = Fraction(0)
                r_lo_s = Fraction(0); r_hi_s = Fraction(0)
                for k in range(N):
                    aik = row[k]
                    if aik == 0:
                        continue
                    dkj = DF_jets[k][j]
                    c0 -= aik * dkj.c0; cu -= aik * dkj.cu; cv -= aik * dkj.cv
                    if aik > 0:
                        r_lo_s -= aik * dkj.rem.hi; r_hi_s -= aik * dkj.rem.lo
                    else:
                        r_lo_s -= aik * dkj.rem.lo; r_hi_s -= aik * dkj.rem.hi
                col_sum += (abs(c0) + abs(cu) * hq + abs(cv) * hr + max(abs(r_lo_s), abs(r_hi_s))) * nu_pow[i + 1]
        cn = col_sum / nu_pow[j + 1]
        if cn > Z0:
            Z0 = cn
    Z0 = q_ub(Z0)

    Z1_fin = Fraction(0)
    for j in range(N + 1, 2 * N + 1):
        col_sum = Fraction(0)
        for i in range(N):
            if use_aff_A:
                arow = A_jets[i]
                acc = QJet2.const(0)
                for k in range(1, N + 1):
                    if j - k <= N:
                        acc = acc.add(arow[k - 1].mul(a_jets[j - k - 1], hq, hr).scale(Fraction(-k)))
                col_sum += acc.abs_ub(hq, hr) * nu_pow[i + 1]
            else:
                row = A_N[i]
                acc = QJet2.const(0)
                for k in range(1, N + 1):
                    if j - k <= N and row[k - 1] != 0:
                        acc = acc.add(a_jets[j - k - 1].scale(-row[k - 1] * Fraction(k)))
                col_sum += acc.abs_ub(hq, hr) * nu_pow[i + 1]
        cn = (q_hi * col_sum) / nu_pow[j]
        if cn > Z1_fin:
            Z1_fin = cn
    Z1_tail = q_ub(Fraction(2) * q_hi * mu_N * a_norm_ub)
    Z_tot = q_ub(max(Z0, Z1_fin) + Z1_tail)

    AN_KN_norm = Fraction(0)
    for k in range(1, N + 1):
        cs = sum(A_abs_ub[i][k - 1] * nu_pow[i + 1] for i in range(N))
        cn = (Fraction(k) * cs) / nu_pow[k]
        if cn > AN_KN_norm:
            AN_KN_norm = cn
    Z2 = q_ub(Fraction(2) * q_hi * max(AN_KN_norm, mu_N))

    if Z_tot >= 1:
        return {"verified": False, "reason": f"Z_tot={float(Z_tot):.4f}>=1 (Z0={float(Z0):.3f},Z1t={float(Z1_tail):.3f})"}
    one_m_Z = Fraction(1) - Z_tot
    disc = one_m_Z * one_m_Z - Fraction(4) * Y0 * Z2
    if disc <= 0:
        return {"verified": False, "reason": f"disc<=0 (Y0={float(Y0):.2e}, Z={float(Z_tot):.3f}, Z2={float(Z2):.2f})"}

    sd_lb = q_sqrt_lb(disc, bits=28)
    r0_raw = (one_m_Z - sd_lb) / (Fraction(2) * Z2)
    r1_raw = (one_m_Z + sd_lb) / (Fraction(2) * Z2)
    # Pick clean rationals strictly inside (r_minus, r_plus): 2% above r0_raw (capped at midpoint), 1% below r1_raw!
    r_mid = (r0_raw + r1_raw) / 2
    r0 = q_ub(min(r_mid, r0_raw * Fraction(102, 100) + Fraction(1, 1 << 36)), max_den=1 << 32)
    r1 = q_lb(max(r_mid, r1_raw * Fraction(99, 100)), max_den=1 << 28)
    if not (r0 > 0 and r0 < r1 and Z2 * r0 * r0 - one_m_Z * r0 + Y0 < 0 and Z2 * r1 * r1 - one_m_Z * r1 + Y0 < 0):
        return {"verified": False, "reason": "r0/r1 rounding fail"}

    a1_lo = a_jets[0].lin_iv(hq, hr).lo
    if a1_lo - r0 / nu <= 0:
        return {"verified": False, "reason": "nontriviality fail"}

    return {
        "verified": True,
        "Y0": Y0,
        "Z0": Z0,
        "Z1_fin": Z1_fin,
        "Z1_tail": Z1_tail,
        "Z_tot": Z_tot,
        "Z2": Z2,
        "r0": r0,
        "r1": r1,
    }


def verify_bloch_box_affine_q(
    q_lo: Fraction,
    q_hi: Fraction,
    r_lo: Fraction,
    r_hi: Fraction,
    nu: Fraction,
    sigma_mode: str,
    sigma_val: Fraction,
    a0: list[Fraction],
    aq: list[Fraction],
    ar: list[Fraction],
    r0_roll: Fraction,
    is_real: bool,
    lam0: tuple[Fraction, Fraction],
    lam_q: tuple[Fraction, Fraction],
    lam_r: tuple[Fraction, Fraction],
    p0: list[tuple[Fraction, Fraction]],
    pq: list[tuple[Fraction, Fraction]],
    pr: list[tuple[Fraction, Fraction]],
    n_star: int,
    A_fin: list[list[tuple[Fraction, Fraction]]],
) -> dict:
    """Exact-Q 2D Radii-Polynomial certification for an unstable Bloch eigenpair with affine centers."""
    N = len(a0)
    dim_p = len(p0)
    M = (dim_p - 1) // 2
    dim = dim_p + 1
    qc = (q_lo + q_hi) / 2
    rc = (r_lo + r_hi) / 2
    hq = (q_hi - q_lo) / 2
    hr = (r_hi - r_lo) / 2
    Q = QI(q_lo, q_hi)

    def kap_ab(n: int) -> tuple[Fraction, Fraction]:
        if sigma_mode == "half_q":
            return Fraction(2 * n + 1, 2), Fraction(0)
        return Fraction(n), sigma_val

    sig_hi = (q_hi / 2) if sigma_mode == "half_q" else sigma_val
    sig_lo = (q_lo / 2) if sigma_mode == "half_q" else sigma_val
    assert sig_lo > 0 and (sig_hi <= q_lo / 2 if sigma_mode == "fixed" else sig_hi <= q_hi / 2)

    lam_re_jet = QJet2(lam0[0], lam_q[0], lam_r[0], QI.pt(0))
    lam_im_jet = QJet2(lam0[1], lam_q[1], lam_r[1], QI.pt(0))
    lam_re_min = lam_re_jet.lin_iv(hq, hr).lo
    if lam_re_min <= 0:
        return {"verified": False, "reason": f"lam_re_min={float(lam_re_min):.4e}<=0"}

    kap_min = (M + 1) * q_lo - sig_hi
    if kap_min <= 1:
        return {"verified": False, "reason": "kap_min<=1"}
    k2m1 = kap_min * kap_min - Fraction(1)
    if k2m1 * k2m1 <= r_hi:
        return {"verified": False, "reason": "tail not negative"}
    g_min_abs = (kap_min ** 2) * (k2m1 * k2m1 - r_hi)
    rho_tail = q_ub(Fraction(1) / (g_min_abs + lam_re_min))
    eta_tail = q_ub(kap_min / g_min_abs)

    nu_pow = [nu ** k for k in range(M + N + 2)]
    a_jets = [QJet2(a0[k], aq[k], ar[k], QI.pt(0)) for k in range(N)]
    a_norm_ub = q_ub(sum(a_jets[k].abs_ub(hq, hr) * nu_pow[k + 1] for k in range(N)))
    delta_u = Fraction(2) * r0_roll
    w_fin = [Fraction(1)] + [nu_pow[abs(n)] for n in range(-M, M + 1)]

    r_jet = QJet2(rc, Fraction(0), Fraction(1), QI.pt(0))

    kap_jets: list[QJet2] = []
    g_jets: list[QJet2] = []
    for n in range(-M, M + 1):
        al, be = kap_ab(n)
        kj = QJet2(al * qc + be, al, Fraction(0), QI.pt(0))
        kap_jets.append(kj)
        k2j = kj.sq(hq, hr)
        one_m_k2 = QJet2.const(1).sub(k2j)
        gj = k2j.mul(r_jet.sub(one_m_k2.sq(hq, hr)), hq, hr)
        g_jets.append(gj)

    if is_real:
        assert lam0[1] == 0 and lam_q[1] == 0 and lam_r[1] == 0
        p_jets = [QJet2(p0[idx][0], pq[idx][0], pr[idx][0], QI.pt(0)) for idx in range(dim_p)]
        Af = [[A_fin[i][j][0] for j in range(dim)] for i in range(dim)]
        p_norm_ub = q_ub(sum(p_jets[n + M].abs_ub(hq, hr) * nu_pow[abs(n)] for n in range(-M, M + 1)))

        conv_jets: dict[int, QJet2] = {}
        for n in range(-(M + N), M + N + 1):
            acc = QJet2.const(0)
            for j in range(-M, M + 1):
                aj = _odd_get_jet(a_jets, n - j)
                if aj is not None:
                    acc = acc.add(aj.mul(p_jets[j + M], hq, hr))
            conv_jets[n] = acc

        H_jets: list[QJet2] = [p_jets[n_star + M].sub(QJet2.const(1))]
        for n in range(-M, M + 1):
            idx = n + M
            t1 = g_jets[idx].sub(lam_re_jet).mul(p_jets[idx], hq, hr)
            t2 = kap_jets[idx].mul(conv_jets[n], hq, hr)
            H_jets.append(t1.sub(t2))

        Y0_fin = Fraction(0)
        for i in range(dim):
            row = Af[i]
            c0 = Fraction(0); cu = Fraction(0); cv = Fraction(0)
            r_lo_s = Fraction(0); r_hi_s = Fraction(0)
            for j in range(dim):
                aij = row[j]
                if aij == 0:
                    continue
                hj = H_jets[j]
                c0 += aij * hj.c0; cu += aij * hj.cu; cv += aij * hj.cv
                if aij > 0:
                    r_lo_s += aij * hj.rem.lo; r_hi_s += aij * hj.rem.hi
                else:
                    r_lo_s += aij * hj.rem.hi; r_hi_s += aij * hj.rem.lo
            Y0_fin += (abs(c0) + abs(cu) * hq + abs(cv) * hr + max(abs(r_lo_s), abs(r_hi_s))) * w_fin[i]

        Y0_tail = Fraction(0)
        for n in list(range(-(M + N), -M)) + list(range(M + 1, M + N + 1)):
            c_ub = conv_jets[n].abs_ub(hq, hr)
            if c_ub > 0:
                al, be = kap_ab(n)
                kiv = al * Q + QI.pt(be)
                k_lo_abs = min(abs(kiv.lo), abs(kiv.hi))
                k_hi_abs = kiv.abs_ub()
                g_abs_lo = (k_lo_abs ** 2) * ((k_lo_abs * k_lo_abs - Fraction(1)) ** 2 - r_hi)
                Y0_tail += (k_hi_abs * c_ub / (g_abs_lo + lam_re_min)) * nu_pow[abs(n)]

        A_fin_norm = Fraction(0)
        A_fin_K_norm = Fraction(0)
        for j in range(dim):
            col_s = sum(abs(Af[i][j]) * w_fin[i] for i in range(dim))
            cn = col_s / w_fin[j]
            if cn > A_fin_norm:
                A_fin_norm = cn
            if j >= 1:
                ck = (col_s * kap_jets[j - 1].abs_ub(hq, hr)) / w_fin[j]
                if ck > A_fin_K_norm:
                    A_fin_K_norm = ck

        K_op_bound = max(A_fin_K_norm, eta_tail)
        Y0 = q_ub(Y0_fin + Y0_tail + K_op_bound * delta_u * p_norm_ub)

        Z0_fin = Fraction(0)
        c0_sum = Fraction(0)
        for i in range(dim):
            row = Af[i]
            c0 = Fraction(1) if i == 0 else Fraction(0)
            cu = Fraction(0); cv = Fraction(0)
            for idx in range(dim_p):
                aij = row[1 + idx]
                if aij != 0:
                    pj = p_jets[idx]
                    c0 += aij * pj.c0; cu += aij * pj.cu; cv += aij * pj.cv
            c0_sum += (abs(c0) + abs(cu) * hq + abs(cv) * hr) * w_fin[i]
        Z0_fin = max(Z0_fin, c0_sum)

        for j_idx in range(dim_p):
            j_n = j_idx - M
            col_idx = 1 + j_idx
            dh_col: list[QJet2] = [QJet2.const(1 if j_n == n_star else 0)]
            for n_idx in range(dim_p):
                aj = _odd_get_jet(a_jets, (n_idx - M) - j_n)
                val = kap_jets[n_idx].mul(aj, hq, hr).scale(Fraction(-1)) if aj is not None else QJet2.const(0)
                if n_idx == j_idx:
                    val = val.add(g_jets[n_idx].sub(lam_re_jet))
                dh_col.append(val)
            col_sum = Fraction(0)
            for i in range(dim):
                row = Af[i]
                c0 = Fraction(1) if i == col_idx else Fraction(0)
                cu = Fraction(0); cv = Fraction(0)
                r_lo_s = Fraction(0); r_hi_s = Fraction(0)
                for k in range(dim):
                    aik = row[k]
                    if aik == 0:
                        continue
                    dk = dh_col[k]
                    c0 -= aik * dk.c0; cu -= aik * dk.cu; cv -= aik * dk.cv
                    if aik > 0:
                        r_lo_s -= aik * dk.rem.hi; r_hi_s -= aik * dk.rem.lo
                    else:
                        r_lo_s -= aik * dk.rem.lo; r_hi_s -= aik * dk.rem.hi
                col_sum += (abs(c0) + abs(cu) * hq + abs(cv) * hr + max(abs(r_lo_s), abs(r_hi_s))) * w_fin[i]
            cn = col_sum / w_fin[col_idx]
            if cn > Z0_fin:
                Z0_fin = cn

        Z1_fin = Fraction(0)
        for j_n in list(range(-(M + N), -M)) + list(range(M + 1, M + N + 1)):
            dh_tail_col: list[QJet2] = []
            for n_idx in range(dim_p):
                aj = _odd_get_jet(a_jets, (n_idx - M) - j_n)
                dh_tail_col.append(kap_jets[n_idx].mul(aj, hq, hr).scale(Fraction(-1)) if aj is not None else QJet2.const(0))
            col_sum = Fraction(0)
            for i in range(dim):
                row = Af[i]
                c0 = Fraction(0); cu = Fraction(0); cv = Fraction(0)
                r_lo_s = Fraction(0); r_hi_s = Fraction(0)
                for n_idx in range(dim_p):
                    ai = row[1 + n_idx]
                    if ai == 0:
                        continue
                    dk = dh_tail_col[n_idx]
                    c0 += ai * dk.c0; cu += ai * dk.cu; cv += ai * dk.cv
                    if ai > 0:
                        r_lo_s += ai * dk.rem.lo; r_hi_s += ai * dk.rem.hi
                    else:
                        r_lo_s += ai * dk.rem.hi; r_hi_s += ai * dk.rem.lo
                col_sum += (abs(c0) + abs(cu) * hq + abs(cv) * hr + max(abs(r_lo_s), abs(r_hi_s))) * w_fin[i]
            cn = col_sum / nu_pow[abs(j_n)]
            if cn > Z1_fin:
                Z1_fin = cn

        Z1_tail = q_ub(eta_tail * Fraction(2) * a_norm_ub)
        Z_roll = q_ub(K_op_bound * delta_u)
        Z_tot = q_ub(max(Z0_fin, Z1_fin) + Z1_tail + Z_roll)
        Z2 = q_ub(Fraction(2) * max(A_fin_norm, rho_tail))

    else:
        pr_jets = [QJet2(p0[idx][0], pq[idx][0], pr[idx][0], QI.pt(0)) for idx in range(dim_p)]
        pi_jets = [QJet2(p0[idx][1], pq[idx][1], pr[idx][1], QI.pt(0)) for idx in range(dim_p)]
        Af_re = [[A_fin[i][j][0] for j in range(dim)] for i in range(dim)]
        Af_im = [[A_fin[i][j][1] for j in range(dim)] for i in range(dim)]
        p_norm_ub = q_ub(sum(
            q_sqrt_ub(pr_jets[n + M].abs_ub(hq, hr) ** 2 + pi_jets[n + M].abs_ub(hq, hr) ** 2, bits=24) * nu_pow[abs(n)]
            for n in range(-M, M + 1)
        ))

        conv_re: dict[int, QJet2] = {}
        conv_im: dict[int, QJet2] = {}
        for n in range(-(M + N), M + N + 1):
            ar_acc = QJet2.const(0)
            ai_acc = QJet2.const(0)
            for j in range(-M, M + 1):
                aj = _odd_get_jet(a_jets, n - j)
                if aj is not None:
                    ar_acc = ar_acc.add(aj.mul(pr_jets[j + M], hq, hr))
                    ai_acc = ai_acc.add(aj.mul(pi_jets[j + M], hq, hr))
            conv_re[n] = ar_acc
            conv_im[n] = ai_acc

        Hr_jets: list[QJet2] = [pr_jets[n_star + M].sub(QJet2.const(1))]
        Hi_jets: list[QJet2] = [pi_jets[n_star + M]]
        for n in range(-M, M + 1):
            idx = n + M
            d_re = g_jets[idx].sub(lam_re_jet)
            hr_n = d_re.mul(pr_jets[idx], hq, hr).add(lam_im_jet.mul(pi_jets[idx], hq, hr)).sub(kap_jets[idx].mul(conv_re[n], hq, hr))
            hi_n = d_re.mul(pi_jets[idx], hq, hr).sub(lam_im_jet.mul(pr_jets[idx], hq, hr)).sub(kap_jets[idx].mul(conv_im[n], hq, hr))
            Hr_jets.append(hr_n)
            Hi_jets.append(hi_n)

        def _cmat_dot_abs(r_re: list[Fraction], r_im: list[Fraction], vr: list[QJet2], vi: list[QJet2], id_flag: bool = False, sign: int = 1) -> Fraction:
            c0r = Fraction(1) if id_flag else Fraction(0)
            cur = Fraction(0); cvr = Fraction(0); rlr = Fraction(0); rhr = Fraction(0)
            c0i = Fraction(0); cui = Fraction(0); cvi = Fraction(0); rli = Fraction(0); rhi = Fraction(0)
            for k in range(len(vr)):
                ar, ai = r_re[k], r_im[k]
                if ar == 0 and ai == 0:
                    continue
                if sign < 0:
                    ar, ai = -ar, -ai
                vrk, vik = vr[k], vi[k]
                if ar != 0:
                    c0r += ar * vrk.c0; cur += ar * vrk.cu; cvr += ar * vrk.cv
                    c0i += ar * vik.c0; cui += ar * vik.cu; cvi += ar * vik.cv
                    if ar > 0:
                        rlr += ar * vrk.rem.lo; rhr += ar * vrk.rem.hi
                        rli += ar * vik.rem.lo; rhi += ar * vik.rem.hi
                    else:
                        rlr += ar * vrk.rem.hi; rhr += ar * vrk.rem.lo
                        rli += ar * vik.rem.hi; rhi += ar * vik.rem.lo
                if ai != 0:
                    c0r -= ai * vik.c0; cur -= ai * vik.cu; cvr -= ai * vik.cv
                    c0i += ai * vrk.c0; cui += ai * vrk.cu; cvi += ai * vrk.cv
                    if ai > 0:
                        rlr -= ai * vik.rem.hi; rhr -= ai * vik.rem.lo
                        rli += ai * vrk.rem.lo; rhi += ai * vrk.rem.hi
                    else:
                        rlr -= ai * vik.rem.lo; rhr -= ai * vik.rem.hi
                        rli += ai * vrk.rem.hi; rhi += ai * vrk.rem.lo
            ub_r = abs(c0r) + abs(cur) * hq + abs(cvr) * hr + max(abs(rlr), abs(rhr))
            ub_i = abs(c0i) + abs(cui) * hq + abs(cvi) * hr + max(abs(rli), abs(rhi))
            if ub_i == 0:
                return ub_r
            if ub_r == 0:
                return ub_i
            return q_sqrt_ub(ub_r * ub_r + ub_i * ub_i, bits=24)

        Y0_fin = Fraction(0)
        for i in range(dim):
            Y0_fin += _cmat_dot_abs(Af_re[i], Af_im[i], Hr_jets, Hi_jets) * w_fin[i]

        Y0_tail = Fraction(0)
        for n in list(range(-(M + N), -M)) + list(range(M + 1, M + N + 1)):
            cr_ub = conv_re[n].abs_ub(hq, hr)
            ci_ub = conv_im[n].abs_ub(hq, hr)
            if cr_ub > 0 or ci_ub > 0:
                al, be = kap_ab(n)
                kiv = al * Q + QI.pt(be)
                k_lo_abs = min(abs(kiv.lo), abs(kiv.hi))
                k_hi_abs = kiv.abs_ub()
                g_abs_lo = (k_lo_abs ** 2) * ((k_lo_abs * k_lo_abs - Fraction(1)) ** 2 - r_hi)
                c_abs = q_sqrt_ub(cr_ub * cr_ub + ci_ub * ci_ub, bits=24)
                Y0_tail += (k_hi_abs * c_abs / (g_abs_lo + lam_re_min)) * nu_pow[abs(n)]

        A_fin_norm = Fraction(0)
        A_fin_K_norm = Fraction(0)
        for j in range(dim):
            col_s = sum(q_sqrt_ub(Af_re[i][j] ** 2 + Af_im[i][j] ** 2, bits=24) * w_fin[i] for i in range(dim))
            cn = col_s / w_fin[j]
            if cn > A_fin_norm:
                A_fin_norm = cn
            if j >= 1:
                ck = (col_s * kap_jets[j - 1].abs_ub(hq, hr)) / w_fin[j]
                if ck > A_fin_K_norm:
                    A_fin_K_norm = ck

        K_op_bound = max(A_fin_K_norm, eta_tail)
        Y0 = q_ub(Y0_fin + Y0_tail + K_op_bound * delta_u * p_norm_ub)

        Z0_fin = Fraction(0)
        col0_r = [QJet2.const(0)] + [p.scale(Fraction(-1)) for p in pr_jets]
        col0_i = [QJet2.const(0)] + [p.scale(Fraction(-1)) for p in pi_jets]
        c0_sum = sum(_cmat_dot_abs(Af_re[i], Af_im[i], col0_r, col0_i, id_flag=(i == 0), sign=-1) * w_fin[i] for i in range(dim))
        Z0_fin = max(Z0_fin, c0_sum)

        zero_jet = QJet2.const(0)
        neg_lam_im = lam_im_jet.scale(Fraction(-1))
        for j_idx in range(dim_p):
            j_n = j_idx - M
            col_idx = 1 + j_idx
            dhr = [QJet2.const(1 if j_n == n_star else 0)]
            dhi = [zero_jet]
            for n_idx in range(dim_p):
                aj = _odd_get_jet(a_jets, (n_idx - M) - j_n)
                vr = kap_jets[n_idx].mul(aj, hq, hr).scale(Fraction(-1)) if aj is not None else zero_jet
                if n_idx == j_idx:
                    vr = vr.add(g_jets[n_idx].sub(lam_re_jet))
                    vi = neg_lam_im
                else:
                    vi = zero_jet
                dhr.append(vr)
                dhi.append(vi)
            col_sum = sum(_cmat_dot_abs(Af_re[i], Af_im[i], dhr, dhi, id_flag=(i == col_idx), sign=-1) * w_fin[i] for i in range(dim))
            cn = col_sum / w_fin[col_idx]
            if cn > Z0_fin:
                Z0_fin = cn

        Z1_fin = Fraction(0)
        zero_p = [zero_jet] * dim_p
        for j_n in list(range(-(M + N), -M)) + list(range(M + 1, M + N + 1)):
            dhr_t = []
            for n_idx in range(dim_p):
                aj = _odd_get_jet(a_jets, (n_idx - M) - j_n)
                dhr_t.append(kap_jets[n_idx].mul(aj, hq, hr).scale(Fraction(-1)) if aj is not None else zero_jet)
            col_sum = sum(_cmat_dot_abs(Af_re[i][1:], Af_im[i][1:], dhr_t, zero_p) * w_fin[i] for i in range(dim))
            cn = col_sum / nu_pow[abs(j_n)]
            if cn > Z1_fin:
                Z1_fin = cn

        Z1_tail = q_ub(eta_tail * Fraction(2) * a_norm_ub)
        Z_roll = q_ub(K_op_bound * delta_u)
        Z_tot = q_ub(max(Z0_fin, Z1_fin) + Z1_tail + Z_roll)
        Z2 = q_ub(Fraction(2) * max(A_fin_norm, rho_tail))

    if Z_tot >= 1:
        return {"verified": False, "reason": f"Z_tot={float(Z_tot):.4f}>=1 (Z0={float(Z0_fin):.3f},Z1t={float(Z1_tail):.3f},Zr={float(Z_roll):.3f})"}
    one_m_Z = Fraction(1) - Z_tot
    disc = one_m_Z * one_m_Z - Fraction(4) * Y0 * Z2
    if disc <= 0:
        return {"verified": False, "reason": f"disc<=0 (Y0={float(Y0):.2e}, Z={float(Z_tot):.3f}, Z2={float(Z2):.2f})"}

    sd_lb = q_sqrt_lb(disc, bits=28)
    r0_raw = (one_m_Z - sd_lb) / (Fraction(2) * Z2)
    r1_raw = (one_m_Z + sd_lb) / (Fraction(2) * Z2)
    r_mid = (r0_raw + r1_raw) / 2
    r0 = q_ub(min(r_mid, r0_raw * Fraction(102, 100) + Fraction(1, 1 << 36)), max_den=1 << 32)
    if not (r0 > 0 and Z2 * r0 * r0 - one_m_Z * r0 + Y0 < 0):
        return {"verified": False, "reason": "r0 rounding fail"}
    re_lb = lam_re_min - r0
    if re_lb <= 0:
        return {"verified": False, "reason": f"re_lb={float(re_lb):.4e}<=0 (r0={float(r0):.3e})"}
    if Fraction(1) - r0 / nu_pow[abs(n_star)] <= 0:
        return {"verified": False, "reason": "p_n* nontriviality fail"}

    return {
        "verified": True,
        "is_real": is_real,
        "Y0": Y0,
        "Z0_fin": Z0_fin,
        "Z1_fin": Z1_fin,
        "Z1_tail": Z1_tail,
        "Z_roll": Z_roll,
        "Z_tot": Z_tot,
        "Z2": Z2,
        "r0": r0,
        "re_lambda_lb": re_lb,
    }
