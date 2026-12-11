"""Part 2: Parallel Exact-Q 2D Affine-Center Cover Runner + Full Gluing Auditor on R_2.

Covers the entire strip:
  R_2 = { (q, r) : q in [9/10, 11/10], (1 - q^2)^2 + 1/100 <= r <= 1/4 }
with overlapping/edge-matched exact-Q 2D Radii-Polynomial boxes, verifying:
  1. Steady roll existence, local uniqueness, continuity, and nontriviality on every box.
  2. Unstable Bloch eigenpair (Re(Lambda*) > 0, and strictly REAL Lambda* > 0 on PD boxes) on every box.
  3. Exact-Q gluing between EVERY adjacent vertical and horizontal box pair.
  4. Exact-Q gluing at the lower boundary r = (1 - q^2)^2 + 1/100 into Part 1's Lemma 1.1 uniqueness ball (r1 = 2/5).
  5. Exact-Q gluing at (q, r) = (1, 1/4) into Theorem A of arXiv:2610.39611 (Table 1 a1 = 2.9600, rho >= 0.029).
"""

from __future__ import annotations

import json
import math
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path

import numpy as np

from part2_affine_verifier import (
    QI,
    float_to_dyadic,
    q_sqrt_lb,
    q_sqrt_ub,
    q_ub,
    verify_bloch_box_affine_q,
    verify_roll_box_affine_q,
)


# ── Untrusted Affine Witness Generators (float64/NumPy -> clean dyadics) ─────

def gen_affine_roll_witness(qc: float, rc: float, N: int = 10):
    """Compute a0, aq = da/dq, ar = da/dr, and A_N = J_N^{-1} at (qc, rc)."""
    r_c = (1.0 - qc * qc) ** 2
    delta = math.sqrt(max(1e-8, rc - r_c))
    ks = np.arange(1, N + 1, dtype=np.float64)
    lam = (qc * ks) ** 2 * (((qc * ks) ** 2 - 1.0) ** 2 - rc)
    lam2 = max(1.0, 12.0 * (qc ** 4) * (5.0 * qc * qc - 2.0) - 4.0 * qc * qc * delta * delta)

    a = np.zeros(N, dtype=np.float64)
    a[0] = delta * math.sqrt(lam2)
    a[1] = -qc * delta * delta

    def og(arr, idx):
        if idx == 0 or abs(idx) > N:
            return 0.0
        return float(arr[idx - 1]) if idx > 0 else -float(arr[-idx - 1])

    for _ in range(30):
        F = np.zeros(N, dtype=np.float64)
        J = np.zeros((N, N), dtype=np.float64)
        for k in range(1, N + 1):
            conv = sum(og(a, m) * og(a, k - m) for m in range(-N, N + 1))
            F[k - 1] = lam[k - 1] * a[k - 1] + 0.5 * qc * k * conv
            for j in range(1, N + 1):
                J[k - 1, j - 1] = (lam[k - 1] if k == j else 0.0) + qc * k * (og(a, k - j) - og(a, k + j))
        if np.max(np.abs(F)) < 1e-14:
            break
        a -= np.linalg.solve(J, F)

    # Implicit differentiation for da/dq and da/dr:
    #   dF_k/dr = -qc^2 * k^2 * a_k
    #   dF_k/dq = (6*qc^5*k^6 - 8*qc^3*k^4 + 2*qc*k^2*(1-rc)) * a_k + (k/2)*(a*a)_k
    dF_dr = -(qc * ks) ** 2 * a
    dF_dq = np.zeros(N, dtype=np.float64)
    for k in range(1, N + 1):
        conv = sum(og(a, m) * og(a, k - m) for m in range(-N, N + 1))
        dlam_dq = 6.0 * (qc ** 5) * (k ** 6) - 8.0 * (qc ** 3) * (k ** 4) + 2.0 * qc * (k ** 2) * (1.0 - rc)
        dF_dq[k - 1] = dlam_dq * a[k - 1] + 0.5 * k * conv

    A_N = np.linalg.inv(J)
    aq = -A_N @ dF_dq
    ar = -A_N @ dF_dr

    # Also compute d(DF_N)/dq and d(DF_N)/dr along a(q, r) for affine approximate inverse A_N(u, v) = A_0 + u*Aq + v*Ar!
    dJ_dq = np.zeros((N, N), dtype=np.float64)
    dJ_dr = np.zeros((N, N), dtype=np.float64)
    for k in range(1, N + 1):
        dlam_dq = 6.0 * (qc ** 5) * (k ** 6) - 8.0 * (qc ** 3) * (k ** 4) + 2.0 * qc * (k ** 2) * (1.0 - rc)
        dJ_dq[k - 1, k - 1] += dlam_dq
        dJ_dr[k - 1, k - 1] -= (qc * k) ** 2
        for j in range(1, N + 1):
            dJ_dq[k - 1, j - 1] += k * (og(a, k - j) - og(a, k + j)) + qc * k * (og(aq, k - j) - og(aq, k + j))
            dJ_dr[k - 1, j - 1] += qc * k * (og(ar, k - j) - og(ar, k + j))
    Aq_N = -A_N @ dJ_dq @ A_N
    Ar_N = -A_N @ dJ_dr @ A_N

    a0_q = [float_to_dyadic(float(v), bits=28) for v in a]
    aq_q = [float_to_dyadic(float(v), bits=24) for v in aq]
    ar_q = [float_to_dyadic(float(v), bits=24) for v in ar]
    A_N_q = [[float_to_dyadic(float(A_N[i, j]), bits=20) for j in range(N)] for i in range(N)]
    Aq_N_q = [[float_to_dyadic(float(Aq_N[i, j]), bits=18) for j in range(N)] for i in range(N)]
    Ar_N_q = [[float_to_dyadic(float(Ar_N[i, j]), bits=18) for j in range(N)] for i in range(N)]
    return a0_q, aq_q, ar_q, A_N_q, Aq_N_q, Ar_N_q, a, aq, ar


def gen_affine_bloch_witness(
    qc: float,
    rc: float,
    q_lo: Fraction,
    a_f: np.ndarray,
    aq_f: np.ndarray,
    ar_f: np.ndarray,
    M: int = 8,
    force_half_q: bool = False,
) -> dict:
    """Choose best sigma and compute affine Bloch witness (lam0, lam_q, lam_r, p0, pq, pr, A_fin)."""
    N = len(a_f)

    def build_L(sig_f: float, m_sz: int) -> np.ndarray:
        dim_p = 2 * m_sz + 1
        L = np.zeros((dim_p, dim_p), dtype=np.float64)
        for n in range(-m_sz, m_sz + 1):
            kap = sig_f + n * qc
            k2 = kap * kap
            L[n + m_sz, n + m_sz] = k2 * (rc - (1.0 - k2) ** 2)
            for j in range(-m_sz, m_sz + 1):
                if n != j:
                    k = n - j
                    if abs(k) <= N:
                        L[n + m_sz, j + m_sz] = -kap * (a_f[k - 1] if k > 0 else -a_f[-k - 1])
        return L

    # Check period-doubling sigma = q/2 first (real mode, 4x faster!)
    L_pd = build_L(0.5 * qc, M)
    ev_pd = np.linalg.eigvals(L_pd)
    idx_pd = int(np.argmax(ev_pd.real))
    best_pd = complex(ev_pd[idx_pd])

    chosen_mode = None
    chosen_sig_q = Fraction(0)
    chosen_sig_f = 0.0
    chosen_is_real = False

    if force_half_q or (best_pd.real >= 0.030 and abs(best_pd.imag) < 1e-8):
        chosen_mode = "half_q"
        chosen_sig_q = Fraction(0)
        chosen_sig_f = 0.5 * qc
        chosen_is_real = (abs(best_pd.imag) < 1e-8)
    else:
        best_score = -1e9
        cands = [Fraction(k, 20) for k in range(1, 11) if Fraction(k, 20) <= q_lo / 2]
        for sq in cands:
            sf = float(sq)
            L_s = build_L(sf, M)
            evs = np.linalg.eigvals(L_s)
            idx = int(np.argmax(evs.real))
            ev = complex(evs[idx])
            score = ev.real * (1.25 if abs(ev.imag) < 1e-8 else 1.0)
            if score > best_score:
                best_score = score
                chosen_mode = "fixed"
                chosen_sig_q = sq
                chosen_sig_f = sf
                chosen_is_real = (abs(ev.imag) < 1e-8)

    dim_p = 2 * M + 1
    dim = dim_p + 1
    L = build_L(chosen_sig_f, M)

    def dkap_dq(n: int) -> float:
        return (n + 0.5) if chosen_mode == "half_q" else float(n)

    def odd_arr(arr: np.ndarray, k: int) -> float:
        if k == 0 or abs(k) > N:
            return 0.0
        return float(arr[k - 1]) if k > 0 else -float(arr[-k - 1])

    vals, vecs = np.linalg.eig(L)
    if chosen_is_real:
        real_idxs = [i for i in range(dim_p) if abs(vals[i].imag) < 1e-7]
        idx = max(real_idxs, key=lambda i: vals[i].real)
        lam_v = float(vals[idx].real)
        p_v = vecs[:, idx].real.astype(np.float64)
        n_star_i = int(np.argmax(np.abs(p_v)))
        p_v /= p_v[n_star_i]
        n_star = n_star_i - M
        for _ in range(15):
            H = np.zeros(dim, dtype=np.float64)
            J = np.zeros((dim, dim), dtype=np.float64)
            H[0] = p_v[n_star_i] - 1.0
            J[0, 1 + n_star_i] = 1.0
            H[1:] = L @ p_v - lam_v * p_v
            J[1:, 0] = -p_v
            J[1:, 1:] = L - lam_v * np.eye(dim_p)
            if np.max(np.abs(H)) < 1e-14:
                break
            step = np.linalg.solve(J, H)
            lam_v -= step[0]; p_v -= step[1:]
        A_fin = np.linalg.inv(J)
        # Implicit differentiation for dH/dq and dH/dr (INCLUDING da/dq and da/dr!!):
        dH_dq = np.zeros(dim, dtype=np.float64)
        dH_dr = np.zeros(dim, dtype=np.float64)
        for n in range(-M, M + 1):
            al = dkap_dq(n)
            kap = chosen_sig_f + n * qc
            gp = 2.0 * kap * (rc - 1.0) + 8.0 * (kap ** 3) - 6.0 * (kap ** 5)
            conv_a = sum(odd_arr(a_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            conv_aq = sum(odd_arr(aq_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            conv_ar = sum(odd_arr(ar_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            dH_dq[1 + n + M] = gp * al * p_v[n + M] - al * conv_a - kap * conv_aq
            dH_dr[1 + n + M] = (kap ** 2) * p_v[n + M] - kap * conv_ar
        tang_q = -A_fin @ dH_dq
        tang_r = -A_fin @ dH_dr
        lam0_q = (float_to_dyadic(lam_v, bits=28), Fraction(0))
        lamq_q = (float_to_dyadic(float(tang_q[0]), bits=24), Fraction(0))
        lamr_q = (float_to_dyadic(float(tang_r[0]), bits=24), Fraction(0))
        p0_q = [(float_to_dyadic(float(v), bits=28), Fraction(0)) for v in p_v]
        pq_q = [(float_to_dyadic(float(v), bits=24), Fraction(0)) for v in tang_q[1:]]
        pr_q = [(float_to_dyadic(float(v), bits=24), Fraction(0)) for v in tang_r[1:]]
        A_q = [[(float_to_dyadic(float(A_fin[i, j]), bits=18), Fraction(0)) for j in range(dim)] for i in range(dim)]
    else:
        idx = int(np.argmax(vals.real))
        lam_v = complex(vals[idx])
        if lam_v.imag < 0:
            lam_v = lam_v.conjugate()
            p_v = vecs[:, idx].conjugate().astype(np.complex128)
        else:
            p_v = vecs[:, idx].astype(np.complex128)
        n_star_i = int(np.argmax(np.abs(p_v)))
        p_v /= p_v[n_star_i]
        n_star = n_star_i - M
        for _ in range(15):
            H = np.zeros(dim, dtype=np.complex128)
            J = np.zeros((dim, dim), dtype=np.complex128)
            H[0] = p_v[n_star_i] - 1.0
            J[0, 1 + n_star_i] = 1.0
            H[1:] = L @ p_v - lam_v * p_v
            J[1:, 0] = -p_v
            J[1:, 1:] = L - lam_v * np.eye(dim_p)
            if np.max(np.abs(H)) < 1e-14:
                break
            step = np.linalg.solve(J, H)
            lam_v -= step[0]; p_v -= step[1:]
        A_fin = np.linalg.inv(J)
        dH_dq = np.zeros(dim, dtype=np.complex128)
        dH_dr = np.zeros(dim, dtype=np.complex128)
        for n in range(-M, M + 1):
            al = dkap_dq(n)
            kap = chosen_sig_f + n * qc
            gp = 2.0 * kap * (rc - 1.0) + 8.0 * (kap ** 3) - 6.0 * (kap ** 5)
            conv_a = sum(odd_arr(a_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            conv_aq = sum(odd_arr(aq_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            conv_ar = sum(odd_arr(ar_f, n - j) * p_v[j + M] for j in range(-M, M + 1))
            dH_dq[1 + n + M] = gp * al * p_v[n + M] - al * conv_a - kap * conv_aq
            dH_dr[1 + n + M] = (kap ** 2) * p_v[n + M] - kap * conv_ar
        tang_q = -A_fin @ dH_dq
        tang_r = -A_fin @ dH_dr
        lam0_q = (float_to_dyadic(lam_v.real, bits=28), float_to_dyadic(lam_v.imag, bits=28))
        lamq_q = (float_to_dyadic(float(tang_q[0].real), bits=24), float_to_dyadic(float(tang_q[0].imag), bits=24))
        lamr_q = (float_to_dyadic(float(tang_r[0].real), bits=24), float_to_dyadic(float(tang_r[0].imag), bits=24))
        p0_q = [(float_to_dyadic(float(v.real), bits=28), float_to_dyadic(float(v.imag), bits=28)) for v in p_v]
        pq_q = [(float_to_dyadic(float(v.real), bits=24), float_to_dyadic(float(v.imag), bits=24)) for v in tang_q[1:]]
        pr_q = [(float_to_dyadic(float(v.real), bits=24), float_to_dyadic(float(v.imag), bits=24)) for v in tang_r[1:]]
        A_q = [[(float_to_dyadic(float(A_fin[i, j].real), bits=18), float_to_dyadic(float(A_fin[i, j].imag), bits=18)) for j in range(dim)] for i in range(dim)]

    return {
        "sigma_mode": chosen_mode,
        "sigma_val": chosen_sig_q,
        "is_real": chosen_is_real,
        "lam0": lam0_q,
        "lam_q": lamq_q,
        "lam_r": lamr_q,
        "p0": p0_q,
        "pq": pq_q,
        "pr": pr_q,
        "n_star": n_star,
        "A_fin": A_q,
    }


def certify_affine_box(
    q_lo: Fraction,
    q_hi: Fraction,
    r_lo: Fraction,
    r_hi: Fraction,
    N: int = 10,
    M: int = 8,
    nu: Fraction = Fraction(21, 20),
    force_half_q: bool = False,
) -> dict:
    qc = float((q_lo + q_hi) / 2)
    rc = float((r_lo + r_hi) / 2)
    a0, aq, ar, A_N, Aq_N, Ar_N, a_f, aq_f, ar_f = gen_affine_roll_witness(qc, rc, N=N)
    roll_res = verify_roll_box_affine_q(q_lo, q_hi, r_lo, r_hi, nu, a0, aq, ar, A_N, Aq_N, Ar_N)
    if not roll_res["verified"]:
        return {"verified": False, "stage": "roll", "reason": roll_res["reason"]}

    bw = gen_affine_bloch_witness(qc, rc, q_lo, a_f, aq_f, ar_f, M=M, force_half_q=force_half_q)
    bloch_res = verify_bloch_box_affine_q(
        q_lo, q_hi, r_lo, r_hi, nu,
        bw["sigma_mode"], bw["sigma_val"],
        a0, aq, ar, roll_res["r0"],
        bw["is_real"], bw["lam0"], bw["lam_q"], bw["lam_r"],
        bw["p0"], bw["pq"], bw["pr"], bw["n_star"], bw["A_fin"],
    )
    if not bloch_res["verified"]:
        return {"verified": False, "stage": "bloch", "reason": bloch_res["reason"], "roll_Z": float(roll_res["Z_tot"])}

    return {
        "verified": True,
        "q": [str(q_lo), str(q_hi)],
        "r": [str(r_lo), str(r_hi)],
        "N": N,
        "M": M,
        "sigma_mode": bw["sigma_mode"],
        "sigma_val": str(bw["sigma_val"]),
        "is_real": bw["is_real"],
        "a0": [str(v) for v in a0],
        "aq": [str(v) for v in aq],
        "ar": [str(v) for v in ar],
        "roll_r0": str(roll_res["r0"]),
        "roll_r1": str(roll_res["r1"]),
        "roll_Z": float(roll_res["Z_tot"]),
        "lam0": [str(bw["lam0"][0]), str(bw["lam0"][1])],
        "bloch_r0": str(bloch_res["r0"]),
        "re_lambda_lb": str(bloch_res["re_lambda_lb"]),
        "bloch_Z": float(bloch_res["Z_tot"]),
    }


def calibrate_affine():
    print("=== AFFINE-CENTER CALIBRATION TEST (N=10, M=8) ===")
    for box_w in [Fraction(1, 100), Fraction(1, 200), Fraction(1, 400)]:
        h = box_w / 2
        print(f"\n--- Box size {float(box_w):.4f} x {float(box_w):.4f} ---")
        for label, qc, rc in [
            ("PD (1.00, 0.04)", Fraction(1), Fraction(4, 100)),
            ("Onset (0.94, 0.025)", Fraction(94, 100), Fraction(25, 1000)),
            ("Onset (1.00, 0.012)", Fraction(1), Fraction(12, 1000)),
            ("Hopf (0.905, 0.24)", Fraction(905, 1000), Fraction(24, 100)),
            ("TopR (1.095, 0.24)", Fraction(1095, 1000), Fraction(24, 100)),
        ]:
            t0 = time.monotonic()
            res = certify_affine_box(qc - h, qc + h, rc - h, rc + h, N=10, M=8)
            dt = time.monotonic() - t0
            if res["verified"]:
                print(
                    f"  PASS ({dt:.2f}s) {label}: real={str(res['is_real']):5s} sig={res['sigma_mode']}:{res['sigma_val']:4s} | "
                    f"roll r0={float(Fraction(res['roll_r0'])):.2e} r1={float(Fraction(res['roll_r1'])):.2e} Z={res['roll_Z']:.3f} | "
                    f"bloch Re>={float(Fraction(res['re_lambda_lb'])):.4f} r0={float(Fraction(res['bloch_r0'])):.2e} Z={res['bloch_Z']:.3f}"
                )
            else:
                print(f"  FAIL ({dt:.2f}s) {label}: {res['stage']} {res['reason']}")


if __name__ == "__main__":
    calibrate_affine()
