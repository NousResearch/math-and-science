#!/usr/bin/env python3
"""
Independent finite verification of Challenge.lean's icosaAdj and reproducible
generator for hero_icosa_spectral.pdf.

Usage:
    uv run --with matplotlib --with numpy python3 make_hero.py
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Remove -O/-OO and unset PYTHONOPTIMIZE.")


import itertools
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def icosa_adj(a: int, b: int) -> bool:
    """Exact transcription of SpectralTuranIcosahedron.icosaAdj in Challenge.lean."""
    if a == b:
        return False
    u, v = (a, b) if a < b else (b, a)
    return (
        (u == 0 and 1 <= v <= 5)
        or (1 <= u <= 5 and 1 <= v <= 5 and (v - u == 1 or v - u == 4))
        or (6 <= u <= 10 and v == 11)
        or (6 <= u <= 10 and 6 <= v <= 10 and (v - u == 1 or v - u == 4))
        or (1 <= u <= 5 and 6 <= v <= 10 and (v == u + 5 or v == (u % 5) + 6))
    )


def verify_finite_facts() -> None:
    """Verify degree sequence, independence histogram, and all five templates."""
    verts = list(range(12))
    edges = [(u, v) for u, v in itertools.combinations(verts, 2) if icosa_adj(u, v)]
    degs = [sum(icosa_adj(u, v) for v in verts) for u in verts]
    assert len(edges) == 30, f"expected 30 edges, got {len(edges)}"
    assert all(d == 5 for d in degs), f"expected 5-regular, got {degs}"

    # Independence counts for sizes 0..4
    indep_counts = []
    for k in range(5):
        cnt = 0
        for sub in itertools.combinations(verts, k):
            if all(not icosa_adj(u, v) for u, v in itertools.combinations(sub, 2)):
                cnt += 1
        indep_counts.append(cnt)
    assert indep_counts == [1, 12, 36, 20, 0], f"unexpected counts: {indep_counts}"

    # (i) Four independent triples
    triples = [{0, 6, 8}, {1, 3, 10}, {2, 4, 11}, {5, 7, 9}]
    assert set().union(*triples) == set(verts)
    for t in triples:
        assert all(not icosa_adj(u, v) for u, v in itertools.combinations(t, 2))

    # (ii) Path-join obstruction: complement of {0,6,8} U {1,3,10} induces P_6 (2,7,11,9,4,5)
    path = [2, 7, 11, 9, 4, 5]
    assert set(path) == set(verts) - ({0, 6, 8} | {1, 3, 10})
    path_edges = {tuple(sorted((path[i], path[i + 1]))) for i in range(5)}
    induced = {(u, v) for u, v in itertools.combinations(sorted(path), 2) if icosa_adj(u, v)}
    assert induced == path_edges

    # (iii) Independent-head 3-class template
    A, B, C = {0, 5, 6, 8, 9}, {1, 3, 7, 10}, {2, 4, 11}
    assert A | B | C == set(verts) and len(A) + len(B) + len(C) == 12
    int_A = {(u, v) for u, v in itertools.combinations(sorted(A), 2) if icosa_adj(u, v)}
    int_B = {(u, v) for u, v in itertools.combinations(sorted(B), 2) if icosa_adj(u, v)}
    int_C = {(u, v) for u, v in itertools.combinations(sorted(C), 2) if icosa_adj(u, v)}
    assert int_A == {(0, 5), (5, 6), (8, 9)}
    assert int_B == {(1, 7)}
    assert int_C == set()
    heads = {5, 9, 7}
    assert all(not icosa_adj(u, v) for u, v in itertools.combinations(heads, 2))

    # (iv) One-edge-per-class template
    P1, P2, P3 = {0, 1, 8, 10}, {2, 4, 6, 9}, {3, 5, 7, 11}
    assert {(u, v) for u, v in itertools.combinations(sorted(P1), 2) if icosa_adj(u, v)} == {(0, 1)}
    assert {(u, v) for u, v in itertools.combinations(sorted(P2), 2) if icosa_adj(u, v)} == {(4, 9)}
    assert {(u, v) for u, v in itertools.combinations(sorted(P3), 2) if icosa_adj(u, v)} == {(7, 11)}

    # (v) Rooted repair templates
    # Nonadjacent roots {0, 6}
    assert not icosa_adj(0, 6)
    R1 = [{2, 5, 9, 11}, {1, 4, 8}, {3, 7, 10}]
    int_R1 = set().union(*[
        {(u, v) for u, v in itertools.combinations(sorted(part), 2) if icosa_adj(u, v)}
        for part in R1
    ])
    assert int_R1 == {(9, 11)}
    root_ep1 = {(r, e) for r in (0, 6) for e in (9, 11) if icosa_adj(r, e)}
    assert root_ep1 == {(6, 11)}

    # Adjacent roots {0, 1}
    assert icosa_adj(0, 1)
    R2 = [{2, 5, 9, 11}, {3, 7, 10}, {4, 6, 8}]
    int_R2 = set().union(*[
        {(u, v) for u, v in itertools.combinations(sorted(part), 2) if icosa_adj(u, v)}
        for part in R2
    ])
    assert int_R2 == {(9, 11)}
    root_ep2 = {(r, e) for r in (0, 1) for e in (9, 11) if icosa_adj(r, e)}
    assert root_ep2 == set()

    print("Finite verification PASSED:")
    print(f"  |V|=12, |E|={len(edges)}, 5-regular, independence histogram={indep_counts}")
    print("  All five embedding certificates verified against icosaAdj.")


def exact_lambda1_jn(n: int) -> float:
    """Exact largest eigenvalue of J_n = K_2 v T(n-2, 3) via secular equation."""
    m = n - 2
    q, rem = divmod(m, 3)
    parts = [1, 1] + [q + (1 if i < rem else 0) for i in range(3)]

    def phi(t: float) -> float:
        return sum(a / (t + a) for a in parts)

    lo, hi = 2.0 * n / 3.0 - 2.0, float(n)
    lo = max(lo, 1e-6)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if phi(mid) > 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def trial_bound_surplus(n: int) -> float:
    """Analytic trial lower bound (2.1) minus (2/3)n: 5/3 - (9+r)/(n+5/2)."""
    m = n - 2
    q, rem = divmod(m, 3)
    a = [q + (1 if i < rem else 0) for i in range(3)]
    r = sum(ai * ai for ai in a) - (m * m) / 3.0
    return 5.0 / 3.0 - (9.0 + r) / (n + 2.5)


def icosa_3d_coords() -> np.ndarray:
    """3D coordinates of regular icosahedron matching icosaAdj exactly."""
    coords = np.zeros((12, 3), dtype=float)
    s5 = math.sqrt(5.0)
    z_ring = 1.0 / s5
    r_ring = 2.0 / s5
    coords[0] = [0.0, 0.0, 1.0]
    coords[11] = [0.0, 0.0, -1.0]
    for u in range(1, 6):
        ang = 2.0 * math.pi * (u - 1) / 5.0
        coords[u] = [r_ring * math.cos(ang), r_ring * math.sin(ang), z_ring]
    for v in range(6, 11):
        ang = (2.0 * math.pi * (v - 6) - math.pi) / 5.0
        coords[v] = [r_ring * math.cos(ang), r_ring * math.sin(ang), -z_ring]

    # Sanity check: nearest neighbors on S^2 match icosaAdj
    for i in range(12):
        for j in range(i + 1, 12):
            dist = np.linalg.norm(coords[i] - coords[j])
            expected_adj = dist < 1.2
            assert expected_adj == icosa_adj(i, j), f"geometry mismatch on ({i},{j})"
    return coords


def make_figure(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig = plt.figure(figsize=(9.2, 3.65))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.38], wspace=0.26)
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])

    # --- Panel (a): I^12 in 4 independent triples ---
    pts3 = icosa_3d_coords()
    # Apply a clean 3D rotation for maximum visual clarity and no node overlap
    def rot_x(a: float) -> np.ndarray:
        c, s = math.cos(a), math.sin(a)
        return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])

    def rot_y(a: float) -> np.ndarray:
        c, s = math.cos(a), math.sin(a)
        return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])

    def rot_z(a: float) -> np.ndarray:
        c, s = math.cos(a), math.sin(a)
        return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])

    R = rot_z(0.28) @ rot_x(1.14) @ rot_y(-0.36)
    rot_pts = pts3 @ R.T
    # Perspective projection
    cam = 4.2
    scale = cam / (cam - rot_pts[:, 2])
    xy = np.column_stack([rot_pts[:, 0] * scale, rot_pts[:, 1] * scale])
    z_depth = rot_pts[:, 2]

    # Colors for the 4 independent triples
    triple_colors = {
        0: "#204A87", 6: "#204A87", 8: "#204A87",   # navy
        1: "#2A7F62", 3: "#2A7F62", 10: "#2A7F62",  # teal
        2: "#B53D3D", 4: "#B53D3D", 11: "#B53D3D",  # brick red
        5: "#C4841D", 7: "#C4841D", 9: "#C4841D",   # ochre
    }

    # Draw edges back-to-front
    edges = [(u, v) for u in range(12) for v in range(u + 1, 12) if icosa_adj(u, v)]
    edges.sort(key=lambda e: 0.5 * (z_depth[e[0]] + z_depth[e[1]]))
    for u, v in edges:
        z_mid = 0.5 * (z_depth[u] + z_depth[v])
        if z_mid < -0.15:
            ax1.plot(
                [xy[u, 0], xy[v, 0]], [xy[u, 1], xy[v, 1]],
                color="#B8C0CC", lw=0.85, ls="--", zorder=1
            )
        else:
            alpha = 0.55 + 0.35 * max(0.0, min(1.0, (z_mid + 0.15) / 1.15))
            ax1.plot(
                [xy[u, 0], xy[v, 0]], [xy[u, 1], xy[v, 1]],
                color="#4A5568", lw=1.1, alpha=alpha, zorder=2
            )

    # Draw vertices back-to-front
    order = np.argsort(z_depth)
    for v in order:
        ax1.scatter(
            xy[v, 0], xy[v, 1],
            s=175, color=triple_colors[v], edgecolor="white", linewidth=1.1, zorder=4
        )
        ax1.text(
            xy[v, 0], xy[v, 1], str(v),
            color="white", fontsize=7.6, fontweight="bold",
            ha="center", va="center", zorder=5
        )

    ax1.set_aspect("equal")
    pad = 0.24
    ax1.set_xlim(xy[:, 0].min() - pad, xy[:, 0].max() + pad)
    ax1.set_ylim(xy[:, 1].min() - pad - 0.10, xy[:, 1].max() + pad)
    ax1.axis("off")
    ax1.set_title(
        r"$\mathbf{(a)}$ $I^{12}$ in 4 Independent Triples ($\alpha = 3$)",
        fontsize=9.5, pad=8
    )
    ax1.text(
        0.5, -0.02,
        r"Independent triples: $\{0,6,8\},\ \{1,3,10\},\ \{2,4,11\},\ \{5,7,9\}$",
        transform=ax1.transAxes, ha="center", va="top", fontsize=7.6, color="#374151"
    )

    # --- Panel (b): Spectral Surplus & Second-Moment Threshold ---
    ns = np.arange(14, 121)
    exact_surplus = np.array([exact_lambda1_jn(int(n)) - 2.0 * n / 3.0 for n in ns])
    trial_surplus = np.array([trial_bound_surplus(int(n)) for n in ns])

    # Subtle shaded region between 3/2 and 5/3
    ax2.axhspan(1.5, 5.0 / 3.0, color="#EEF2F8", alpha=0.75, zorder=0)

    # Horizontal asymptotic reference lines
    ax2.axhline(5.0 / 3.0, color="#334155", lw=1.05, ls=":", zorder=1)
    ax2.axhline(1.5, color="#B87314", lw=1.25, ls=":", zorder=2,
                label=r"Asymptotic bound (5.1) at $\sum u_v^2 \to 1$ ($3/2$)")
    ax2.axhline(4.0 / 3.0, color="#B53D3D", lw=1.25, ls="-.", zorder=2,
                label=r"Asymptotic bound (5.1) at $\sum u_v^2 \to 0$ ($4/3$)")

    # Main curves
    ax2.plot(ns, exact_surplus, color="#204A87", lw=2.0, zorder=4,
             label=r"Exact $\lambda_1(J_n) - \frac{2}{3}n$ (secular root)")
    ax2.plot(ns, trial_surplus, color="#2A7F62", lw=1.35, ls="--", zorder=3,
             label=r"Trial bound $\frac{5}{3} - \frac{9+r}{n+5/2}$ (Lemma 2.2)")

    # Direct label on the 5/3 limiting surplus line
    ax2.text(
        119.0, 5.0 / 3.0 + 0.015,
        r"Limiting surplus $5/3$",
        ha="right", va="bottom", fontsize=7.9, color="#334155", style="italic"
    )

    # Accurate asymptotic callout (placed cleanly above the curve in the left half)
    ax2.text(
        17.5, 1.595,
        r"Limit $5/3$ forces $\mathrm{lim\,inf}\ \sum_v u_v^2 \geq 2$" + "\n" + r"(then two almost-universal hubs)",
        fontsize=7.7, color="#1E3A5F", ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="white", edgecolor="#CBD5E1", alpha=0.95, lw=0.7),
        zorder=5
    )

    ax2.set_xlim(14, 120)
    ax2.set_ylim(0.95, 1.75)
    ax2.set_xlabel(r"Graph order $n$", fontsize=8.8)
    ax2.set_ylabel(r"Spectral surplus $\lambda_1(J_n) - \frac{2}{3}n$", fontsize=8.8)
    ax2.tick_params(labelsize=8.0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(axis="y", color="#E5E7EB", lw=0.6, zorder=0)

    ax2.set_title(
        r"$\mathbf{(b)}$ Spectral Surplus and Second-Moment Threshold",
        fontsize=9.5, pad=8
    )

    # Clean, legible legend in lower right
    handles, labels = ax2.get_legend_handles_labels()
    # Reorder: Exact, Trial, Bound at 1, Bound at 0
    order_leg = [2, 3, 0, 1]
    ax2.legend(
        [handles[i] for i in order_leg],
        [labels[i] for i in order_leg],
        loc="lower right",
        fontsize=7.6,
        frameon=True,
        facecolor="white",
        edgecolor="#CBD5E1",
        framealpha=0.96,
        handlelength=2.1,
        labelspacing=0.35,
        borderpad=0.45,
    )

    fig.subplots_adjust(left=0.02, right=0.985, top=0.89, bottom=0.14)
    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)
    print(f"Wrote {out_path}")
    print(f"  n=14:  exact={exact_surplus[0]:.6f}, trial={trial_surplus[0]:.6f}")
    print(f"  n=120: exact={exact_surplus[-1]:.6f}, trial={trial_surplus[-1]:.6f}")


if __name__ == "__main__":
    verify_finite_facts()
    make_figure(Path(__file__).resolve().parent / "hero_icosa_spectral.pdf")
