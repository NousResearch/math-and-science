"""Generate clean two-panel journal-grade Page-1 hero figure (figures/hero_primal_dual.pdf)."""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures" / "hero_primal_dual.pdf"
OUT.parent.mkdir(parents=True, exist_ok=True)

NAVY = "#204a87"
DEEP_NAVY = "#102a52"
ORANGE = "#c85a17"
PURPLE = "#6b5b95"
GREEN = "#1b7837"
GREY = "#7f8c8d"
LIGHT_FILL = "#cfe2f3"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.8,
    "axes.labelsize": 9.2,
    "axes.titlesize": 9.4,
    "legend.fontsize": 7.3,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.8,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), gridspec_kw={"width_ratios": [1.08, 1.0]})

# ------------------------------------------------------------------
# Panel (a): Certified Primal-Dual Intervals across 11 benchmarks
# ------------------------------------------------------------------
labels = [
    "mod5_4", "tof_4\n(H-gad)", "GF(2^2)", "GF(2^3)",
    "GF(2^4)", "GF(2^5)", "GF(2^6)", "ham15-low\n(H-gad)",
    "ham15_hi_b8", "qcla_m7_b2", "qcla_add10\n(H-gad)"
]
L_iso = [7, 19, 13, 19, 25, 31, 37, 71, 87, 90, 101]
L_prv = [7, 19, 16, 21, 30, 36, 44, 71, 87, 90, 101]
U_prv = [7, 19, 17, 29, 39, 59, 77, 73, 95, 100, 107]
U_atq = [7, 19, 17, 29, 39, 59, 77, 73, 100, 104, 107]

x = np.arange(len(labels))
for i in range(len(x)):
    if L_prv[i] == U_prv[i]:
        ax1.scatter([x[i]], [U_prv[i]], color=GREEN, s=56, zorder=6, marker="D",
                    label="Exact optimum (gap = 0)" if i == 0 else None)
    else:
        ax1.plot([x[i], x[i]], [L_prv[i], U_prv[i]], color=NAVY, lw=4.0, alpha=0.88, zorder=3,
                 label=r"Certified interval $[L_{\mathrm{proved}}, U_{\mathrm{best}}]$" if i == 2 else None)
        ax1.scatter([x[i]], [L_prv[i]], color=DEEP_NAVY, s=30, zorder=5, marker="^",
                    label=r"Lean 4 dual bound $L_{\mathrm{proved}}$" if i == 2 else None)
        ax1.scatter([x[i]], [U_prv[i]], color=ORANGE, s=30, zorder=5, marker="v",
                    label=r"Primal upper bound $U_{\mathrm{best}}$" if i == 2 else None)
    if L_prv[i] > L_iso[i]:
        ax1.plot([x[i], x[i]], [L_iso[i], L_prv[i]], color=PURPLE, lw=2.0, ls=":", zorder=2,
                 label=r"Beyond-isotropy gain over $2\rho+1$" if i == 2 else None)
        ax1.scatter([x[i]], [L_iso[i]], color=PURPLE, s=18, zorder=4, marker="o", alpha=0.75)
    if U_atq[i] > U_prv[i]:
        ax1.scatter([x[i]], [U_atq[i]], color=GREY, s=32, zorder=4, marker="x",
                    label="Prior ATQ baseline (exceeded)" if i == 8 else None)

ax1.set_xticks(x)
ax1.set_xticklabels(labels, rotation=32, ha="right", fontsize=7.2)
ax1.set_ylabel("Phase-Polynomial $T$-Count")
ax1.set_title("(a) Certified Primal–Dual Intervals (11 Benchmarks)")
ax1.grid(axis="y", linestyle="--", alpha=0.32)
ax1.set_ylim(0, 118)
ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.9)

# ------------------------------------------------------------------
# Panel (b): Parametric GF(2^k) Beyond-Isotropy Scaling (k = 2..16)
# ------------------------------------------------------------------
ks = np.arange(2, 17)
iso_y = 6 * ks + 1
univ_y = np.where(ks >= 16, 7 * ks + 1, 7 * ks)
res1_y = np.array([16, 21, 30, 35, 44, 50, 59, 65, 74, 79, 88, 94, 103, 109, 118])
k_lean = np.array([2, 3, 4, 5, 6])
y_lean = np.array([16, 21, 30, 36, 44])
k_atq = np.array([2, 3, 4, 5, 6, 7, 8, 9, 10])
y_atq = np.array([17, 29, 39, 59, 77, 104, 123, 161, 196])
k_ours = np.array([2, 3, 4, 5, 6, 7, 8, 9, 10])
y_ours = np.array([17, 29, 39, 59, 77, 103, 123, 139, 169])

ax2.plot(ks, iso_y, "--", color=GREY, lw=1.6, label=r"Isotropy floor $6k+1$")
ax2.plot(ks, univ_y, "-", color=NAVY, lw=2.1, label=r"Lean 4 universal: $7k$, $7k+1$ ($k\geq 16$)")
ax2.plot(ks, res1_y, ":", color=PURPLE, lw=1.6, label=r"1-step residual ($\mathrm{Res}_1$)")
ax2.scatter(k_lean, y_lean, color=DEEP_NAVY, s=44, marker="^", zorder=6,
            label=r"Lean 4 ladder ($k=2..6$)")
ax2.plot(k_atq, y_atq, "-o", color="#a6a6a6", ms=3.8, lw=1.2, label="AlphaTensor-Quantum (2025)")
ax2.plot(k_ours, y_ours, "-s", color=ORANGE, ms=4.2, lw=1.8, label=r"Certified 0-ancilla primal ($2^9:139, 2^{10}:169$)")
ax2.fill_between(ks, iso_y, univ_y, color=LIGHT_FILL, alpha=0.55, label=r"Beyond-isotropy margin $\geq k-1$")

ax2.set_xlabel(r"Extension degree $k$ ($\mathrm{GF}(2^k)$ multiplier, $m=3k$)")
ax2.set_ylabel("Phase-Polynomial $T$-Count")
ax2.set_title(r"(b) Parametric Beyond-Isotropy Scaling on $\mathrm{GF}(2^k)$")
ax2.set_xticks(ks[::2])
ax2.set_xlim(1.5, 16.6)
ax2.set_ylim(0, 315)
ax2.grid(True, linestyle="--", alpha=0.30)
ax2.legend(loc="upper left", frameon=True, framealpha=0.96, edgecolor="#cccccc", fontsize=6.4, ncol=1)

fig.tight_layout(w_pad=1.6)
fig.savefig(OUT)
plt.close(fig)
print(f"[OK] Saved {OUT} ({OUT.stat().st_size} bytes)")
