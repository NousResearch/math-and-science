"""Regenerate the manuscript's normalized degree-2 Laplacian spectrum figure."""

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main():
    # For theta in [0, pi/3], these triples have trace zero and q2 = 1.
    # Their determinants run from 2/(3 sqrt(3)) to -2/(3 sqrt(3)).
    angles = [(math.pi / 3) * step / 400 for step in range(401)]
    jordan_eigenvalues = [
        [(2 / math.sqrt(3)) * math.cos(theta + 2 * math.pi * slot / 3)
         for theta in angles]
        for slot in range(3)
    ]
    determinants = [math.prod(triple) for triple in zip(*jordan_eigenvalues)]

    with plt.rc_context({"font.family": "serif", "mathtext.fontset": "cm"}):
        fig, ax = plt.subplots(figsize=(8.6, 3.85))
        fig.subplots_adjust(left=0.085, right=0.98, top=0.89, bottom=0.16)

        ax.axhspan(
            3 / 8, 7 / 8, color="#eaf1fa", alpha=0.75,
            label=r"Lean-certified Rayleigh band $[3/8, 7/8]$",
        )
        for index, bound in enumerate((3 / 8, 7 / 8)):
            ax.axhline(
                bound, color="#30363b", linewidth=1, linestyle="--",
                label=r"Constant branches $3/8, 7/8$" if index == 0 else None,
            )
        for slot, values in enumerate(jordan_eigenvalues):
            ax.plot(
                determinants, [3 / 4 - (9 / 32) * value**2 for value in values],
                color="#214d87", linewidth=1.55,
                label=r"$u_i=3/4-(9/32)\lambda_i^2$" if slot == 0 else None,
            )
            ax.plot(
                determinants, [7 / 12 + (7 / 32) * value**2 for value in values],
                color="#bd520c", linewidth=1.55,
                label=r"$v_i=7/12+(7/32)\lambda_i^2$" if slot == 0 else None,
            )

        # Determinants after normalizing (5,11,-16) and (2,-1,-1) to q2=1.
        crossing = 880 / 201**1.5
        endpoint = 2 / (3 * math.sqrt(3))
        for location in (-endpoint, endpoint):
            ax.axvline(location, color="#9aa0a6", linewidth=0.8)
        for location in (-crossing, crossing):
            ax.axvline(location, color="#a83e28", linestyle=":", linewidth=1)
        ax.axvline(0, color="#138184", linestyle=":", linewidth=1)

        ax.text(-endpoint + 0.008, 0.906, "Singular Spin(9) orbit (3 distinct)",
                ha="left", fontsize=8)
        ax.text(endpoint - 0.008, 0.906, "Singular Spin(9) orbit (3 distinct)",
                ha="right", fontsize=8)
        ax.text(-crossing + 0.009, 0.81, r"$(5,11,-16)$ orbit" + "\n(7 distinct)",
                ha="left", va="top", color="#a83e28", fontsize=8)
        ax.text(crossing - 0.009, 0.81, r"$-(5,11,-16)$ orbit" + "\n(7 distinct)",
                ha="right", va="top", color="#a83e28", fontsize=8)
        ax.text(0.005, 0.627, r"$\det(\xi)=0$ (6 distinct)",
                ha="left", color="#138184", fontsize=8)

        ax.set(
            xlim=(-0.41, 0.41), ylim=(0.275, 0.955),
            xlabel=r"Normalized determinant $\det(\xi)/\Vert\xi\Vert^3$ on $S^{25}/F_4$",
            ylabel=r"Positive eigenvalues of $L_2(\xi)/\Vert\xi\Vert^2$",
            title=r"Degree-2 Laplacian spectrum of $L_2(\xi)=d_2(\xi)^\dagger d_2(\xi)$ on $Q_2$",
        )
        ax.grid(color="#dae1e8", linewidth=0.5, alpha=0.6)
        ax.set_axisbelow(True)
        ax.spines[["top", "right"]].set_visible(False)
        ax.legend(loc="lower center", ncols=2, fontsize=8, columnspacing=1.4)
        output = Path(__file__).with_name("hero_f4_spectrum.pdf")
        fig.savefig(output, metadata={"CreationDate": None})
        plt.close(fig)


if __name__ == "__main__":
    main()
