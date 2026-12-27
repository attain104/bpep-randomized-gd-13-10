#!/usr/bin/env python3
"""
Generate publication-grade vector PDF figures for `paper/main.tex` directly from
the Google Colab end-to-end benchmark output `scripts/benchmark_results.json`.
"""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

ROOT = Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "scripts" / "benchmark_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel (a): Gain over Silver exponent (Delta p = p - s)
    s_silver = math.log2(1.0 + math.sqrt(2.0))
    labels = [
        "Silver Stepsize\n(AP25, det. limit)",
        "Divilkovskiy (2026)\n51/40 = 1.275",
        "Swap-Sym (ours)\n32/25 = 1.280\n(det. T, 6 sq.)",
        "4-Block Comb (ours)\n129/100 = 1.290\n(4 sq.)",
        "8-Block Comb (ours)\n13/10 = 1.300\n(10 sq.)",
    ]
    ps = [s_silver, 51/40, 32/25, 129/100, 13/10]
    deltas = [(p - s_silver) * 1000.0 for p in ps]  # in units of 10^-3
    colors = ["#8a94a6", "#4c78a8", "#2ca02c", "#f58518", "#d62728"]

    y_pos = np.arange(len(labels))
    bars = ax1.barh(y_pos, deltas, color=colors, height=0.58, edgecolor="#222222", linewidth=0.6)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=8.3)
    ax1.invert_yaxis()
    ax1.set_xlabel(r"Certified Exponent Gain over Silver: $10^3(p - \log_2(1+\sqrt{2}))$")
    ax1.set_title("(a) Certified Break-Silver Gain (Exact Rational + Lean 4)", pad=8)
    ax1.set_xlim(0, 36.5)
    ax1.grid(axis="x", linestyle="--", alpha=0.35)

    gain_base = 51/40 - s_silver
    for i, (bar, d, p) in enumerate(zip(bars, deltas, ps)):
        if i == 0:
            ax1.text(0.6, bar.get_y() + bar.get_height()/2, f"s = {s_silver:.6f} (baseline)", va="center", fontsize=8, color="#333333")
        else:
            mult = (p - s_silver) / gain_base
            ax1.text(d + 0.6, bar.get_y() + bar.get_height()/2, f"+{d:.2f}  ({mult:.2f}x)", va="center", fontweight="bold" if i >= 2 else "normal", fontsize=8.2, color="#111111")

    # Panel (b): Schematic of Cross-Branch Ghost-Coupled Trees (4-Block Comb vs 5-Block Swap-Sym)
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 7.6)
    ax2.axis("off")
    ax2.set_title("(b) Cross-Branch Coupled Tree Topologies", pad=8)

    def draw_node(ax, x, y, txt, fc, ec="#222222", w=1.45, h=0.72):
        box = FancyBboxPatch((x - w/2, y - h/2), w, h, boxstyle="round,pad=0.06,rounding_size=0.14",
                             facecolor=fc, edgecolor=ec, linewidth=0.9)
        ax.add_patch(box)
        ax.text(x, y, txt, ha="center", va="center", fontsize=7.6, fontweight="bold")

    # Top half: 4-Block Comb (p=129/100)
    ax2.text(0.10, 7.22, "4-Block Comb (p = 129/100, 4 weighted sq.)", fontsize=8.4, fontweight="bold", color="#b85b00")
    draw_node(ax2, 1.25, 5.55, "B0\n0.3537", "#e8eef7")
    draw_node(ax2, 5.25, 6.32, "Leaf 1\n0.4668", "#ffe4c4")
    draw_node(ax2, 4.65, 4.72, "B2\n0.0787", "#e8eef7")
    draw_node(ax2, 8.45, 4.72, "Leaf 3\n0.3160", "#ffe4c4")
    ax2.annotate("", xy=(4.46, 6.24), xytext=(2.02, 5.72), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.text(2.95, 6.30, "w = 0.784", fontsize=7.2, color="#444", ha="center")
    ax2.annotate("", xy=(3.86, 4.78), xytext=(2.02, 5.36), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.text(2.45, 4.62, "w = 0.216", fontsize=7.2, color="#444", ha="center")
    ax2.annotate("", xy=(7.66, 4.72), xytext=(5.44, 4.72), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    # Ghost cross-branch interpolation arrow (between leaves, I_block couples Leaf 1 <-> Leaf 3)
    ax2.annotate("", xy=(8.05, 5.15), xytext=(6.02, 6.18),
                 arrowprops=dict(arrowstyle="<->", lw=1.1, ls="--", color="#d62728"))
    ax2.text(7.72, 6.15, "ghost-branch\nI_block", fontsize=7.0, color="#d62728", ha="center")

    # Bottom half: 5-Block Swap-Sym (p=32/25, deterministic T!)
    ax2.text(0.10, 3.62, "5-Block Swap-Sym (p = 32/25, exact det. T)", fontsize=8.4, fontweight="bold", color="#1b7a1b")
    draw_node(ax2, 1.25, 1.95, "B0\n0.3936", "#e8eef7")
    draw_node(ax2, 4.45, 2.75, "B1 (m1)\n0.1095", "#dff5df", w=1.42)
    draw_node(ax2, 8.65, 2.75, "Leaf 2 (m2)\n0.2508", "#c2ecc2", w=1.55)
    draw_node(ax2, 4.45, 1.15, "B3 (m2)\n0.2508", "#c2ecc2", w=1.42)
    draw_node(ax2, 8.65, 1.15, "Leaf 4 (m1)\n0.1095", "#dff5df", w=1.55)
    ax2.annotate("", xy=(3.70, 2.65), xytext=(2.02, 2.12), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.annotate("", xy=(7.82, 2.75), xytext=(5.20, 2.75), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.annotate("", xy=(3.70, 1.25), xytext=(2.02, 1.78), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.annotate("", xy=(7.82, 1.15), xytext=(5.20, 1.15), arrowprops=dict(arrowstyle="->", lw=1.1, color="#333"))
    ax2.annotate("", xy=(4.45, 1.56), xytext=(4.45, 2.34), arrowprops=dict(arrowstyle="<->", lw=1.1, ls="--", color="#d62728"))
    ax2.annotate("", xy=(8.65, 1.56), xytext=(8.65, 2.34), arrowprops=dict(arrowstyle="<->", lw=1.1, ls="--", color="#d62728"))
    ax2.text(6.55, 1.95, "Same multiset\n{m0, m1, m2}\n=> det. N(M)", fontsize=6.6, color="#1b7a1b", ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.20", facecolor="#f4fbf4", edgecolor="#88c988", lw=0.7))

    fig.tight_layout()
    out = FIG_DIR / "fig1_trees_and_exponents.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6))

    # Panel (a): Normalized observation count N(M) / M^(1/s) vs Mass M (shows downward slope beating Silver!)
    s_silver = math.log2(1.0 + math.sqrt(2.0))
    inv = DATA["part1_invariants"]
    style_map = {
        "5block_swapsym_32_25": ("Swap-Sym 32/25 (std=0!)", "#2ca02c", "o", "-"),
        "4block_129_100": ("4-Block Comb 129/100", "#f58518", "s", "-"),
        "8block_13_10": ("8-Block Comb 13/10", "#d62728", "^", "-"),
    }
    for key, (lab, col, mk, ls) in style_map.items():
        rows = inv[key]
        Ms = np.array([r["M"] for r in rows], dtype=float)
        Ns = np.array([r["mean_N"] for r in rows], dtype=float)
        # Normalize to M=1000 so asymptotic slopes relative to Silver M^(1/s) are crystal-clear!
        rel = Ns / (Ms ** (1.0 / s_silver))
        rel_norm = rel / rel[3]  # index 3 is M=1000
        ax1.plot(Ms[2:], rel_norm[2:], marker=mk, color=col, linestyle=ls, linewidth=1.6, markersize=5, label=lab)

    Ms_ref = np.array([200.0, 1000.0, 5000.0, 25000.0, 100000.0])
    ax1.axhline(1.0, color="#555555", linestyle="--", linewidth=1.1, label=r"Silver slope $M^{1/s}$ (flat ref)")
    ax1.set_xscale("log")
    ax1.set_xlabel(r"Block Mass $M$ (up to $10^5$, $N \approx 12{,}800$ observations)")
    ax1.set_ylabel(r"Relative Work $[N(M)/M^{1/s}]$ (norm. at $M=10^3$)")
    ax1.set_title(r"(a) Empirical Work Scaling vs. Silver $M^{1/s}$", pad=8)
    ax1.grid(True, which="both", linestyle=":", alpha=0.35)
    ax1.legend(frameon=False, loc="lower left")

    # Panel (b): Fixed-budget worst-case 1D kink error + theoretical UBs
    brows = DATA["part2_benchmarks"]
    Ts = np.array([r["T"] for r in brows], dtype=float)
    ax2.loglog(Ts, [r["const_gd"]["kink_worst"] for r in brows], "k--", lw=1.1, alpha=0.7, label=r"Const. GD ($h=1$)")
    ax2.loglog(Ts, [r["silver"]["kink_worst"] for r in brows], color="#4c78a8", marker="d", ms=4, lw=1.3, label="Silver (terminal block)")
    ax2.loglog(Ts, [r["5block_swapsym_32_25"]["kink_worst"] for r in brows], color="#2ca02c", marker="o", ms=4.5, lw=1.5, label="Swap-Sym 32/25 (emp.)")
    ax2.loglog(Ts, [r["5block_swapsym_32_25"]["theo_ub"] for r in brows], color="#2ca02c", ls=":", lw=1.2, label="Swap-Sym 32/25 (Thm. UB)")
    ax2.loglog(Ts, [r["8block_13_10"]["kink_worst"] for r in brows], color="#d62728", marker="^", ms=4.5, lw=1.5, label="8-Block 13/10 (emp.)")
    ax2.loglog(Ts, [r["8block_13_10"]["theo_ub"] for r in brows], color="#d62728", ls=":", lw=1.2, label="8-Block 13/10 (Thm. UB)")

    ax2.set_xlabel(r"Iteration Budget $T$")
    ax2.set_ylabel("Max Empirical Gap\n(45 1D Huber Thresholds)")
    ax2.set_title("(b) End-to-End Fixed-Budget Real Convex Runs", pad=8)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35)
    ax2.legend(frameon=False, loc="lower left", fontsize=7.4)

    fig.tight_layout()
    out = FIG_DIR / "fig2_empirical_scaling.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
