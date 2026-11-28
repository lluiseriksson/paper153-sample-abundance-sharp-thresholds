"""Generate 3 publication-grade 300-DPI figures for Paper 153."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    """Fig 1: Sub-threshold reading scaling & mask-adaptive bootstrap barrier (Theorem 1)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    log10_n = np.linspace(4.0, 20.0, 300)
    ln_n = log10_n * math.log(10.0)
    ln_ln_n = np.log(ln_n)
    ln_ln_ln_n = np.log(ln_ln_n)
    factor_k3 = ln_ln_ln_n / ln_ln_n
    factor_k4 = np.power(factor_k3, 1.0 / 3.0)

    # Normalized ratios Q(n, k) / (n / (log n)^{1/(k-2)}) = o(1) vs Ref. [1] O(1) baseline
    ax1.axhline(1.0, color="#555555", linestyle="--", linewidth=1.6, label=r"Ref. [1] baseline: $O\!\left(n / (\log n)^{1/(k-2)}\right)$")
    ax1.plot(log10_n, factor_k3, color="#0B5394", linewidth=2.2, label=r"Theorem 1 ($k=3$): $\frac{\log\log\log n}{\log\log n}$")
    ax1.plot(log10_n, factor_k4, color="#B45309", linewidth=2.2, label=r"Theorem 1 ($k=4$): $\left(\frac{\log\log\log n}{\log\log n}\right)^{1/3}$")
    ax1.fill_between(log10_n, factor_k3, 1.0, color="#0B5394", alpha=0.08)
    ax1.set_title(r"(a) Sub-Threshold Query Saving Relative to $(\log n)^{-1/(k-2)}$")
    ax1.set_xlabel(r"$\log_{10} n$")
    ax1.set_ylabel(r"Normalized Reading Ratio $Q(n,k) / [n(\log n)^{-1/(k-2)}]$")
    ax1.set_ylim(0.0, 1.15)
    ax1.set_xlim(4.0, 20.0)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="center right", frameon=True, framealpha=0.92)

    # Panel (b): Mask-adaptive bootstrap union-bound log10 base vs Phi / r
    ratio_phi_r = np.linspace(1.5, 8.0, 300)
    r_val = 14
    e_val = math.e
    d_root = 10.0
    for k, col, ls in [(3, "#0B5394", "-"), (4, "#B45309", "-."), (5, "#15803D", ":")]:
        step = (4.0 * (e_val ** 2) / (k ** (k - 1))) * ((1.0 / ratio_phi_r) ** (k - 2))
        log10_bound = np.log10(k * e_val * d_root * (ratio_phi_r * r_val)) + (r_val - 1) * np.log10(step)
        ax2.plot(ratio_phi_r, log10_bound, color=col, linestyle=ls, linewidth=2.2, label=rf"$k={k}$ ($r={r_val}$)")

    ax2.axhline(0.0, color="#991B1B", linestyle="--", linewidth=1.4, label=r"Barrier threshold ($\log_{10} = 0$)")
    ax2.set_title(r"(b) Mask-Adaptive Bootstrap Barrier (Theorem 1(2))")
    ax2.set_xlabel(r"Sparsity Factor Ratio $\Phi / r$")
    ax2.set_ylabel(r"$\log_{10}$ Union-Bound Base per Seed")
    ax2.set_xlim(1.5, 8.0)
    ax2.set_ylim(-30.0, 6.0)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig1_subthreshold_bootstrap_scaling.png", bbox_inches="tight")
    plt.close(fig)


def _c3_fc(mu: float, rho: float, j_max: int = 800) -> float:
    if mu >= 0.9999 and rho >= 0.9999:
        return 9.0 / 32.0
    r = (mu * rho) ** 2
    u0 = rho ** 2

    def s_func(t: float) -> float:
        return (1.0 - math.sqrt(max(0.0, 1.0 - t))) / 2.0 - t / 4.0

    def m_mom(j: int) -> float:
        if j == 0:
            return 0.25
        val = (mu ** (-2 * j)) * s_func(r ** j)
        return val

    s01 = 0.0
    s11 = 0.0
    for j in range(j_max):
        mj = m_mom(j)
        mj1 = m_mom(j + 1)
        term01 = (2.0 - u0) * (u0 ** j) * mj - (u0 ** j) * mj1
        term11 = 0.5 * (2.0 * (mj ** 2) - 2.0 * mj * mj1)
        s01 += term01
        s11 += term11
        if j > 20 and abs(term01) < 1e-15 and abs(term11) < 1e-15:
            break
    return 3.0 * (0.25 * s01 + s11)


def make_fig2() -> None:
    """Fig 2: Noise-dependent finite-degree converse & Fuss-Catalan shift (Theorem 2)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): O(1/L) coefficient across balanced noise mu = rho in [0.05, 1.0]
    p_grid = np.concatenate([np.linspace(0.05, 0.96, 120), np.array([0.975, 0.99, 1.0])])
    ref_val = 9.0 / 32.0
    sharp_vals = []
    fc_vals = []
    for p in p_grid:
        c1 = 1.0 + (1.0 - p * p) ** 2
        c2 = 1.0 + (1.0 - p * p) ** 2
        sharp = c1 * (3.0 / 16.0) + c2 * (3.0 / 32.0)
        sharp_vals.append(sharp)
        fc_vals.append(_c3_fc(float(p), float(p), j_max=3000 if p > 0.9 else 400))

    ax1.axhline(ref_val, color="#555555", linestyle="--", linewidth=1.6, label=r"Ref. [1] noise-blind $9/32 \approx 0.2813$")
    ax1.axhline(2.0 * ref_val, color="#991B1B", linestyle=":", linewidth=1.4, label=r"Noisy $2\times$ ceiling $9/16 = 0.5625$")
    ax1.plot(p_grid, sharp_vals, color="#0B5394", linewidth=2.2, label=r"Sharp converse $c_{\mathrm{sharp}}(\mu,\rho)$")
    ax1.plot(p_grid, fc_vals, color="#B45309", linewidth=2.2, label=r"Fuss-Catalan shift $C_3^{\mathrm{FC}}(\mu,\rho)$")

    # Annotate 2 benchmark points cleanly
    for label, p_pt, dy in [("0.20", 0.20, 0.015), ("0.50", 0.50, 0.015)]:
        y_pt = _c3_fc(p_pt, p_pt)
        ax1.scatter([p_pt], [y_pt], color="#B45309", s=26, zorder=5)
        ax1.annotate(rf"$({label},{label})$: {y_pt:.3f}", xy=(p_pt, y_pt), xytext=(p_pt + 0.03, y_pt + dy),
                     fontsize=8.2, color="#78350F")

    ax1.set_title(r"(a) Exact $O(1/L)$ Threshold Shift vs. Noise ($\mu=\rho$)")
    ax1.set_xlabel(r"Channel Parameter $\mu = \rho$")
    ax1.set_ylabel(r"Second-Order $O(1/L)$ Coefficient ($k=3$)")
    ax1.set_xlim(0.05, 1.02)
    ax1.set_ylim(0.24, 0.60)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Benchmark channel bars (0.66, 0.80), (0.50, 0.50), (0.20, 0.20)
    labels = ["(0.66, 0.80)", "(0.50, 0.50)", "(0.20, 0.20)"]
    pairs = [(0.66, 0.80), (0.50, 0.50), (0.20, 0.20)]
    ref_bars = [ref_val] * 3
    sharp_bars = [
        (1 + (1 - rho ** 2) * (1 - mu ** 2)) * (3.0 / 16.0) + (1 + (1 - mu ** 2) ** 2) * (3.0 / 32.0)
        for mu, rho in pairs
    ]
    fc_bars = [_c3_fc(mu, rho) for mu, rho in pairs]

    x = np.arange(len(labels))
    w = 0.27
    b1 = ax2.bar(x - w, ref_bars, width=w, color="#6B7280", label="Ref. [1] (9/32)")
    b2 = ax2.bar(x, sharp_bars, width=w, color="#0B5394", label=r"Theorem 2(2) Converse")
    b3 = ax2.bar(x + w, fc_bars, width=w, color="#B45309", label=r"Theorem 2(3) $C_3^{\mathrm{FC}}$")

    for bars, y_off in ((b2, 0.008), (b3, 0.025)):
        for rect in bars:
            h = rect.get_height()
            pct = 100.0 * (h / ref_val - 1.0)
            ax2.text(rect.get_x() + rect.get_width() / 2.0, h + y_off, f"+{pct:.2f}%",
                     ha="center", va="bottom", fontsize=6.8, fontweight="bold")

    ax2.set_title(r"(b) Relative Gap Over Ref. [1] $9/32$ at Benchmark Channels")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_xlabel(r"Channel Pair $(\mu, \rho)$")
    ax2.set_ylabel(r"$O(1/L)$ Coefficient")
    ax2.set_ylim(0.0, 0.64)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig2_finite_degree_fuss_catalan_gaps.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Fig 3: Finite execution gate collapse (Theorem 3) & n=6 witness + critical phase (Theorem 4)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): Finite execution gate log(n_min) across rho with fixed mu=0.66, c=2.5
    rho_vals = np.linspace(0.45, 0.95, 120)
    mu = 0.66
    c = 2.5
    eps = 0.03
    ref_gate = [math.ceil(5.0 / ((mu * r) ** 4)) / (c / 4.0) for r in rho_vals]
    marginal_gate = [(0.75 + eps) / (3.0 * (r ** 2) * (mu ** 2) * c) for r in rho_vals]

    ax1.semilogy(rho_vals, ref_gate, color="#991B1B", linewidth=2.2, label=r"Ref. [1] Prop. 37 gate $\log n_{\min}$")
    ax1.semilogy(rho_vals, marginal_gate, color="#0B5394", linewidth=2.2, label=r"Theorem 3(3) marginal $p<1$ gate")
    ax1.scatter([0.80], [104.0], color="#991B1B", s=34, zorder=5)
    ax1.scatter([0.80], [36.04], color="#B45309", marker="s", s=40, zorder=6,
                label=r"Full non-deg. gate: poly ($\log n = 36.04$)")
    ax1.scatter([0.80], [22.18], color="#15803D", marker="^", s=44, zorder=6,
                label=r"Full non-deg. gate: greedy ($\log n = 22.18$)")
    ax1.scatter([0.80], [1625.0 / 4356.0], color="#0B5394", s=34, zorder=5)
    ax1.annotate(r"Ref. [1]: $\log n > 104$", xy=(0.80, 104.0), xytext=(0.50, 210.0),
                 arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.0), fontsize=8.0, color="#991B1B")
    ax1.annotate(r"Full gate ($2^{52}, 2^{32}$)", xy=(0.80, 29.0), xytext=(0.48, 8.0),
                 arrowprops=dict(arrowstyle="->", color="#B45309", lw=1.0), fontsize=8.0, color="#78350F")
    ax1.annotate(r"Marginal $p<1$: $0.373$ ($278.8\times$)", xy=(0.80, 1625.0 / 4356.0), xytext=(0.47, 1.3),
                 arrowprops=dict(arrowstyle="->", color="#0B5394", lw=1.0), fontsize=8.0, color="#0B5394")

    ax1.set_title(r"(a) Collapse of Finite Gates ($\mu=0.66, c=2.5$)")
    ax1.set_xlabel(r"Observation Fidelity $\rho$")
    ax1.set_ylabel(r"Threshold $\log n$ (log scale)")
    ax1.set_xlim(0.45, 0.95)
    ax1.set_ylim(0.15, 4500.0)
    ax1.grid(True, which="both", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", fontsize=7.5, frameon=True, framealpha=0.92)

    # Panel (b): Reciprocity curve Gamma_pres = 1/R_*(alpha) + n=6 witness point + separation phase
    alphas = np.linspace(0.21, 0.85, 400)
    gamma_curve = []
    for a in alphas:
        if abs(a - 0.5) < 0.004:
            gamma_curve.append(np.nan)
        else:
            r_star = max(1, int(math.floor(1.0 / a)))
            gamma_curve.append(1.0 / r_star)

    ax2.plot(alphas, gamma_curve, color="#0B5394", linewidth=2.2, label=r"Theorem 4(2): $\Gamma_{\mathrm{pres}} \to 1 / R_*(\alpha)$")
    ax2.scatter([0.50, 0.50], [0.50, 1.00], color=["#B45309", "#15803D"], s=52, zorder=6)
    ax2.annotate(r"$\alpha=1/2$: $P_1 \geq 1$ ($\Gamma=1/2$)", xy=(0.50, 0.50), xytext=(0.53, 0.42),
                 fontsize=8.2, color="#78350F")
    ax2.annotate(r"$\alpha=1/2$: $\{P_1=0, P_2\geq 1\}$ ($\Gamma=1$)", xy=(0.50, 1.00), xytext=(0.53, 1.03),
                 fontsize=8.2, color="#14532D")
    ax2.scatter([0.38], [0.60], color="#991B1B", marker="D", s=44, zorder=6,
                label=r"$n=6$ witness ($\Gamma=3/5 < 1$, 4 disjoint opt.)")

    ax2.set_title(r"(b) Reciprocity Duality & Critical Separation Phase")
    ax2.set_xlabel(r"Effective Density $\alpha = c h$")
    ax2.set_ylabel(r"Preservation Budget $\Gamma_{\mathrm{pres}}$")
    ax2.set_xlim(0.20, 0.86)
    ax2.set_ylim(0.15, 1.15)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig3_gate_collapse_and_reciprocity_witness.png", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 publication figures in", OUT_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
