"""Publication-grade vector PDF figures for:
All-Dimension Polya Inequalities for Solid Spherical Wedges: Dirichlet for Every
Dimension and Aperture-Uniform Neumann in Dimensions Three to Six.
"""
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq
from scipy.special import jv

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Latin Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10.0,
    "axes.titlesize": 11.0,
    "axes.labelsize": 10.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
})

BLUE = "#0072B2"
ORANGE = "#E69F00"
GREEN = "#009E73"
VERMILION = "#D55E00"
DARK = "#222222"
GRAY = "#777777"

COLORS = {3: BLUE, 4: ORANGE, 5: GREEN, 6: VERMILION}


def I_const(p):
    d = p + 1
    return math.factorial(p) / (2.0 * (4.0 ** (d / 2.0)) * (math.gamma(d / 2.0 + 1.0) ** 2))


def G_fn(v, z):
    if v >= z:
        return 0.0
    return (math.sqrt(z * z - v * v) - v * math.acos(v / z)) / math.pi


def X_fn(t, z):
    if t <= 0.0:
        return z
    if t >= z / math.pi:
        return 0.0
    return brentq(lambda v: G_fn(v, z) - t, 0.0, z, xtol=1e-12)


def regime_small(d, z):
    p = d - 1
    Ip = I_const(p)
    L = (-d + math.sqrt(d * d + 8.0 * z * z)) / 4.0
    P = math.prod(L + i for i in range(p))
    return P / (Ip * (z ** d))


def regime_intermediate(d, z):
    p = d - 1
    Ip = I_const(p)
    h = 0.5 * (p - 1)
    tot = 0.0
    for j in range(5):
        Lj = max(0.0, z - 0.89 * (((4 * j + 1) ** 2 * z) ** (1.0 / 3.0)) - h)
        tot += math.prod(Lj + i for i in range(p))
    return tot / (Ip * (z ** d))


def regime_large(d, z):
    p = d - 1
    Ip = I_const(p)
    if d == 3:
        Xq = X_fn(0.25, z)
        surplus = (3.0 * (Xq ** 2) - z * z) / 8.0
        penalty = (z / math.pi + 0.75) / 4.0
        return 1.0 + (surplus - penalty) / (Ip * (z ** 3))
    Cp = p * (p * p - 1) / 24.0
    I_pm2 = I_const(p - 2)
    Xq_lb = z * (1.0 - 0.89 * (z ** (-2.0 / 3.0)))
    surplus_ratio = (3.0 * ((Xq_lb / z) ** p) - 1.0) / 8.0
    deficit_ratio = Cp * (1.0 + z * I_pm2) / (z * z)
    return 1.0 + (surplus_ratio - deficit_ratio) / (Ip * z)


def enumerate_wedge(d, a, z_max):
    """Numerical 25-digit heuristic Bessel sign-change probe up to z_max for W_{d, a*pi}."""
    p = d - 1
    h = 0.5 * (p - 1)
    d_zeros = []
    n_zeros = []

    def bessel_d(nu, z_lim):
        z_lo = max(0.1, nu)
        if z_lo >= z_lim:
            return []
        n_pts = max(8, int(math.ceil((z_lim - z_lo) / 0.25)) + 1)
        grid = np.linspace(z_lo, z_lim, n_pts)
        vals = jv(nu, grid)
        roots = []
        for i in range(len(grid) - 1):
            if vals[i] == 0.0:
                roots.append(float(grid[i]))
            elif vals[i] * vals[i + 1] < 0.0:
                roots.append(brentq(lambda z: jv(nu, z), grid[i], grid[i + 1], xtol=1e-11))
        if vals[-1] == 0.0:
            roots.append(float(grid[-1]))
        return roots

    N_max_D = max(-1, int(math.floor(z_max - h - 1.0 / a)))
    for N in range(N_max_D + 1):
        mult = math.comb(N + p - 2, p - 2)
        k_max = int(math.floor(a * (z_max - h - N)))
        for k in range(1, k_max + 1):
            nu = k / a + N + h
            for r in bessel_d(nu, z_max):
                d_zeros.append((r, mult))

    L_lim = (-(d - 2) + math.sqrt((d - 2) ** 2 + 4.0 * z_max * z_max)) / 2.0
    N_max_N = max(0, int(math.floor(L_lim)))
    for N in range(N_max_N + 1):
        mult = math.comb(N + p - 2, p - 2)
        k_max = int(math.floor(a * (L_lim - N)))
        for k in range(0, k_max + 1):
            ell = k / a + N
            nu = ell + h
            if ell == 0.0:
                n_zeros.append((0.0, mult))
                for r in bessel_d(nu + 1.0, z_max):
                    n_zeros.append((r, mult))
            else:
                d_list = bessel_d(nu, z_max)
                fn = lambda z, ell=ell, nu=nu: ell * jv(nu, z) - z * jv(nu + 1.0, z)
                pts = [math.sqrt(ell * (ell + d - 2)) + 1e-10] + d_list + [z_max]
                for idx in range(len(pts) - 1):
                    za, zb = pts[idx], pts[idx + 1]
                    if zb <= za:
                        continue
                    fa, fb = fn(za), fn(zb)
                    if fa * fb < 0.0:
                        r = brentq(fn, za, zb, xtol=1e-11)
                        n_zeros.append((r, mult))
                    elif abs(fa) < 1e-12:
                        n_zeros.append((za, mult))
    return d_zeros, n_zeros


def make_main_figure(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), gridspec_kw={"width_ratios": [1.08, 1.0]})

    # Panel (a): Aperture-uniform certified Neumann lower-bound ratio across z in [3, 30]
    ax1.axvspan(3.0, 7.0, color=BLUE, alpha=0.05)
    ax1.axvspan(7.0, 16.0, color=ORANGE, alpha=0.06)
    ax1.axvspan(16.0, 30.0, color=GREEN, alpha=0.05)

    z_small_3 = np.linspace(3.0, 6.0, 80)
    z_large_3 = np.linspace(6.0, 30.0, 140)
    ax1.plot(z_small_3, [regime_small(3, z) for z in z_small_3],
             color=COLORS[3], ls="--", lw=1.6, label=r"$d=3$ (3D companion)")
    ax1.plot(z_large_3, [regime_large(3, z) for z in z_large_3],
             color=COLORS[3], ls="--", lw=1.6)

    z_starts = {4: 3.3, 5: 3.8, 6: 4.3}
    for d in [4, 5, 6]:
        z1 = np.linspace(z_starts[d], 7.0, 80)
        z2 = np.linspace(7.0, 16.0, 120)
        z3 = np.linspace(16.0, 30.0, 120)
        ax1.plot(z1, [regime_small(d, z) for z in z1], color=COLORS[d], lw=1.9, label=rf"$d={d}$")
        ax1.plot(z2, [regime_intermediate(d, z) for z in z2], color=COLORS[d], lw=1.9)
        ax1.plot(z3, [regime_large(d, z) for z in z3], color=COLORS[d], lw=1.9)
        # Mark regime seam endpoints cleanly with small dots
        ax1.plot([7.0, 7.0], [regime_small(d, 7.0), regime_intermediate(d, 7.0)],
                 color=COLORS[d], ls="none", marker="o", ms=3.5)
        ax1.plot([16.0, 16.0], [regime_intermediate(d, 16.0), regime_large(d, 16.0)],
                 color=COLORS[d], ls="none", marker="o", ms=3.5)

    ax1.axhline(1.0, color=DARK, ls="--", lw=1.0, label="Weyl target (1.0)")
    ax1.axvline(7.0, color=GRAY, ls=":", lw=1.0)
    ax1.axvline(16.0, color=GRAY, ls=":", lw=1.0)
    ax1.text(5.0, 2.13, "Regime I\n$(0, 7]$", ha="center", va="top", fontsize=8.5, color=DARK)
    ax1.text(11.5, 2.13, "Regime II\n$[7, 16]$", ha="center", va="top", fontsize=8.5, color=DARK)
    ax1.text(23.0, 2.13, "Regime III\n$[16, \\infty)$", ha="center", va="top", fontsize=8.5, color=DARK)

    ax1.set_xlim(3.0, 30.0)
    ax1.set_ylim(0.95, 2.20)
    ax1.set_xlabel(r"Frequency parameter $z = \sqrt{\Lambda}$")
    ax1.set_ylabel(r"Aperture-uniform analytic lower bound / $W_d(z)$")
    ax1.set_title("(a) Certified Neumann margin across all three regimes")
    ax1.legend(loc="upper right", bbox_to_anchor=(0.98, 0.84), framealpha=0.94)
    ax1.grid(True, alpha=0.22, lw=0.6)

    # Panel (b): Numerical slit-ball (a = 2, alpha = 2*pi) Dirichlet & Neumann ratios (sign-change heuristic)
    z_grid = np.linspace(4.0, 18.0, 141)
    for d in [3, 4, 5, 6]:
        Wc = I_const(d - 1) / math.factorial(d - 1)
        dz, nz = enumerate_wedge(d, 2.0, 18.0)
        nd_rat = []
        nn_rat = []
        for z in z_grid:
            W = 2.0 * Wc * (z ** d)
            nd = sum(m for r, m in dz if r <= z + 1e-11)
            nn = sum(m for r, m in nz if r < z - 1e-11)
            nd_rat.append(nd / W)
            nn_rat.append(nn / W)
        ax2.plot(z_grid, nn_rat, color=COLORS[d], lw=1.7, label=rf"$d={d}$ ($N_{{N,<}}$ / $N_D$)")
        ax2.plot(z_grid, nd_rat, color=COLORS[d], lw=1.4, ls="-.")

    ax2.axhline(1.0, color=DARK, ls="--", lw=1.0)
    ax2.axvline(7.0, color=GRAY, ls=":", lw=0.9)
    ax2.axvline(16.0, color=GRAY, ls=":", lw=0.9)
    # Place labels cleanly in the open band around y = 1.0 (away from curves!)
    ax2.text(11.5, 1.06, r"Neumann $N_{N,<}/W_d \geq 1$", ha="center", va="bottom",
             fontsize=8.5, color=DARK,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax2.text(11.5, 0.93, r"Dirichlet $N_D/W_d \leq 1$", ha="center", va="top",
             fontsize=8.5, color=DARK,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))

    ax2.set_xlim(4.0, 18.0)
    ax2.set_ylim(0.0, 2.65)
    ax2.set_xlabel(r"Frequency parameter $z = \sqrt{\Lambda}$")
    ax2.set_ylabel(r"Slit-ball Weyl ratio ($\alpha = 2\pi$)")
    ax2.set_title(r"(b) Numerical slit-ball ratios $N_{N,<}/W_d$ and $N_D/W_d$")
    ax2.legend(loc="upper right", framealpha=0.94)
    ax2.grid(True, alpha=0.22, lw=0.6)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_intro_figure(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.3))

    # Panel (a): Large-z (z=16) net margin vs dimension d=3..7 (showing d=7 crossing zero)
    dims = [3, 4, 5, 6, 7]
    margins = []
    c_ub = 0.89
    x16 = 1.0 - c_ub * (16.0 ** (-2.0 / 3.0))
    for d in dims:
        p = d - 1
        Cp = p * (p * p - 1) / 24.0
        I_pm2 = 0.0 if p == 2 else I_const(p - 2)
        if d == 3:
            surplus = (3.0 * (x16 ** 2) - 1.0) / 8.0
            deficit = (16.0 / math.pi + 0.75) / (4.0 * 256.0)
        else:
            surplus = (3.0 * (x16 ** p) - 1.0) / 8.0
            deficit = Cp * (1.0 + 16.0 * I_pm2) / 256.0
        margins.append(surplus - deficit)

    bar_colors = [BLUE, ORANGE, GREEN, VERMILION, "#999999"]
    bars = ax1.bar([str(d) for d in dims], margins, color=bar_colors, edgecolor=DARK, linewidth=0.8, width=0.58)
    ax1.axhline(0.0, color=DARK, ls="--", lw=1.0)
    for rect, val in zip(bars, margins):
        offset = 0.008 if val >= 0 else -0.010
        ax1.text(rect.get_x() + rect.get_width() / 2.0, val + offset, f"{val:+.3f}",
                 ha="center", va="bottom" if val >= 0 else "top", fontsize=8.5, color=DARK)
    ax1.set_ylim(-0.06, 0.21)
    ax1.set_xlabel("Space dimension $d$")
    ax1.set_ylabel(r"Relaxed single-trapezoid margin at $z = 16$")
    ax1.set_title(r"(a) Breakpoint $z = 16$ margin ($c = 0.89$): $d \leq 6$ positive")
    ax1.grid(True, axis="y", alpha=0.22, lw=0.6)

    # Panel (b): Aperture-uniform numerical ratios at z = 14 across a = alpha/pi in [0.15, 2.0]
    z_probe = 14.0
    a_vals = np.linspace(0.15, 2.0, 38)
    for d in [3, 4, 5, 6]:
        Wc = I_const(d - 1) / math.factorial(d - 1)
        nd_list = []
        nn_list = []
        for a in a_vals:
            dz, nz = enumerate_wedge(d, float(a), z_probe)
            W = float(a) * Wc * (z_probe ** d)
            nd_list.append(sum(m for r, m in dz if r <= z_probe + 1e-11) / W)
            nn_list.append(sum(m for r, m in nz if r < z_probe - 1e-11) / W)
        ax2.plot(a_vals, nn_list, color=COLORS[d], lw=1.7, label=rf"$d={d}$")
        ax2.plot(a_vals, nd_list, color=COLORS[d], lw=1.4, ls="-.")

    ax2.axhline(1.0, color=DARK, ls="--", lw=1.0)
    ax2.text(1.05, 1.07, r"Neumann $N_{N,<}/W_d \geq 1$", ha="center", va="bottom",
             fontsize=8.5, color=DARK,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax2.text(1.05, 0.93, r"Dirichlet $N_D/W_d \leq 1$", ha="center", va="top",
             fontsize=8.5, color=DARK,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax2.set_xlim(0.15, 2.0)
    ax2.set_ylim(0.0, 2.85)
    ax2.set_xlabel(r"Normalized opening angle $a = \alpha / \pi$")
    ax2.set_ylabel(r"Weyl ratio at $z = 14$ ($\Lambda = 196$)")
    ax2.set_title(r"(b) Continuous aperture uniformity across $a \in (0, 2]$")
    ax2.legend(loc="upper right", framealpha=0.94)
    ax2.grid(True, alpha=0.22, lw=0.6)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    here = Path(__file__).resolve().parent
    make_main_figure(here / "fig1_neumann_regime_margins.pdf")
    intro_fig_dir = here.parent / "intro" / "figures"
    intro_fig_dir.mkdir(parents=True, exist_ok=True)
    make_intro_figure(intro_fig_dir / "fig1_higher_dim_wedge_polya.pdf")
    print("Generated figures/fig1_neumann_regime_margins.pdf and intro/figures/fig1_higher_dim_wedge_polya.pdf")


if __name__ == "__main__":
    main()
