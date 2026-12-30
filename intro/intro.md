---
title: "Orange-Slice Balls Across Dimensions: How Solid Spherical Wedges Obey Pólya's Rule"
author: "Michaël Perreault"
description: "A plain-English companion to the all-dimension Dirichlet Pólya theorem (d >= 3) and aperture-uniform Neumann Pólya theorem (d = 3 to 6) for solid spherical wedges."
date: "2026-12-30"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Orange-slice balls across dimensions"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Cut an orange-slice wedge of opening angle $\alpha \in (0, 2\pi]$ out of a solid $d$-dimensional ball $B^d$. In 1954 George Pólya conjectured a clean volume law for vibrational frequencies: clamped (Dirichlet) tones should stay above a smooth volume benchmark, while free-wall (Neumann) tones should stay below it. After resolving three dimensions in an earlier study, we show how a single midpoint-convexity induction settles clamped solid spherical wedges $W_{d,\alpha}$ in every dimension $d \ge 3$ at once, and how transferring a sharp angular product bound with constant $C_p = p(p^2 - 1)/24$ extends free-wall Pólya uniformly across all apertures through dimension six (purely analytically at low and high frequencies, and assisted on $[7, 16]$ by an exact 90-interval computer check). This companion accompanies the research paper *All-Dimension Pólya Inequalities for Solid Spherical Wedges: Dirichlet for Every Dimension and Aperture-Uniform Neumann in Dimensions Three to Six*.

**Keywords.** Pólya's conjecture, spherical wedge, higher dimensions, Weyl law, Robin comparison, Lean 4.

**MSC 2020.** 35P15 (primary); 35P20, 58J50, 35J05 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774944](https://doi.org/10.5281/zenodo.25774944). Preprint. CC BY 4.0.*

# From 3D orange slices to higher dimensions {#sec.geometry}

Take a solid $d$-dimensional ball $B^d$ ($d \ge 3$) and slice out a wedge bounded by two flat meridian half-hyperplanes meeting at an opening angle $\alpha \in (0, 2\pi]$. That higher-dimensional orange slice is the solid spherical wedge $W_{d,\alpha}$, with Weyl benchmark $W_d(\sqrt{\Lambda}) = \frac{\alpha\,\Lambda^{d/2}}{2\pi \cdot 4^{d/2}\Gamma(d/2+1)^2}$ ($\frac{\alpha}{2\pi}$ times the volume benchmark of $B^d$), spanning continuously from a razor-thin sliver ($\alpha \to 0^+$) through a half-ball ($\alpha = \pi$) to a full ball slit open along a single meridian half-hyperplane ($\alpha = 2\pi$, where the two faces of the cut remain independent).

Inside $W_{d,\alpha}$, vibrational waves obey either clamped (Dirichlet, inclusive counting function $N_D(\Lambda) := \#\{k \ge 1 : \lambda_k^D \le \Lambda\}$) boundary conditions on every wall or free-slope (Neumann, strict counting function $N_{N,<}(\Lambda) := \#\{k \ge 1 : \mu_k^N < \Lambda\}$) boundary conditions permitting a zero-energy constant mode. When $\alpha = 2\pi/q$ divides $2\pi$ evenly into $q \ge 2$ congruent slices, tiling the ball transfers known results for $B^d$ ([FLPS23; Li26c; FLPS26b]) directly to the wedge. The challenge lies in arbitrary continuous angles $\alpha \in (0, 2\pi]$: as $a = \alpha/\pi$ varies continuously, tiling disappears and rounding the full-ball angular multiplicity destroys the proportional factor $a$ as $\alpha \to 0^+$.

![Breakpoint margin at $z = 16$ and continuous-aperture Weyl ratios for solid spherical wedges. Panel (a) displays the relaxed large-frequency margin $\widetilde{\Phi}_d(16)$ (single-trapezoid surplus minus angular deficit using the rational upper bound $0.89$ for $c$) across space dimensions $d = 3, 4, 5, 6, 7$, staying positive through $d = 6$ and crossing zero at $d = 7$ ($-0.026$) under the fixed $(7, 16)$ partition. Panel (b) plots numerical Dirichlet ($N_D/W_d \le 1$, dash-dotted) and strict Neumann ($N_{N,<}/W_d \ge 1$, solid) eigenvalue counts at $z = 14$ ($\Lambda = 196$) across $38$ aperture samples $a = \alpha/\pi \in [0.15, 2]$ for $d = 3, 4, 5, 6$.](figures/fig1_higher_dim_wedge_polya.pdf){#fig.intro}

<!-- audio-description
Two-panel vector plot. Panel (a) is a bar chart of relaxed large-frequency surplus minus deficit at z = 16 across dimensions d = 3, 4, 5, 6, 7, showing positive bars (+0.147, +0.102, +0.059, +0.017) for d <= 6 and a negative bar (-0.026) at d = 7. Panel (b) plots numerical Dirichlet and Neumann Weyl ratios at z = 14 against normalized aperture a = alpha/pi across 38 samples from 0.15 to 2.0 for d = 3, 4, 5, 6, separated strictly below and above 1.0.
-->

Figure \ref{fig.intro} previews both the continuous aperture uniformity across $a \in (0, 2]$ and why our fixed breakpoint $z = 16$ passes through $d = 6$ and turns negative at $d = 7$.

# Why Dirichlet works in every dimension at once {#sec.dirichlet-intro}

In spherical coordinates $(r, \theta_1, \dots, \theta_{d-2}, \phi)$, write $p := d - 1$ for the spherical dimension and $h := (p - 1)/2$ for the half-dimensional shift. Separating variables produces azimuthal frequencies $k/a$, polar Gegenbauer modes summed over $p - 1 = d - 2$ polar angles (with total polar degree $N$ and multiplicity $\binom{N+p-2}{p-2}$), and ordinary Bessel functions $J_\nu$ (after radial conjugation $R(r) = r^{-h} u(r)$) of order $\nu = k/a + N + h$. Define $X_z(t)$ as the unique number in $[0, z]$ solving $G(X_z(t), z) = t$ for $0 \le t < z/\pi$ and $X_z(t) = 0$ for $t \ge z/\pi$ ([FLPS23]).

For Dirichlet boundary conditions, the total number of angular modes up to cutoff $y$ satisfies an exact dimensional recursion: each extra dimension sums the previous dimension's count at shifted cutoffs $y - \frac{1}{2} - j$. Starting from the three-dimensional bound $H_D^{(3)}(y) \le \frac{a}{2} y^2$ proved in our companion paper [Per26d], every midpoint value $(y - \frac{1}{2} - j)_+^{p-1}$ sits below the integral of $(t_+)^{p-1}$ over $[y - 1 - j, y - j]$, including the truncated bottom cell where $(t_+)^{p-1} = 0$ for $t \le 0$. Telescoping all cells gives $H_D^{(d)}(y) \le \frac{a}{p!} y^p$ for every $d \ge 3$. Combining this uniform angular bound with quarter-step Bessel phase sampling [FLPS23] and convexity of $X_z(t)^p$ proves $N_D(W_{d,\alpha}; \Lambda) \le W_d(\sqrt{\Lambda})$ for every dimension $d \ge 3$, every aperture $\alpha \in (0, 2\pi]$, and every frequency $\Lambda > 0$.

# How the sharp constant $C_p = p(p^2 - 1)/24$ closes Neumann through dimension six {#sec.neumann-intro}

For Neumann boundary conditions, adding a boundary trace term $h|R(1)|^2$ ($h = (p - 1)/2$) strictly lifts every radial Neumann level into the zeros of $J'_\nu$ (extending [Li26c] to continuous orders $\ell \ge 0$). On the angular side, summing the rising factorial counts gives the rising-product bound (transferring [FLPS26b, Lemma B.2] to continuous-aperture wedges on $y \ge h$, while extending directly below $h$)
$$\frac{p!}{a} H_N^{(d)}(y) \ge \prod_{i=0}^{p-1}(y - h + i) \quad (y \ge h), \qquad \frac{p!}{a} H_N^{(d)}(y) \ge y^p - C_p\, y^{p-2} \quad (y \ge 0), \qquad C_p = \frac{p(p^2 - 1)}{24}.$$
For $d = 3, 4, 5, 6$ ($p = 2, 3, 4, 5$), this gives sharp constants $C_2 = \frac{1}{4}$, $C_3 = 1$, $C_4 = \frac{5}{2}$, and $C_5 = 5$, retaining the exact linear factor $a = \alpha/\pi$ without integer rounding losses. In dimensions $d = 4, 5, 6$, three contiguous frequency regimes close the entire positive half-line $z = \sqrt{\Lambda} > 0$:

- **Low frequencies ($z \in (0, 7]$):** The zero-energy constant trial ($\ell = 0$) achieves eigenvalue zero, while positive-degree power-law trials $r^\ell$ upper-bound the first radial Neumann eigenvalue strictly from above, yielding a total eigenvalue count exceeding $W_d(z)$ by explicit positive monotonicity polynomials.
- **Intermediate frequencies ($z \in [7, 16]$):** Five radial Bessel levels bounded below via $X_z(j + 1/4) \ge z - 0.89((4j+1)^2 z)^{1/3}$ are checked by exact rational arithmetic across 90 subintervals, exceeding $1.0$ with certified Weyl ratios at least $1.17859$, $1.18342$, and $1.03426$ (excesses $+0.17859$, $+0.18342$, and $+0.03426$ above $1.0$) for $d = 4, 5, 6$.
- **High frequencies ($z \ge 16$):** Writing $I_q := \int_0^{1/\pi} X_1(t)^q\,dt$, convex trapezoid bounds on $[0, \frac{1}{4}]$ and unit tail cells give a positive surplus that outweighs the summed angular deficit $C_p(z^{p-2} + I_{p-2} z^{p-1})$ for all $z \ge 16$.

Together these three frequency intervals cover every positive frequency for dimensions four to six, and the common aperture factor $a = \alpha/\pi$ from the angular counting bounds cancels cleanly against the Weyl reference term uniformly down to arbitrarily thin wedges and up to the slit ball $\alpha = 2\pi$.

# Machine-verified foundations and scope {#sec.verify-intro}

Within our layered verification boundary, the unconditional all-dimension Dirichlet midpoint recursion (every $d \ge 3$), the unconditional all-dimension Neumann rising-product bound and sharp $C_p$ polynomial inequalities ($d = 3..6$), the small-frequency monotonicity polynomials and rational endpoint bounds ($d = 4, 5, 6$, conditional on rational root equations and monotonicity hypothesis), and the large-frequency $z \ge 16$ rational surplus inequalities ($d = 4, 5, 6$, conditional on rational $\pi$, cube-root, and phase hypotheses, with conditional master wrappers) are formalized over $\mathbb{Q}$ without sorry in a standalone Lean 4.36.0 library (with real extensions, Bessel phase bounds, and the $M \to \infty$ optimality limit remaining in prose), while the intermediate $[7, 16]$ rational window is certified by a zero-libm strict C99 256-bit integer program alongside 50-digit mpmath checks and a finite-grid 5,507-probe heuristic spectral scan.

These results cover all solid spherical wedges $W_{d,\alpha} \subset B^d$ across every $\alpha \in (0, 2\pi]$ and $\Lambda > 0$ for Dirichlet in every dimension $d \ge 3$ and for strict-count Neumann in dimensions $d \in \{3, 4, 5, 6\}$. Under the fixed $(7, 16)$ partition, cubic growth of $C_6 = \frac{35}{4}$ causes the single-trapezoid margin at $z = 16$ to turn negative at $d = 7$ ($\approx -0.025$ unrelaxed, $\approx -0.026$ at $0.89$). That cutoff reflects the chosen breakpoint $z = 16$ rather than a mathematical barrier at dimension six (shifting breakpoints upward, such as to $z \in (0, 9]$, $[9, 20]$, $[20, \infty)$, already extends the method to $d = 7$); settling all dimensions $d \ge 3$ uniformly, multi-angle cones, and non-pure boundary conditions remain open directions.

# Acknowledgements {-}

We are grateful to N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher for their Bessel-phase framework and higher-dimensional ball theorems [FLPS23; FLPS26b], Y. Li for the ball and spherical-shell Robin comparisons and integrated phase bounds [Li26a; Li26b; Li26c], and P. Freitas, J. Mao, and I. Salavessa for their work on spherical domains [FMS25; FS26], and acknowledge George Pólya's foundational conjecture [Pol54; Pol61].

# Use of AI {-}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting and checks.

# Read the research paper {-}

The full proofs, spectral separation details, Lean 4 formalization inventory, and C99 verification receipts appear in the accompanying research paper *All-Dimension Pólya Inequalities for Solid Spherical Wedges: Dirichlet for Every Dimension and Aperture-Uniform Neumann in Dimensions Three to Six*.

# References {-}

- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier (Grenoble) **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[FS26]** P. Freitas, I. Salavessa, *Spherical n-lunes: billiards and eigenvalues*, arXiv:2608.09557 (2026).
- **[Li26a]** Y. Li, *Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, arXiv:2610.27707 (2026).
- **[Li26b]** Y. Li, *Pólya's conjecture for Neumann eigenvalues of spherical shells*, arXiv:2610.31464 (2026).
- **[Li26c]** Y. Li, *Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls*, arXiv:2607.25958 (2026).
- **[Per26d]** M. Perreault, *All-Frequency Dirichlet and Neumann Pólya Conjecture for All Three-Dimensional Solid Spherical Wedges*, companion manuscript (commit c6d54ee9c, 2026).
- **[Pol54]** G. Pólya, *Mathematics and Plausible Reasoning*, Vol. I-II, Princeton University Press, 1954.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
