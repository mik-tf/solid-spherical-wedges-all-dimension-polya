---
title: "All-Dimension Pólya Inequalities for Solid Spherical Wedges: Dirichlet for Every Dimension and Aperture-Uniform Neumann in Dimensions Three to Six"
author: "Michaël Perreault"
description: "All-frequency Dirichlet Pólya inequality for solid spherical wedges W_{d,alpha} in every dimension d >= 3 and aperture alpha in (0, 2*pi], plus aperture-uniform strict Neumann Pólya for d = 3 to 6 (purely analytic for low and high frequencies and certified on z in 7 to 16 via 90 exact rational/C99 intervals), backed by a zero-sorry Lean 4 kernel."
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
header_title: "All-dimension solid spherical wedge Pólya bounds"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On the Euclidean unit ball $B^d \subset \mathbb{R}^d$ in dimension $d \ge 3$, let $W_{d,\alpha} = \{(r, \theta_1, \dots, \theta_{d-2}, \phi) \in B^d : 0 < r < 1,\, 0 < \theta_s < \pi,\, 0 < \phi < \alpha\}$ be the solid spherical wedge of opening angle $\alpha \in (0, 2\pi]$ ($a := \alpha/\pi \in (0, 2]$), including the slit ball $W_{d,2\pi}$ with two independent faces along a meridian half-hyperplane $\phi = 0$ and $\phi = 2\pi$. Writing $W_d(z) = \frac{a\,z^d}{2 \cdot 4^{d/2}\Gamma(d/2+1)^2}$ at $z = \sqrt{\Lambda}$, we prove two all-frequency Pólya theorems uniform in $\alpha \in (0, 2\pi]$. First, combining form-domain separation and iterated Gegenbauer reduction with an all-dimension midpoint-convexity induction $H_D^{(d)}(y) \le \frac{a}{(d-1)!} y^{d-1}$ and Bessel phase bounds yields $N_D(W_{d,\alpha}; \Lambda) \le W_d(\sqrt{\Lambda})$ for every $d \ge 3$, $\alpha \in (0, 2\pi]$, and $\Lambda > 0$ purely analytically. Second, importing our purely analytic three-dimensional proof ($d = 3$, switching at $z = 6$), we prove the strict-count Neumann Pólya inequality $N_{N,<}(W_{d,\alpha}; \Lambda) \ge W_d(\sqrt{\Lambda})$ in dimensions $d = 4, 5, 6$ for every $\alpha \in (0, 2\pi]$ and $\Lambda > 0$ via Robin lifting $h|R(1)|^2$, transfer of the sharp rising-product bound $p! H_N^{(d)}(y)/a \ge y^p - C_p y^{p-2}$ ($C_p = p(p^2 - 1)/24$) to continuous-aperture wedges, purely analytic radial trials on $(0, 7]$ and convex trapezoid bounds on $[16, \infty)$, and an exact finite 90-subinterval rational and zero-libm strict C99 256-bit certificate on $[7, 16]$. Algebraic cores and conditional regime assemblies are formalized over $\mathbb{Q}$ in a zero-sorry Lean 4.36.0 library, paired with a finite-grid Bessel sign-change probe up to $z = 18$.

**Keywords.** Pólya's conjecture, solid spherical wedge, higher dimensions, Dirichlet Laplacian, Neumann Laplacian, Robin comparison, Lean 4.

**MSC 2020.** 35P15 (primary); 35P20, 58J50, 35J05 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774944](https://doi.org/10.5281/zenodo.25774944). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

In 1954 George Pólya conjectured for planar domains [Pol54], later extended to any connected bounded open domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) whose Dirichlet and Neumann Laplacians have discrete spectra (see [FLPS23, p. 3, footnote 4 and Remark 1.1]), that the Dirichlet eigenvalues $0 < \lambda_1^D(\Omega) \le \lambda_2^D(\Omega) \le \cdots$ and Neumann eigenvalues $0 = \mu_1^N(\Omega) < \mu_2^N(\Omega) \le \cdots$ satisfy the sharp Weyl comparison
$$N_D(\Omega; \Lambda) \le N_{\mathrm{Weyl}}(\Omega; \Lambda) \le N_{N,<}(\Omega; \Lambda) \qquad \text{for all } \Lambda > 0,$$
where $N_D(\Omega; \Lambda) := \#\{k \ge 1 : \lambda_k^D(\Omega) \le \Lambda\}$, $N_{N,<}(\Omega; \Lambda) := \#\{k \ge 1 : \mu_k^N(\Omega) < \Lambda\}$, and $N_{\mathrm{Weyl}}(\Omega; \Lambda) := \omega_d (2\pi)^{-d} \mathrm{Vol}(\Omega)\Lambda^{d/2}$ with unit-ball volume $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$. In 1961 Pólya proved the Dirichlet bound for plane-covering domains and the Neumann bound under supplementary geometric conditions removed by Kellner in 1966 ([Pol61]; see [FLPS23, p. 3, footnote 4], and compare [FMS25, Lemma 9.1] for Dirichlet sphere packing).

Filonov, Levitin, Polterovich, and Sher [FLPS23, Theorems 1.2, 1.4, 1.8, 1.12, Corollary 1.10, and Proposition 3.1] settled Pólya's conjecture for Dirichlet Euclidean balls in all dimensions $d \ge 2$, the Neumann disk, tiled Dirichlet sectors and cones, and planar circular sectors across all continuous opening angles $\alpha \in (0, 2\pi]$. Subsequent work resolved Dirichlet and Neumann planar annuli ([FLPS26; DS26]), Dirichlet and Neumann spherical shells ([Li26a; Li26b]), and Neumann Euclidean balls in all dimensions ([Li26c; FLPS26b]). On curved spheres $\mathbb{S}^d$, Dirichlet Pólya holds on caps and lunes only below sharp geometric thresholds ([FMS25; FS26; Per26a; Per26b]), whereas universal Neumann Pólya holds on spherical lunes across all $d \ge 2$ and $\alpha \in (0, 2\pi]$ ([Per26c, Theorem 3]; see also [Dow11, Eqs. (3)-(5)] and [BA25, Eqs. (41)-(43)] for separated wedge spectra without counting inequalities).

In dimension $d = 3$, our companion paper [Per26d] established both the Dirichlet and strict-count Neumann Pólya inequalities for all three-dimensional solid spherical wedges $W_{3,\alpha}$ across all $\alpha \in (0, 2\pi]$ and $\Lambda > 0$. Whenever $\alpha = 2\pi/q$ with $q \in \mathbb{Z}_{\ge 2}$ divides $2\pi$ cleanly, $q$ congruent copies of $W_{d, 2\pi/q}$ tile the unit ball $B^d$ up to measure-zero meridian faces into Lipschitz sectors, so form bracketing immediately transfers both the all-dimension Dirichlet ball theorem [FLPS23, Theorem 1.2] and the all-dimension Neumann ball theorem ([Li26c, Corollary 8.2; FLPS26b]) to $W_{d, 2\pi/q}$; at $q = 1$ ($\alpha = 2\pi$, the slit ball $W_{d, 2\pi}$ cut along a single meridian half-hyperplane), removing the zero-volume cut preserves $L^2$ volume and embeds $H_0^1(W_{d,2\pi}) \hookrightarrow H_0^1(B^d)$ and $H^1(B^d) \hookrightarrow H^1(W_{d,2\pi})$ isometrically, again transferring both bounds from $B^d$ (while independent cut faces govern the exact separated spectrum). For arbitrary continuous apertures $\alpha \in (0, 2\pi]$ away from $2\pi/q$, however, tiling vanishes, the azimuthal order $k/a$ ($a = \alpha/\pi$) is in general nonintegral, and approximating the spherical-wedge angular multiplicity by naive integer rounding of the full-ball multiplicity destroys the proportionality factor $a$ as $\alpha \to 0^+$.

The purpose of the present work is to advance the continuous-aperture theory from $d = 3$ into arbitrary dimension $d \ge 3$ for Dirichlet and into higher dimensions $d = 4, 5, 6$ for aperture-uniform Neumann Pólya under the strict eigenvalue counting convention $N_{N,<}$ (in both theorems, the displayed weak inequalities hold strictly for every $\Lambda > 0$).

## Main theorems {#sec.theorems}

For $d \ge 3$ and $\alpha \in (0, 2\pi]$, set $a := \alpha/\pi \in (0, 2]$, $p := d - 1 \ge 2$, $h := (p - 1)/2 = (d - 2)/2$, and $z := \sqrt{\Lambda} > 0$. Define the $d$-dimensional solid spherical wedge by
$$W_{d,\alpha} := \bigl\{(r, \theta_1, \dots, \theta_{d-2}, \phi) \in B^d : 0 < r < 1,\ 0 < \theta_s < \pi \ (1 \le s \le d - 2),\ 0 < \phi < \alpha\bigr\},$$
where at $\alpha = 2\pi$ ($a = 2$), $W_{d, 2\pi} = B^d \setminus \{x \in B^d : x_1 \ge 0,\, x_2 = 0\}$ carries independent boundary conditions on the two sides $\phi = 0$ and $\phi = 2\pi$ of the slit half-hyperplane without periodic identification. Since $\mathrm{Vol}(W_{d,\alpha}) = \frac{a}{2} \omega_d$, the Weyl benchmark equals
$$W_d(\sqrt{\Lambda}) := N_{\mathrm{Weyl}}(W_{d,\alpha}; \Lambda) = \frac{\omega_d^2}{(2\pi)^d} \frac{a}{2} z^d = \frac{a\,z^d}{2 \cdot 4^{d/2} \Gamma(d/2 + 1)^2}.$$

```{=latex}
\begin{theorem}[All-dimension all-frequency Dirichlet Pólya]\label{thm.dirichlet}
For every dimension $d \ge 3$, every opening angle $\alpha \in (0, 2\pi]$, and every $\Lambda > 0$,
\[N_D(W_{d,\alpha}; \Lambda) \le W_d(\sqrt{\Lambda}) = \frac{\alpha\, \Lambda^{d/2}}{2\pi \cdot 4^{d/2} \Gamma(d/2 + 1)^2}.\]
Equivalently, $\lambda_k^D(W_{d,\alpha}) \ge \bigl(\frac{2\pi \cdot 4^{d/2}\Gamma(d/2+1)^2}{\alpha}\, k\bigr)^{2/d}$ for every $k \ge 1$.
\end{theorem}
```

<!-- statement
id: thm-dirichlet
label: PROVED
certificate: [results/verify_wedges_all_d.txt, results/verify_sabotage.txt]
-->

```{=latex}
\begin{theorem}[Aperture-uniform Neumann Pólya in dimensions three to six]\label{thm.neumann}
For every dimension $d \in \{3, 4, 5, 6\}$, every opening angle $\alpha \in (0, 2\pi]$ (including the slit ball $\alpha = 2\pi$), and every $\Lambda > 0$,
\[N_{N,<}(W_{d,\alpha}; \Lambda) \ge W_d(\sqrt{\Lambda}) = \frac{\alpha\, \Lambda^{d/2}}{2\pi \cdot 4^{d/2} \Gamma(d/2 + 1)^2}.\]
Equivalently, $\mu_k^N(W_{d,\alpha}) \le \bigl(\frac{2\pi \cdot 4^{d/2}\Gamma(d/2+1)^2}{\alpha}\, (k - 1)\bigr)^{2/d}$ for every $k \ge 2$.
\end{theorem}
```

<!-- statement
id: thm-neumann
label: PROVED
certificate: [results/verify_wedges_all_d.txt, results/verify_sabotage.txt]
-->

The case $d = 3$ of Theorem \ref{thm.neumann} is established in our companion three-dimensional study [Per26d]; the new higher-dimensional contributions of Theorem \ref{thm.neumann} are the aperture-uniform all-frequency Neumann bounds in dimensions $d = 4, 5, 6$ (whose intermediate $[7, 16]$ check is independently archived in \texttt{results/\allowbreak c99\_\allowbreak certify.txt} and \texttt{results/\allowbreak c99\_\allowbreak dual\_\allowbreak compiler.txt} alongside \texttt{results/\allowbreak verify\_\allowbreak wedges\_\allowbreak all\_d.txt}), while Theorem \ref{thm.dirichlet} extends Dirichlet Pólya unconditionally to all $d \ge 3$ and all $\alpha \in (0, 2\pi]$.

We verify the equivalence between eigenvalue inequalities and counting bounds across tied spectral clusters before passing to variable separation.

```{=latex}
\begin{lemma}[Weyl counting equivalence]\label{lem.counting}
Fix $d \ge 3$ and $\alpha \in (0, 2\pi]$, and set $C_d^{\mathrm{Weyl}} := \alpha / \bigl(2\pi \cdot 4^{d/2}\Gamma(d/2 + 1)^2\bigr)$. Then:
\begin{enumerate}[label=(\alph*)]
\item $\lambda_k^D(W_{d,\alpha}) \ge (k / C_d^{\mathrm{Weyl}})^{2/d}$ for all $k \ge 1$ if and only if $N_D(W_{d,\alpha}; z^2) \le C_d^{\mathrm{Weyl}} z^d$ for all $z > 0$.
\item $\mu_k^N(W_{d,\alpha}) \le ((k - 1) / C_d^{\mathrm{Weyl}})^{2/d}$ for all $k \ge 2$ if and only if $N_{N,<}(W_{d,\alpha}; z^2) \ge C_d^{\mathrm{Weyl}} z^d$ for all $z > 0$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-counting
label: PROVED
-->

*Proof of Lemma \ref{lem.counting}.* For (a), if $N_D(W_{d,\alpha}; z^2) \le C_d^{\mathrm{Weyl}} z^d$ holds for all $z > 0$, evaluating at $z = \sqrt{\lambda_k^D} > 0$ gives $k \le N_D(W_{d,\alpha}; \lambda_k^D) \le C_d^{\mathrm{Weyl}} (\lambda_k^D)^{d/2}$. Conversely, if the eigenvalue lower bound holds and $k := N_D(W_{d,\alpha}; z^2) \ge 1$, then $z^2 \ge \lambda_k^D \ge (k / C_d^{\mathrm{Weyl}})^{2/d}$, yielding $k \le C_d^{\mathrm{Weyl}} z^d$ ($k = 0$ is immediate). For (b), since $\mu_1^N = 0 < \mu_2^N$, evaluating $N_{N,<}(W_{d,\alpha}; \mu_k^N) \le k - 1$ gives the forward direction, and taking $k := N_{N,<}(W_{d,\alpha}; z^2) + 1 \ge 2$ gives $z^2 \le \mu_k^N \le ((k - 1) / C_d^{\mathrm{Weyl}})^{2/d}$, yielding $N_{N,<}(W_{d,\alpha}; z^2) \ge C_d^{\mathrm{Weyl}} z^d$. $\square$

# Separation, Bessel reduction, and Robin lifting {#sec.setup}

Let $x = (x_1, \dots, x_d) \in B^d$ be parameterized in spherical coordinates by $x_1 = r \sin\theta_1 \cdots \sin\theta_{d-2}\cos\phi$, $x_2 = r \sin\theta_1 \cdots \sin\theta_{d-2}\sin\phi$, $x_{d+1-s} = r \sin\theta_1 \cdots \sin\theta_{s-1}\cos\theta_s$ ($2 \le s \le d - 2$), and $x_d = r \cos\theta_1$. The Euclidean volume element is $r^{d-1} \bigl(\prod_{s=1}^{d-2} \sin^{d - 1 - s}\theta_s\bigr) dr\, d\theta_1 \cdots d\theta_{d-2}\, d\phi$. Set $\rho := \sqrt{x_1^2 + x_2^2} = r \prod_{s=1}^{d-2} \sin\theta_s$. The entire singular locus of the spherical coordinate chart $\{r = 0\} \cup \bigcup_{s=1}^{d-2} \{\sin\theta_s = 0\}$ coincides with the single codimension-$2$ subspace $\Sigma := \{x \in \mathbb{R}^d : \rho = 0\} = \{x_1 = x_2 = 0\}$.

Define the quadratic forms $Q_D(u) := \int_{W_{d,\alpha}} |\nabla u|^2\,dx$ on $H_0^1(W_{d,\alpha})$ and $Q_N(u) := \int_{W_{d,\alpha}} |\nabla u|^2\,dx$ on $H^1(W_{d,\alpha})$ with ambient $L^2(W_{d,\alpha})$ inner product. Zero extension into $H_0^1(B^d)$ gives compact embedding $H_0^1(W_{d,\alpha}) \hookrightarrow L^2(W_{d,\alpha})$ for every $\alpha \in (0, 2\pi]$. For $H^1(W_{d,\alpha})$, when $\alpha < 2\pi$ the domain is Lipschitz; at $\alpha = 2\pi$, slicing $W_{d, 2\pi}$ along $\phi = 2\pi/3$ and $\phi = 4\pi/3$ into three open Lipschitz subwedges $W_1, W_2, W_3$ embeds $H^1(W_{d,2\pi}) \hookrightarrow \bigoplus_{i=1}^3 H^1(W_i) \hookrightarrow L^2(W_{d,2\pi})$ compactly. Hence both Laplacians have purely discrete spectra accumulating only at $+\infty$.

```{=latex}
\begin{lemma}[Form-domain separation and Bessel spectrum in dimension $d \ge 3$]\label{lem.separation}
Fix $d \ge 3$ and $\alpha \in (0, 2\pi]$, and write $a = \alpha/\pi \in (0, 2]$, $p = d - 1 \ge 2$, and $h = (p - 1)/2 = (d - 2)/2 \ge \frac{1}{2}$. The Dirichlet Laplacian on $H_0^1(W_{d,\alpha})$ and the Neumann Laplacian on $H^1(W_{d,\alpha})$ admit complete orthogonal bases of separated eigenfunctions parameterized by $(k, N) \in \mathcal{I}_\sharp \times \mathbb{Z}_{\ge 0}$, where $\mathcal{I}_D = \mathbb{Z}_{\ge 1}$ and $\mathcal{I}_N = \mathbb{Z}_{\ge 0}$. Each pair $(k, N)$ defines angular degree $\ell = k/a + N \ge 0$ ($\nu := \ell + h \ge \frac{1}{2}$) with angular eigenvalue $\ell(\ell + d - 2)$ and angular multiplicity $\binom{N + p - 2}{p - 2}$, and the positive radial eigenvalues $\Lambda = z^2 > 0$ in each angular channel are the squares of the positive roots $z > 0$ of:
\begin{enumerate}[label=(\alph*)]
\item $J_\nu(z) = 0$ for Dirichlet;
\item $\ell\,J_\nu(z) - z\,J_{\nu + 1}(z) = 0$ for Neumann, together with one constant mode $R \equiv 1$ at $\Lambda = 0$ when $(k, N) = (0, 0)$ ($\ell = 0$, whose positive roots satisfy $J_{h+1}(z) = 0$).
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-separation
label: PROVED
-->

*Proof of Lemma \ref{lem.separation}.* We extend the three-dimensional form-domain separation of [Per26d, Lemma 2.1] inductively across the $p - 1 = d - 2$ polar angles.

*Step 1: Azimuthal and iterated polar Gegenbauer separation.* On $(0, \alpha)$, $-\Phi'' = m^2 \Phi$ has orthogonal (unnormalized) eigenbasis $\sin(k\phi/a)$ ($k \ge 1$) on $H_0^1(0, \alpha)$ and $\cos(k\phi/a)$ ($k \ge 0$) on $H^1(0, \alpha)$, with $m = k/a$. Proceeding inductively from the innermost polar angle $s = d - 2$ outward to $s = 1$, suppose the inner angular block has eigenvalue $\ell_{s+1}(\ell_{s+1} + d - 2 - s)$ with $\ell_{s+1} \ge 0$. Set $\beta_s := d - 1 - s \ge 1$. On $(0, \pi)$ with measure $\sin^{\beta_s}\theta_s\,d\theta_s$, the polar form
$$q_{s, \ell_{s+1}}(Y) := \int_0^\pi \left(|Y'(\theta_s)|^2 + \frac{\ell_{s+1}(\ell_{s+1} + \beta_s - 1)}{\sin^2\theta_s}|Y(\theta_s)|^2\right) \sin^{\beta_s}\theta_s\,d\theta_s$$
has indicial exponents $\ell_{s+1}$ and $-(\ell_{s+1} + \beta_s - 1)$ at $\theta_s \in \{0, \pi\}$ (with logarithmic second branch when $\ell_{s+1} = 0$ and $\beta_s = 1$). Near $\theta_s = 0$, the irregular branch satisfies $|Y'(\theta_s)|^2 \sin^{\beta_s}\theta_s \sim \theta_s^{-2\ell_{s+1} - \beta_s}$ (or $\theta_s^{-1}$ when $\ell_{s+1} = 0, \beta_s = 1$), whose integral diverges; hence finite $H^1$ energy excludes every irregular branch. Writing $x = \cos\theta_s \in (-1, 1)$ and conjugating $Y(\theta_s) = \sin^{\ell_{s+1}}\theta_s\, P(x)$, multiplication by $(1 - x^2)^{\ell_{s+1}/2}$ is an onto unitary isomorphism from $L^2((-1, 1), (1 - x^2)^{\ell_{s+1} + (\beta_s - 1)/2}\,dx)$ to $L^2((-1, 1), (1 - x^2)^{(\beta_s - 1)/2}\,dx)$. Under this conjugation, the polar differential operator becomes the weighted ultraspherical operator with Gegenbauer parameter $\lambda_s := \ell_{s+1} + \frac{\beta_s}{2}$ shifted by the additive constant $\ell_{s+1}(\ell_{s+1} + \beta_s)$. Each polynomial eigenfunction $C_{n_s}^{(\lambda_s)}(\cos\theta_s)$ ($n_s \in \mathbb{Z}_{\ge 0}$) carries ultraspherical eigenvalue $n_s(n_s + 2\lambda_s) = n_s(n_s + 2\ell_{s+1} + \beta_s)$, adding up to the exact total $(\ell_{s+1} + n_s)(\ell_{s+1} + n_s + \beta_s) = \ell_s(\ell_s + \beta_s)$ ($\beta_{s-1} = \beta_s + 1$, $\ell_s := \ell_{s+1} + n_s$). By polynomial density in weighted $L^2$, the orthogonal (unnormalized) functions $\sin^{\ell_{s+1}}\theta_s\, C_{n_s}^{(\lambda_s)}(\cos\theta_s)$ form a complete orthogonal angular family, with weak-eigenfunction status verified in Step 3 without presupposing singular-endpoint self-adjointness. After $p - 1 = d - 2$ polar steps from $\ell_{d-1} = k/a$, we obtain $\ell = \frac{k}{a} + n_1 + \dots + n_{d-2} = \frac{k}{a} + N$ with $N := \sum_{s=1}^{d-2} n_s \in \mathbb{Z}_{\ge 0}$. By stars-and-bars, the number of tuples $(n_1, \dots, n_{p-1}) \in \mathbb{Z}_{\ge 0}^{p-1}$ summing to $N$ is $\binom{N + p - 2}{p - 2}$.

*Step 2: Weighted radial completeness and Bessel spectrum.* For each $\ell \ge 0$, define the closed quadratic form on $(0, 1)$ with weight $r^{d-1}\,dr$:
$$Q_N^{(\ell)}(R) := \int_0^1 \bigl(r^{d-1}|R'(r)|^2 + \ell(\ell + d - 2)r^{d-3}|R(r)|^2\bigr)\,dr, \qquad \|R\|_{\mathrm{rad}}^2 := \int_0^1 r^{d-1}|R(r)|^2\,dr,$$
on $\mathcal{H}_\ell^{(d)} := \{R \in AC_{\mathrm{loc}}((0, 1]) : \|R\|_{\mathrm{rad}}^2 + Q_N^{(\ell)}(R) < \infty\}$, and set $H_{N,\mathrm{rad},\ell}^1 := \mathcal{H}_\ell^{(d)}$. Define the continuous linear radial ramp $\eta_\varepsilon(r) := 0$ on $[0, \varepsilon^2]$, $(r - \varepsilon^2)/(\varepsilon - \varepsilon^2)$ on $[\varepsilon^2, \varepsilon]$, and $1$ on $[\varepsilon, 1]$ for $\varepsilon \in (0, 1/2)$. Its radial energy satisfies $\int_0^1 r^{d-1}|\eta_\varepsilon'(r)|^2\,dr = O(\varepsilon^{d-2}) \to 0$ ($d \ge 3$), so truncating any bounded function (after first taking bounded $L^\infty$ truncations of elements of $\mathcal{H}_0^{(d)}$) by $\eta_\varepsilon$ removes any point condition at $r = 0$. Using normalized spherical measure (or dividing by $|\mathbb{S}^{d-1}|^{1/2}$), $\mathcal{H}_0^{(d)}$ is isometric to the radial subspace of $H^1(B^d)$. For $\ell > 0$, any Cauchy sequence in $\mathcal{H}_\ell^{(d)}$ converges simultaneously in $H^1_{\mathrm{loc}}((0, 1])$, in $L^2((0, 1), r^{d-1}\,dr)$, and in $L^2((0, 1), r^{d-3}\,dr)$, and identifying limits on every compact subannulus shows that $Q_N^{(\ell)}$ is closed on $\mathcal{H}_\ell^{(d)}$; since $H_{N,\mathrm{rad},\ell}^1 = \mathcal{H}_\ell^{(d)}$ agrees with $H^1(1/2, 1)$ near $r = 1$, $R \mapsto R(1)$ is continuous and both $H_{D,\mathrm{rad},\ell}^1 := \{R \in \mathcal{H}_\ell^{(d)} : R(1) = 0\}$ and $H_{N,\mathrm{rad},\ell}^1$ are closed dense form domains. The continuous inclusion $\mathcal{H}_\ell^{(d)} \hookrightarrow \mathcal{H}_0^{(d)}$ composed with Rellich-Kondrachov on $B^d$ makes the embedding $\mathcal{H}_\ell^{(d)} \hookrightarrow L^2((0, 1), r^{d-1}\,dr)$ compact. Each eigenfunction solves $-(r^{d-1} R')' + \ell(\ell + d - 2)r^{d-3} R = z^2 r^{d-1} R$ with $R(1) = 0$ (Dirichlet) or $R'(1) = 0$ (Neumann). At $z = 0$, only $\ell = 0$ Neumann survives ($R \equiv 1$). For $z > 0$, substituting $R(r) = r^{-h} u(r)$ ($h = (d - 2)/2$) gives Bessel's equation of order $\nu = \ell + h \ge \frac{1}{2}$:
$$r^2 u'' + r u' + (z^2 r^2 - \nu^2) u = 0.$$
Near $r = 0$, the irregular branch $Y_\nu(zr)$ gives $R(r) \sim r^{-h - \nu} = r^{-\ell - d + 2}$, whose energy density $r^{d-1}|R'|^2 \sim r^{-2\ell - d + 1}$ diverges for every $\ell \ge 0$ and $d \ge 3$ (since $2\ell + d - 1 \ge 2$). Finite energy thus selects $R(r) = r^{-h} J_\nu(zr)$ uniquely up to scaling. At $r = 1$, Dirichlet gives $J_\nu(z) = 0$, while Neumann gives $R'(1) = -h J_\nu(z) + z J'_\nu(z) = (\nu - h) J_\nu(z) - z J_{\nu+1}(z) = \ell J_\nu(z) - z J_{\nu+1}(z) = 0$ (reducing to $J_{h+1}(z) = 0$ when $\ell = 0$).

*Step 3: Codimension-$2$ capacity cutoff, form membership, and $L^2$ completeness.* Let $\chi_\varepsilon(\rho)$ be the Lipschitz piecewise-smooth cutoff on $W_{d,\alpha}$ equal to $0$ on $\rho \le \varepsilon^2$, equal to $1$ on $\rho \ge \varepsilon$, and equal to $\ln(\rho/\varepsilon^2)/\ln(1/\varepsilon)$ on $\varepsilon^2 < \rho < \varepsilon$. In cylindrical coordinates $(x_1, x_2, x_3, \dots, x_d)$ over $B^d$,
$$\int_{W_{d,\alpha}} |\nabla\chi_\varepsilon|^2\,dx \le \frac{\alpha\,\omega_{d-2}}{\ln(1/\varepsilon)^2}\int_{\varepsilon^2}^\varepsilon \frac{\rho\,d\rho}{\rho^2} = \frac{\alpha\,\omega_{d-2}}{\ln(1/\varepsilon)} \to 0 \qquad (\varepsilon \to 0^+).$$
Since $\rho \ge \varepsilon^2$ implies $r \ge \varepsilon^2$ and $\sin\theta_s \ge \varepsilon^2$ for every $1 \le s \le d - 2$, every regular separated mode $u$ is bounded on $W_{d,\alpha}$ with finite $H^1$ energy: near any pole $\theta_s \in \{0, \pi\}$, positive inner degree $q > 0$ gives polar energy density $O(\theta_s^{2q + \beta_s - 2})$ while $q = 0$ gives vanishing potential and derivative $O(\theta_s)$, and radial energy is integrable near $r = 0$. Hence by dominated convergence and $\|u\nabla\chi_\varepsilon\|_2 \le \|u\|_\infty \|\nabla\chi_\varepsilon\|_2 \to 0$, $\chi_\varepsilon u \to u$ in $H^1(W_{d,\alpha})$. Away from $\Sigma$, every Dirichlet cutoff $\chi_\varepsilon u$ vanishes on $\partial W_{d,\alpha}$ (working in separate one-sided Lipschitz charts along $\phi = 0$ and $\phi = 2\pi$ when $\alpha = 2\pi$ and using zero-trace density), so $u \in H_0^1(W_{d,\alpha})$ by $H^1$ closure. Similarly, for any test function $v \in H^1(W_{d,\alpha})$ (or $H_0^1$), taking bounded truncations $v_M \in L^\infty \cap H^1(W_{d,\alpha})$ and testing against $\chi_\varepsilon v_M$ avoids $\Sigma$ cleanly (treating slit sides separately with zero periodic identification when $\alpha = 2\pi$); integrating by parts and sending $\varepsilon \to 0^+$ then $M \to \infty$ proves that every separated mode is a weak eigenfunction of the corresponding form. Fubini's theorem across the countable $(k, n_1, \dots, n_{d-2})$ product bases establishes $L^2(W_{d,\alpha})$ completeness. $\square$

Next we lift every radial Neumann level strictly into the derivative-zero spectrum of $J'_\nu$ by adding $h |R(1)|^2$ to the radial form, extending [Li26c, Proposition 2.1] (Euclidean balls, discrete half-integer $h = (d-2)/2$) and [Per26d, Lemma 2.2] ($d = 3$, continuous $\ell \ge 0$) to arbitrary $d \ge 3$ and continuous $\ell \ge 0$.

```{=latex}
\begin{lemma}[Strict Robin comparison in dimension $d \ge 3$]\label{lem.robin}
Fix $d \ge 3$ and put $h = (d - 2)/2 \ge \frac{1}{2}$. For every real $\ell \ge 0$ ($\nu = \ell + h \ge \frac{1}{2}$), consider the Robin quadratic form
\[Q_R^{(\ell)}(R) := Q_N^{(\ell)}(R) + h\,|R(1)|^2 \qquad \bigl(R \in H_{N,\mathrm{rad},\ell}^1\bigr).\]
Its eigenvalues $\mu_{\ell, 1}^R < \mu_{\ell, 2}^R < \cdots$ are strictly positive and equal $(j'_{\nu, 1})^2 < (j'_{\nu, 2})^2 < \cdots$, where $0 < j'_{\nu, 1} < j'_{\nu, 2} < \cdots$ are the positive zeros of $J'_\nu(z) = 0$. Moreover, $\mu_{\ell, j}^N < \mu_{\ell, j}^R = (j'_{\nu, j})^2$ strictly for every $j \ge 1$, so for every $z > 0$,
\[\#\{j \ge 1 : \mu_{\ell, j}^N < z^2\} \ge \#\{j \ge 1 : j'_{\nu, j} \le z\}.\]
\end{lemma}
```

<!-- statement
id: lem-robin
label: PROVED
-->

*Proof of Lemma \ref{lem.robin}.* Since $Q_R^{(\ell)}(R) \ge h |R(1)|^2 + \int_0^1 r^{d-1}|R'|^2\,dr$ with $h \ge \frac{1}{2} > 0$, $Q_R^{(\ell)}(R) = 0$ forces $R \equiv 0$, so every Robin eigenvalue is strictly positive. Its natural boundary condition $R'(1) + h R(1) = 0$ evaluated on $R(r) = r^{-h} J_\nu(zr)$ ($z > 0$) reads $(-h J_\nu(z) + z J'_\nu(z)) + h J_\nu(z) = z J'_\nu(z) = 0$, giving $\mu_{\ell, j}^R = (j'_{\nu, j})^2$ for every $j \ge 1$, simple by uniqueness at $r = 0$.

Fix $j \ge 1$ and let $V_j = \mathrm{span}(u_1^R, \dots, u_j^R)$ be the span of the first $j$ orthonormal Robin eigenfunctions. Since $Q_N^{(\ell)}(u) = Q_R^{(\ell)}(u) - h|u(1)|^2$, Courant-Fischer min-max yields a unit maximizer $u_* \in V_j$ satisfying
$$\mu_{\ell, j}^N \le Q_N^{(\ell)}(u_*) = Q_R^{(\ell)}(u_*) - h|u_*(1)|^2 \le \mu_{\ell, j}^R - h|u_*(1)|^2.$$
If $\mu_{\ell, j}^N = \mu_{\ell, j}^R$ held, then $Q_R^{(\ell)}(u_*) = \mu_{\ell, j}^R$ and $u_*(1) = 0$; since $\mu_{\ell, 1}^R < \cdots < \mu_{\ell, j}^R$ are strictly increasing, $u_*$ would be a scalar multiple of $u_j^R$, hence solving the regular radial ODE with $u_*(1) = 0$ and $u_*'(1) + h u_*(1) = 0$, so $u_*(1) = u_*'(1) = 0$ and $u_* \equiv 0$ by Cauchy uniqueness at $r = 1$, a contradiction (abstracted over $\mathbb{Q}$ in Lean 4 as \texttt{robin\_\allowbreak strict\_\allowbreak comparison}). In particular, at $\ell = 0, j = 1$, $\mu_{0, 1}^N = 0 < (j'_{h, 1})^2 = \mu_{0, 1}^R$. $\square$

For $z > 0$, recall the FLPS radial Bessel phase function [FLPS23, Proposition 3.1]
$$G(\nu, z) := \frac{1}{\pi}\Bigl(\sqrt{z^2 - \nu^2} - \nu \arccos\bigl(\nu/z\bigr)\Bigr) \quad (0 \le \nu \le z), \qquad G(\nu, z) := 0 \quad (\nu > z),$$
and its decreasing inverse $X_z(t) : [0, \infty) \to [0, z]$ extended by $X_z(t) = 0$ for $t \ge z/\pi$. For all $\nu \ge \frac{1}{2}$ and $z > 0$, [FLPS23, Proposition 3.1, Eqs. (3.8) and (3.12)] give
$$\#\{j \ge 1 : j_{\nu, j} \le z\} \le \left\lfloor G(\nu, z) + \frac{1}{4} \right\rfloor, \qquad \#\{j \ge 1 : j'_{\nu, j} \le z\} \ge \left\lfloor G(\nu, z) + \frac{3}{4} \right\rfloor.$$
For $p = d - 1 \ge 2$, define $F_p(t) := X_z(t)^p$ and its normalized integral $I_p := z^{-(p+1)} \int_0^{z/\pi} X_z(t)^p\,dt$.

```{=latex}
\begin{lemma}[Convexity of $F_p$ and exact all-dimension Weyl identity]\label{lem.phase}
Fix $z > 0$ and $d \ge 3$ ($p = d - 1 \ge 2$). Then:
\begin{enumerate}[label=(\alph*)]
\item $X_z$ is continuous, nonincreasing, and convex on $[0, \infty)$, and $F_p(t) = X_z(t)^p \in C([0, \infty)) \cap C^1((0, \infty))$ is nonincreasing, nonnegative, and convex on $[0, \infty)$ (identically $0$ on $[z/\pi, \infty)$).
\item Setting $I_p(z) := \int_0^\infty F_p(t)\,dt = I_p z^{p+1}$, we have the exact all-dimension identity
\[I_p = \frac{p!}{2 \cdot 4^{d/2} \Gamma(d/2 + 1)^2}, \qquad \text{so} \qquad \frac{a}{p!} I_p(z) = W_d(z).\]
In particular, $I_2 = \frac{2}{9\pi}$, $I_3 = \frac{3}{64}$, $I_4 = \frac{8}{75\pi}$, and $I_5 = \frac{5}{192}$ (and $I_1 = \frac{1}{8}$).
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-phase
label: PROVED
-->

*Proof of Lemma \ref{lem.phase}.* Convexity of $X_z^p$ with zero extension and the general inverse moment formula follow [Li26c, Eqs. (3.25)-(3.35) and Lemma 3.3] (extending [Per26d, Lemma 4.1] from $d = 3$ to all $d \ge 3$); for completeness we verify the derivative and Beta-Gamma reduction directly. Since $\partial_\nu G(\nu, z) = -\frac{1}{\pi}\arccos(\nu/z) < 0$ is strictly increasing on $[0, z)$ (with $\partial_\nu^2 G = (\pi\sqrt{z^2 - \nu^2})^{-1} > 0$), $X_z$ is continuous, strictly decreasing, and convex on $[0, z/\pi]$ with left derivative $X'_z((z/\pi)^-) = -2 < 0$. Extending by $0$ on $[z/\pi, \infty)$ preserves convexity because the right derivative increases from $-2$ to $0$ at $t = z/\pi$. For $p \ge 2$, $u \mapsto u^p$ is convex and nondecreasing on $[0, \infty)$, so $F_p = X_z^p$ is convex on $[0, \infty)$, and $F'_p(t) = p X_z(t)^{p-1} X'_z(t) \to 0$ as $t \uparrow (z/\pi)^-$, giving $F_p \in C^1((0, \infty)) \cap C([0, \infty))$.

For (b), Tonelli's theorem on the integration rectangle $(t, \nu) \in (0, z/\pi) \times (0, z)$ where $t < G(\nu, z) \iff \nu < X_z(t)$ gives
$$I_p(z) = \int_0^{z/\pi} \left(\int_0^{X_z(t)} p\nu^{p-1}\,d\nu\right) dt = \int_0^z p\nu^{p-1} G(\nu, z)\,d\nu.$$
Integrating by parts twice (using $G(z, z) = 0$, $\arccos(1) = 0$, and substituting $\nu = z\sin\theta$) yields
$$I_p(z) = \frac{1}{\pi}\int_0^z \nu^p \arccos\left(\frac{\nu}{z}\right) d\nu = \frac{1}{\pi(p+1)}\int_0^z \frac{\nu^{p+1}}{\sqrt{z^2 - \nu^2}}\,d\nu = \frac{z^{p+1}}{\pi d} \int_0^{\pi/2} \sin^d\theta\,d\theta.$$
Using the Beta integral $\int_0^{\pi/2} \sin^d\theta\,d\theta = \frac{\sqrt{\pi}\,\Gamma((d+1)/2)}{2\,\Gamma(d/2 + 1)}$ together with Legendre's duplication formula $\Gamma((d+1)/2)\Gamma(d/2 + 1) = \sqrt{\pi}\,d!\,/\,2^d$ gives
$$\frac{I_p}{p!} = \frac{1}{\pi \cdot d!} \frac{\sqrt{\pi}\, \Gamma((d+1)/2)}{2\,\Gamma(d/2 + 1)} = \frac{1}{2 \cdot 2^d \Gamma(d/2 + 1)^2} = \frac{1}{2 \cdot 4^{d/2}\Gamma(d/2 + 1)^2},$$
so $\frac{a}{p!} I_p(z) = W_d(z)$ identically for every $d \ge 3$ (and at $p = 1$, $I_1 = \frac{1}{\pi}\int_0^1 \nu\arccos(\nu)\,d\nu = \frac{1}{2\pi}\int_0^{\pi/2}\sin^2\theta\,d\theta = \frac{1}{8}$). $\square$

# Proof of Theorem 1: All-dimension Dirichlet Pólya {#sec.dirichlet-proof}

For $d \ge 3$ ($p = d - 1 \ge 2$), $a > 0$, and $y \ge 0$, define the Dirichlet angular counting function
$$H_D^{(d)}(y) := \#\Bigl\{(k, n_1, \dots, n_{p-1}) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 0}^{p-1} : \frac{k}{a} + \sum_{s=1}^{p-1} n_s + \frac{p - 1}{2} \le y\Bigr\}.$$
Splitting off the last polar index $j := n_{p-1} \in \mathbb{Z}_{\ge 0}$ and noting that $(k, n_1, \dots, n_{p-2}) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 0}^{p-2}$ requires $\frac{k}{a} + \sum_{s=1}^{p-2} n_s + \frac{p - 2}{2} \le y - \frac{1}{2} - j$ (hence $y - \frac{1}{2} - j \ge 0$ and $0 \le j \le \lfloor y - \frac{1}{2} \rfloor$ whenever $y \ge \frac{1}{2}$, and $H_D^{(d)}(y) = 0$ when $y < \frac{1}{2}$), we obtain the exact dimensional recursion
$$H_D^{(d)}(y) = \sum_{j=0}^{\lfloor y - 1/2 \rfloor} H_D^{(d-1)}\Bigl(y - \frac{1}{2} - j\Bigr) \qquad (d \ge 4,\ y \ge \tfrac{1}{2}).$$

```{=latex}
\begin{lemma}[All-dimension uniform Dirichlet angular bound]\label{lem.dirichlet-angular}
For every dimension $d \ge 3$ ($p = d - 1 \ge 2$), every $a > 0$, and every $y \ge 0$,
\[H_D^{(d)}(y) \le \frac{a}{p!}\, y^p.\]
\end{lemma}
```

<!-- statement
id: lem-dirichlet-angular
label: PROVED
certificate: [results/verify_wedges_all_d.txt]
-->

*Proof of Lemma \ref{lem.dirichlet-angular}.* We induct on $d \ge 3$. The base case $d = 3$ ($p = 2$) is proved in [Per26d, Lemma 3.1]: for $y < \frac{1}{2}$, $H_D^{(3)}(y) = 0 \le \frac{a}{2} y^2$, and for $y \ge \frac{1}{2}$ with $L = y - \frac{1}{2} = M + t$ ($M = \lfloor L \rfloor$, $t \in [0, 1)$),
$$H_D^{(3)}(y) = \sum_{n=0}^{M} \lfloor a(L - n) \rfloor \le a \sum_{n=0}^{M} (L - n) = \frac{a}{2}(M + 1)(M + 2t) = \frac{a}{2}\Bigl(y^2 - \bigl(t - \tfrac{1}{2}\bigr)^2\Bigr) \le \frac{a}{2} y^2.$$

Assume the bound holds in dimension $d - 1 \ge 3$ (with exponent $p - 1 \ge 2$). In dimension $d$, if $0 \le y < \frac{1}{2}$ then $H_D^{(d)}(y) = 0 \le \frac{a}{p!} y^p$. For $y \ge \frac{1}{2}$, put $M := \lfloor y - \frac{1}{2} \rfloor \ge 0$. By the dimensional recursion and the inductive hypothesis,
$$H_D^{(d)}(y) = \sum_{j=0}^{M} H_D^{(d-1)}\Bigl(y - \frac{1}{2} - j\Bigr) \le \frac{a}{(p - 1)!} \sum_{j=0}^{M} \Bigl(y - \frac{1}{2} - j\Bigr)_+^{p-1},$$
where $u_+ := \max(u, 0)$. Because $p - 1 \ge 2$, the function $g(t) := (t_+)^{p-1}$ is convex on all of $\mathbb{R}$ (with continuous nondecreasing derivative $(p - 1)(t_+)^{p-2}$). For each $j \in \{0, \dots, M\}$, the point $y - \frac{1}{2} - j$ is the midpoint of the unit cell $[y - 1 - j, y - j]$, including the truncated bottom cell $j = M$ automatically because $g(t) = 0$ for all $t \le 0$. By Jensen's inequality on every cell $[y - 1 - j, y - j]$,
$$\Bigl(y - \frac{1}{2} - j\Bigr)_+^{p-1} \le \int_{y - 1 - j}^{y - j} (t_+)^{p-1}\,dt = \frac{(y - j)_+^p - (y - 1 - j)_+^p}{p}.$$
Summing from $j = 0$ to $M$ telescopes cleanly:
$$\sum_{j=0}^{M} \Bigl(y - \frac{1}{2} - j\Bigr)_+^{p-1} \le \frac{y^p - (y - M - 1)_+^p}{p} \le \frac{y^p}{p}.$$
Multiplying by $\frac{a}{(p-1)!}$ yields $H_D^{(d)}(y) \le \frac{a}{p!} y^p$. Observe that dropping the integer floors already reduces $H_D^{(d)}(y)/a$ to the continuous sum $B_p(L) := \sum_{N \ge 0} \binom{N + p - 2}{p - 2}(L - N)_+$ ($L := y - h$), which coincides with [FLPS23, Eqs. (7.4)-(7.6)] and [Li26a, Lemma 3.1, Eq. (3.2)] (with $p_{\mathrm{Li}} = p - 1$), already yielding $B_p(L) \le y^p / p!$ (compare also [Per26c, Section 6] on spherical lunes); our midpoint-convexity recursion gives an independent self-contained inductive proof. Notice also that the same cell inequality $p(u - \frac{1}{2})^{p-1} \le (u_+)^p - ((u - 1)_+)^p$ holds purely algebraically over $\mathbb{Q}$ for every $p \ge 3$ and $u \ge \frac{1}{2}$ (by mutual induction on $p$ for $u \ge 1$, direct verification at $p = 3$, and $2^{p-2} \ge p$ for $p \ge 4$ on $\frac{1}{2} \le u < 1$, formalized unconditionally for all $d \ge 3$ in Lean 4 as \texttt{dirichlet\_\allowbreak angular\_\allowbreak bound\_\allowbreak all\_d}). $\square$

*Proof of Theorem \ref{thm.dirichlet}.* Fix any $d \ge 3$, any $\alpha \in (0, 2\pi]$ ($a = \alpha/\pi \in (0, 2]$), and any $\Lambda > 0$, and put $z = \sqrt{\Lambda} > 0$. By Lemma \ref{lem.separation}(a), the FLPS Dirichlet zero bound [FLPS23, Proposition 3.1], and layer-cake summation (\texttt{layer\_cake\_sum} in Lean 4),
$$
\begin{aligned}
N_D(W_{d,\alpha}; z^2) &= \sum_{k=1}^\infty \sum_{N=0}^\infty \binom{N + p - 2}{p - 2} \#\bigl\{j \ge 1 : j_{\nu(k, N), j} \le z\bigr\} \\
&\le \sum_{k=1}^\infty \sum_{N=0}^\infty \binom{N + p - 2}{p - 2} \left\lfloor G\bigl(\nu(k, N), z\bigr) + \frac{1}{4} \right\rfloor = \sum_{j=0}^\infty H_D^{(d)}\Bigl(X_z\bigl(j + \tfrac{3}{4}\bigr)\Bigr).
\end{aligned}
$$
Applying Lemma \ref{lem.dirichlet-angular} at each $y = X_z(j + \frac{3}{4}) \ge 0$ gives
$$N_D(W_{d,\alpha}; z^2) \le \frac{a}{p!} \sum_{j=0}^\infty X_z\bigl(j + \tfrac{3}{4}\bigr)^p = \frac{a}{p!} \sum_{j=0}^\infty F_p\bigl(j + \tfrac{3}{4}\bigr).$$
Because $F_p$ is convex and nonnegative on $[0, \infty)$ (Lemma \ref{lem.phase}(a)) and $j + \frac{3}{4}$ is the midpoint of $[j + \frac{1}{4}, j + \frac{5}{4}] \subset [0, \infty)$, Jensen's inequality on each unit cell gives $F_p(j + \frac{3}{4}) \le \int_{j+1/4}^{j+5/4} F_p(t)\,dt$. Summing over $j \ge 0$ and invoking Lemma \ref{lem.phase}(b) yields strict inequality (since $\frac{a}{p!}\int_0^{1/4} F_p(t)\,dt > 0$ for every $z > 0$):
$$N_D(W_{d,\alpha}; z^2) \le \frac{a}{p!} \int_{1/4}^\infty F_p(t)\,dt < \frac{a}{p!} \int_0^\infty F_p(t)\,dt = \frac{a}{p!} I_p(z) = W_d(z).$$
By Lemma \ref{lem.counting}(a), this establishes Theorem \ref{thm.dirichlet} for all $d \ge 3$, $\alpha \in (0, 2\pi]$, and $\Lambda > 0$. $\square$

# Sharp angular product bound and proof of Theorem 2 {#sec.neumann-proof}

For $d \ge 3$ ($p = d - 1 \ge 2$), $a > 0$, and $y \ge 0$, define the Neumann angular counting function
$$H_N^{(d)}(y) := \#\Bigl\{(k, n_1, \dots, n_{p-1}) \in \mathbb{Z}_{\ge 0}^{p} : \frac{k}{a} + \sum_{s=1}^{p-1} n_s + \frac{p - 1}{2} \le y\Bigr\}.$$
Whenever $y \ge h = (p - 1)/2$, set $L := y - h \ge 0$; grouping tuples by $N = \sum_{s=1}^{p-1} n_s \in \{0, \dots, \lfloor L \rfloor\}$ gives
$$H_N^{(d)}(y) = \sum_{N=0}^{\lfloor L \rfloor} \binom{N + p - 2}{p - 2} \bigl(\lfloor a(L - N) \rfloor + 1\bigr) \qquad (y \ge h),$$
and $H_N^{(d)}(y) = 0$ for $0 \le y < h$. Define the rising angular product $P_p(L) := \prod_{i=0}^{p-1} (L + i)$ and the constant
$$C_p := \frac{p(p^2 - 1)}{24}.$$
Notice $C_2 = \frac{1}{4}$, $C_3 = 1$, $C_4 = \frac{5}{2}$, and $C_5 = 5$ for $d = 3, 4, 5, 6$.

```{=latex}
\begin{lemma}[Sharp uniform Neumann angular product bound]\label{lem.neumann-angular}
Fix $d \ge 3$ ($p = d - 1 \ge 2$) and $a > 0$. Then:
\begin{enumerate}[label=(\alph*)]
\item For every $y \ge h = (p - 1)/2$ ($L = y - h \ge 0$),
\[\frac{p!}{a} H_N^{(d)}(y) \ge p! \sum_{N=0}^{\lfloor L \rfloor} \binom{N + p - 2}{p - 2}(L - N) \ge P_p(L) = \prod_{i=0}^{p-1}(L + i).\]
\item For every $y \ge 0$,
\[\frac{p!}{a} H_N^{(d)}(y) \ge y^p - C_p\, y^{p-2}, \qquad C_p = \frac{p(p^2 - 1)}{24}.\]
Furthermore, $C_p$ is sharp uniformly in $a \in (0, 2]$: no smaller constant and no positive $y^{p-1}$ correction term can hold uniformly as $y \to \infty$ at $a = 1$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-neumann-angular
label: PROVED
certificate: [results/verify_wedges_all_d.txt]
-->

*Proof of Lemma \ref{lem.neumann-angular}.* For (a), using $\lfloor u \rfloor + 1 > u$ for each $N \in \{0, \dots, M\}$ ($M := \lfloor L \rfloor$, $t := L - M \in [0, 1)$) gives
$$\frac{p!}{a} H_N^{(d)}(y) > p! \sum_{N=0}^{M} \binom{N + p - 2}{p - 2}(L - N) =: S_p(L) = p!\, B_p(L),$$
where $B_p(L) = F_d^{\mathrm{FLPS}}(y)$ coincides with [FLPS23, Eqs. (7.4)-(7.6)] and [Li26a, Lemma 3.1, Eq. (3.2)] (compare [Per26c, Section 6] for the spherical-lune analog). Observe two independent proofs that $S_p(L) \ge P_p(L)$ for all $L \ge 0$. First, by two hockey-stick summations at integer $L = M \in \mathbb{Z}_{\ge 0}$, $\sum_{N=0}^M \binom{N+p-2}{p-2}(M - N) = \sum_{k=0}^{M-1} \binom{k+p-1}{p-1} = \binom{M+p-1}{p} = P_p(M)/p!$. Since $S_p(M + t)$ is affine linear on $t = L - M \in [0, 1]$ and agrees with $P_p$ at both endpoints $M$ and $M + 1$ (the $N = M + 1$ summand vanishes at $L = M + 1$), convexity of $P_p$ on $[0, \infty)$ forces $S_p(L) \ge P_p(L)$. Second, starting at $p = 2$ from $2 B_2(L) = P_2(L) + t(1 - t) \ge P_2(L)$, the telescoping identity $P_{p+1}(x) - P_{p+1}(x - 1) = (p + 1) P_p(x)$ together with $P_{p+1}(t - 1) \le 0$ ($t \in [0, 1)$) yields both $B_{p+1}(L) = \sum_{j=0}^{\lfloor L \rfloor} B_p(L - j) \ge P_{p+1}(L)/(p+1)!$ directly by induction on $p \ge 2$ and, starting from the $d = 3$ base $2 H_N^{(3)}(y)/a \ge 2 B_2(L) \ge P_2(L)$, the restricted recursion for $d \ge 4$ and $L \ge 0$,
$$H_N^{(d)}(y) = \sum_{j=0}^{\lfloor L \rfloor} H_N^{(d-1)}\Bigl(y - \frac{1}{2} - j\Bigr)$$
(dropping the omitted tail $j > \lfloor L \rfloor$ where $y - \frac{1}{2} - j < h_{d-1}$ and $H_N^{(d-1)} = 0$), proving $p! H_N^{(d)}(y)/a \ge P_p(L)$ inductively for all $d \ge 3$ (formalized unconditionally in Lean 4 as \texttt{neumann\_\allowbreak product\_\allowbreak bound\_\allowbreak all\_d}).

For (b), when $0 \le y < h = (p - 1)/2$, note that $C_p - h^2 = \frac{(p-1)(p-2)(p-3)}{24} \ge 0$ for every $p \ge 2$, so $y^2 < h^2 \le C_p$ and hence $y^p - C_p y^{p-2} \le 0 \le \frac{p!}{a} H_N^{(d)}(y)$. For $y \ge h$ ($L = y - h \ge 0$), the centered rising-product inequality $P_p(L) \ge y^p - C_p y^{p-2}$ with exact constant $C_p = \frac{p(p^2-1)}{24}$ is proved in [FLPS26b, Appendix B, Lemma B.2, Eq. (B.4)] (set $n = p$, $x = L - 1 \ge -1$, $\Pi_n(x) = P_p(L)$, center $y$, and $\alpha_n = C_p$; compare also the Euclidean-ball variant [Li26c, Eqs. (3.9)-(3.16)] with $A_p = p(p-1)(p-2)/24$). Writing $L + i = y + (i - h)$ pairs symmetric offsets $u_r := h - r \in [0, h] \subset [0, y]$ around $y$ via
$$P_p(L) = y^p \prod_{r} \left(1 - \frac{u_r^2}{y^2}\right) \ge y^p \left(1 - \sum_r \frac{u_r^2}{y^2}\right) = y^p - y^{p-2} \sum_r u_r^2, \qquad \sum_r u_r^2 = \frac{p(p^2 - 1)}{24} = C_p.$$
Our contribution in Lemma \ref{lem.neumann-angular} is transferring [FLPS26b, Lemma B.2] to the continuous-aperture wedge count $H_N^{(d)}(y)/a$, covering the subthreshold range $0 \le y < h$ unconditionally, and proving optimality for the floor staircase: fix $a = 1$ and each integer $M \ge 1$, set $Y := M + h$, and send $y = Y - \delta \uparrow Y^-$ ($\delta \downarrow 0^+$). Since the $N = M$ summand has $L - M = -\delta < 0$ while every $0 \le N \le M - 1$ satisfies $\lfloor M - \delta - N \rfloor + 1 = M - N$, we obtain
$$\lim_{y \uparrow Y^-} \frac{p!}{a} H_N^{(d)}(y) = p! \sum_{N=0}^{M-1} \binom{N + p - 2}{p - 2}(M - N) = P_p(M) = Y^p - C_p Y^{p-2} + O(Y^{p-4})$$
as $M \to \infty$ (exact for $p = 2, 3$ and achieved cleanly along $y_M = Y - M^{-4}$), showing $(Y^p - P_p(M))/Y^{p-2} \to C_p$ and ruling out any smaller constant or any positive $y^{p-1}$ term uniformly in $a \in (0, 2]$. $\square$

*Proof of Theorem \ref{thm.neumann}.* For $d = 3$, Theorem \ref{thm.neumann} is established in our companion three-dimensional study [Per26d]. We now prove Theorem \ref{thm.neumann} for $d \in \{4, 5, 6\}$ across all $\alpha \in (0, 2\pi]$ and $z = \sqrt{\Lambda} > 0$ via three contiguous regimes: $(0, 7]$, $[7, 16]$, and $[16, \infty)$.

## Regime 1: Small frequencies ($z \in (0, 7]$, $d \in \{4, 5, 6\}$) {#sec.neumann-small}

Fix $d \in \{4, 5, 6\}$ ($p = d - 1 \in \{3, 4, 5\}$, $h = (d - 2)/2$), $\alpha \in (0, 2\pi]$, and $z \in (0, 7]$. Extending the integer-channel radial power trial [Li26c, Eqs. (5.64)-(5.65)] and [Li26b, Eq. (5.18)] as well as the continuous-$(\ell, d=3)$ argument [Per26d, Section 5.2], consider $R_\ell(r) := r^\ell \in H_{N,\mathrm{rad},\ell}^1$ for any real $\ell = \frac{k}{a} + N \ge 0$:

- At $\ell = 0$ ($(k, N) = (0, 0)$), $R_0 \equiv 1$ has $\mu_{0, 1}^N = 0 < z^2$ strictly for every $z > 0$.
- For every real $\ell > 0$,
  $$\frac{Q_N^{(\ell)}(R_\ell)}{\|R_\ell\|_{\mathrm{rad}}^2} = \frac{\int_0^1 \bigl(r^{d-1}(\ell r^{\ell-1})^2 + \ell(\ell + d - 2)r^{d-3} r^{2\ell}\bigr)\,dr}{\int_0^1 r^{2\ell + d - 1}\,dr} = \frac{\ell(2\ell + d - 2)/(2\ell + d - 2)}{1/(2\ell + d)} = \ell(2\ell + d)$$
  (\texttt{radial\_\allowbreak trial\_\allowbreak quotient\_\allowbreak identity\_\allowbreak all\_d} in Lean 4). Because $R_\ell'(1) = \ell > 0$ violates the natural Neumann boundary condition $R'(1) = 0$, Rayleigh-Ritz yields the strict inequality $\mu_{\ell, 1}^N < \ell(2\ell + d)$.

Both cases contribute at least one eigenvalue strictly below $z^2$ whenever $\ell(2\ell + d) \le z^2$. Let $L_d(z) > 0$ be the unique positive root of $T_d(L) := L(2L + d) = z^2$, namely $L_d(z) = \frac{-d + \sqrt{d^2 + 8 z^2}}{4}$. Every angular channel $(k, N) \in \mathbb{Z}_{\ge 0}^2$ with $\ell = \frac{k}{a} + N \le L_d(z)$ (equivalently $\nu = \ell + h \le L_d(z) + h$) contributes at least one Neumann eigenvalue strictly below $z^2$ (multiplying by $\binom{N + p - 2}{p - 2}$). By Lemma \ref{lem.neumann-angular}(a) at $y = L_d(z) + h$,
$$N_{N,<}(W_{d,\alpha}; z^2) \ge H_N^{(d)}\bigl(L_d(z) + h\bigr) \ge \frac{a}{p!} P_p\bigl(L_d(z)\bigr).$$
To compare $\frac{a}{p!} P_p(L)$ with $W_d(z) = \frac{a}{p!} I_p z^d = \frac{a}{p!} I_p T_d(L)^{d/2}$, differentiate $\ln\bigl(P_p(L)/T_d(L)^{d/2}\bigr)$ with respect to $L > 0$:
$$\frac{d}{dL} \ln\left(\frac{P_p(L)}{T_d(L)^{d/2}}\right) = -\frac{d\,T_d'(L) P_p(L) - 2\,T_d(L) P_p'(L)}{2\,T_d(L) P_p(L)}.$$
Expanding the numerator polynomial $M_d(L) := d\,T_d'(L) P_p(L) - 2\,T_d(L) P_p'(L)$ explicitly (\texttt{mono\_\allowbreak poly\_\allowbreak d4\_\allowbreak pos}, \texttt{mono\_\allowbreak poly\_\allowbreak d5\_\allowbreak pos}, \texttt{mono\_\allowbreak poly\_\allowbreak d6\_\allowbreak pos} in Lean 4) gives strictly positive coefficients for every $L > 0$:
$$
\begin{aligned}
M_4(L) &= 4 L^4 + 16 L^3 + 24 L^2 + 16 L > 0, \\
M_5(L) &= 4 L^5 + 33 L^4 + 102 L^3 + 151 L^2 + 90 L > 0, \\
M_6(L) &= 4 L^6 + 56 L^5 + 300 L^4 + 800 L^3 + 1080 L^2 + 576 L > 0.
\end{aligned}
$$
Hence $L \mapsto P_p(L)/T_d(L)^{d/2}$ is strictly decreasing on $(0, \infty)$, so its minimum on $z \in (0, 7]$ occurs at $z = 7$. Since $T_4(41/10) = 50.02 > 49$, $T_5(39/10) = 49.92 > 49$, and $T_6(37/10) = 49.58 > 49$, we have $L_4(7) < \frac{41}{10}$, $L_5(7) < \frac{39}{10}$, and $L_6(7) < \frac{37}{10}$ (\texttt{small\_\allowbreak z\_\allowbreak L\_\allowbreak ub\_\allowbreak d4}, \texttt{small\_\allowbreak z\_\allowbreak L\_\allowbreak ub\_\allowbreak d5}, \texttt{small\_\allowbreak z\_\allowbreak L\_\allowbreak ub\_\allowbreak d6} in Lean 4). Evaluating the endpoint ratios (using $\pi > 3$ for $I_4 = \frac{8}{75\pi} < \frac{8}{225}$ in $d = 5$) yields
$$\frac{P_3(41/10)}{I_3 T_4(41/10)^2} = \frac{2720}{2501} \approx 1.087565 > 1, \qquad \frac{P_4(39/10)^2}{(8/225)^2 T_5(39/10)^5} \approx 1.544315 > 1, \qquad \frac{P_5(37/10)}{I_5 T_6(37/10)^3} \approx 1.611208 > 1$$
(\texttt{neumann\_\allowbreak small\_\allowbreak z\_\allowbreak bound\_\allowbreak d4}, \texttt{neumann\_\allowbreak small\_\allowbreak z\_\allowbreak bound\_\allowbreak d5}, \texttt{neumann\_\allowbreak small\_\allowbreak z\_\allowbreak bound\_\allowbreak d6} in Lean 4; at the exact root $L_d(7)$, the 50-digit values are approximately $1.0992658$, $1.3165216$, and $1.6257951$). Thus $N_{N,<}(W_{d,\alpha}; z^2) > W_d(z)$ for every $z \in (0, 7]$, $\alpha \in (0, 2\pi]$, and $d \in \{4, 5, 6\}$.

## Regime 2: Intermediate frequencies ($z \in [7, 16]$, $d \in \{4, 5, 6\}$) {#sec.neumann-intermediate}

Fix $d \in \{4, 5, 6\}$, $\alpha \in (0, 2\pi]$, and $z \in [7, 16]$. Combining Lemma \ref{lem.separation}(b), Lemma \ref{lem.robin}, the FLPS $J'_\nu$ bound [FLPS23, Proposition 3.1], and layer-cake summation (\texttt{layer\_cake\_sum} in Lean 4) gives
$$N_{N,<}(W_{d,\alpha}; z^2) \ge \sum_{j=0}^{\lfloor z/\pi - 1/4 \rfloor} H_N^{(d)}\Bigl(X_z\bigl(j + \tfrac{1}{4}\bigr)\Bigr) \ge \sum_{j=0}^{4} H_N^{(d)}\Bigl(X_z\bigl(j + \tfrac{1}{4}\bigr)\Bigr),$$
where any index $j \le 4$ with $j + \frac{1}{4} > z/\pi$ contributes $0$ (consistent with $X_z(j + \frac{1}{4}) = 0$ and $H_N^{(d)}(0) = 0$).

Recall the integrated $\arccos$ bound (following [Li26b, Lemma 5.3 and Appendix B.1] for arbitrary admissible $t$, and [Per26d, Section 5.1] in $d = 3$): for $\nu \in [0, z]$, writing $\theta = \arccos(\nu/z) \in [0, \pi/2]$ gives $1 - \nu/z = 2\sin^2(\theta/2) \le \theta^2/2$, so $\arccos(\nu/z) \ge \sqrt{2(1 - \nu/z)}$, and integrating $\partial_s G(s, z) = -\frac{1}{\pi}\arccos(s/z)$ from $\nu$ to $z$ yields $G(\nu, z) \ge \frac{2\sqrt{2}}{3\pi\sqrt{z}}(z - \nu)^{3/2}$. For any $t = j + \frac{1}{4} \in (0, z/\pi)$, setting $\nu = X_z(t)$ gives
$$X_z\bigl(j + \tfrac{1}{4}\bigr) \ge z - c\bigl((4j + 1)^2 z\bigr)^{1/3}, \qquad c := \left(\frac{3\pi}{8\sqrt{2}}\right)^{2/3}, \quad c^3 = \frac{9\pi^2}{128} < \left(\frac{89}{100}\right)^3$$
(\texttt{c\_\allowbreak cube\_\allowbreak rational\_\allowbreak bound} in Lean 4, using $\pi < 22/7$). Note that if $j + \frac{1}{4} \ge z/\pi$, then $z \le \pi(j + \frac{1}{4}) < \frac{3\pi}{2\sqrt{2}}(j + \frac{1}{4}) = c^{3/2}(4j + 1)$, so $z - \frac{89}{100}((4j+1)^2 z)^{1/3} < 0$. Consequently, setting
$$L_j(z) := \max\Bigl(0,\ z - \frac{89}{100}\bigl((4j + 1)^2 z\bigr)^{1/3} - h\Bigr),$$
we have $L_j(z) = 0$ whenever $X_z(j + \frac{1}{4}) < h$ (since $P_p(0) = 0$ for $p \ge 2$) and $L_j(z) \le X_z(j + \frac{1}{4}) - h$ whenever $X_z(j + \frac{1}{4}) \ge h$. By Lemma \ref{lem.neumann-angular}(a),
$$N_{N,<}(W_{d,\alpha}; z^2) \ge \frac{a}{p!} \sum_{j=0}^{4} P_p\bigl(L_j(z)\bigr).$$
Partition $[7, 16]$ into $90$ subintervals $[z_i, z_{i+1}]$ with $z_i = i/10$ ($70 \le i \le 159$, $z_{160} = 16$). Because $N_{N,<}(W_{d,\alpha}; z^2)$ is nondecreasing in $z$ while $W_d(z) = \frac{a}{p!} I_p z^d$ is increasing (alternatively, $z \mapsto z - b z^{1/3} - h$ has derivative exceeding $2/3$ wherever positive), for every $z \in [z_i, z_{i+1}]$ it suffices to verify
$$\sum_{j=0}^{4} P_p\bigl(L_j(z_i)\bigr) > I_p^{\mathrm{ub}} z_{i+1}^d,$$
where $I_3^{\mathrm{ub}} = \frac{3}{64}$, $I_4^{\mathrm{ub}} = \frac{8}{75 \cdot 3.1415}$ (using $\pi > 3.1415$), and $I_5^{\mathrm{ub}} = \frac{5}{192}$, with cube roots rounded upward to $10^{-4}$ (allowing equality, e.g. at $i = 80, j = 0$ where $(80 \cdot 1/10)^{1/3} = 2$). Exhaustive exact computer-assisted verification in both pure-Python rational arithmetic and zero-libm strict C99 256-bit arithmetic certifies every one of the $90$ subintervals strictly above
$$1.17859 \quad (d = 4),\qquad 1.18342 \quad (d = 5),\qquad 1.03426 \quad (d = 6).$$
Hence $N_{N,<}(W_{d,\alpha}; z^2) > W_d(z)$ for all $z \in [7, 16]$, $\alpha \in (0, 2\pi]$, and $d \in \{4, 5, 6\}$.

## Regime 3: Large frequencies ($z \ge 16$, $d \in \{4, 5, 6\}$) {#sec.neumann-large}

Fix $d \in \{4, 5, 6\}$ ($p = d - 1 \in \{3, 4, 5\}$), $\alpha \in (0, 2\pi]$, and $z \ge 16$. Put $M := \lfloor z/\pi - \frac{1}{4} \rfloor + 1 \ge 5$, so $F_p(M + \frac{1}{4}) = 0$ and $F_{p-2}(t) := X_z(t)^{p-2}$ is nonnegative and nonincreasing on $[0, \infty)$. Applying Lemma \ref{lem.robin}, the FLPS $J'_\nu$ bound, layer-cake summation, and Lemma \ref{lem.neumann-angular}(b) at every $y = X_z(j + \frac{1}{4}) \ge 0$ ($0 \le j < M$) yields
$$N_{N,<}(W_{d,\alpha}; z^2) \ge \sum_{j=0}^{M-1} H_N^{(d)}\Bigl(X_z\bigl(j + \tfrac{1}{4}\bigr)\Bigr) \ge \frac{a}{p!}\left(\sum_{j=0}^{M-1} F_p\bigl(j + \tfrac{1}{4}\bigr) - C_p \sum_{j=0}^{M-1} F_{p-2}\bigl(j + \tfrac{1}{4}\bigr)\right).$$

To bound the main sum from below, apply convexity of $F_p$ (Lemma \ref{lem.phase}(a), paralleling [Li26c, Corollary 3.4] on unit cells paired with the tightened initial-chord bound on $[0, \frac{1}{4}]$ proved in [Per26d, Section 5.1]):
$$\int_0^{1/4} F_p(t)\,dt \le \frac{z^p + F_p(1/4)}{8}, \qquad \int_{j + 1/4}^{j + 5/4} F_p(t)\,dt \le \frac{F_p(j + 1/4) + F_p(j + 5/4)}{2} \quad (0 \le j < M).$$
Summing over $j = 0, \dots, M - 1$ (\texttt{neumann\_\allowbreak trapezoid\_\allowbreak sum\_\allowbreak ge\_\allowbreak all\_d} in Lean 4) using $F_p(M + \frac{1}{4}) = 0$ gives
$$\sum_{j=0}^{M-1} F_p\bigl(j + \tfrac{1}{4}\bigr) - I_p z^d \ge \frac{3 F_p(1/4) - z^p}{8}.$$
To bound the angular deficit sum from above (\texttt{neumann\_\allowbreak sum\_\allowbreak deficit\_\allowbreak ub} in Lean 4), separate $j = 0$ ($F_{p-2}(1/4) \le z^{p-2}$) and bound each $j \ge 1$ by the unit integral of the nonincreasing function $F_{p-2}$ over $[j - \frac{3}{4}, j + \frac{1}{4}]$:
$$\sum_{j=0}^{M-1} F_{p-2}\bigl(j + \tfrac{1}{4}\bigr) \le z^{p-2} + \sum_{j=1}^{M-1} \int_{j - 3/4}^{j + 1/4} F_{p-2}(t)\,dt \le z^{p-2} + \int_0^\infty F_{p-2}(t)\,dt = z^{p-2} + I_{p-2} z^{p-1}.$$

For each $d \ge 4$ ($p = d - 1$) and $z \ge 16$, define the angular-deficit and normalized-margin functions
$$D_d(z) := C_p\left(\frac{1}{z^2} + \frac{I_{p-2}}{z}\right), \qquad \Phi_d(z) := \frac{3 (X_z(1/4)/z)^p - 1}{8} - D_d(z), \qquad \widetilde{\Phi}_d(z) := \frac{3(1 - 0.89\, z^{-2/3})^p - 1}{8} - D_d(z)$$
(at $d = 3$, [Per26d, Lines 307-329] gives the equivalent unnormalized surplus and penalty, whose normalized ratio we denote locally by $D_3(z) := (z/\pi + \tfrac{3}{4})/(4 z^2)$ and $\Phi_3(z) := \tfrac{3(X_z(1/4)/z)^2 - 1}{8} - D_3(z)$). Combining both estimates above yields
$$\frac{1}{z^p}\left[\sum_{j=0}^{M-1}\Bigl(F_p\bigl(j + \tfrac{1}{4}\bigr) - C_p F_{p-2}\bigl(j + \tfrac{1}{4}\bigr)\Bigr) - I_p z^d\right] \ge \Phi_d(z) \ge \widetilde{\Phi}_d(z).$$
By the $j = 0$ phase estimate from Section \ref{sec.neumann-intermediate}, $X_z(1/4)/z \ge 1 - c\, z^{-2/3}$ with rational upper bound $c = (3\pi/(8\sqrt{2}))^{2/3} < 0.89$ and $16^{2/3} = 256^{1/3} > \frac{317}{50}$ (since $(317/50)^3 = 31855013/125000 = 254.840104 < 256$), giving $1 - 0.89 \cdot 16^{-2/3} > 1 - \frac{89/100}{317/50} = \frac{545}{634} \approx 0.859621$. Replacing $I_{p-2}$ by upper bounds $I_1^{\mathrm{ub}} = \frac{1}{8}$, $I_2^{\mathrm{ub}} = \frac{2}{27}$ ($\pi > 3$), and $I_3^{\mathrm{ub}} = \frac{3}{64}$, both $\frac{3(1 - 0.89\, z^{-2/3})^p - 1}{8}$ and $-C_p(z^{-2} + I_{p-2}^{\mathrm{ub}} z^{-1})$ are strictly increasing in $z$ on $[16, \infty)$. Substituting $545/634$ yields positive rational lower bounds holding throughout $[16, \infty)$:
$$\Phi_4(16) > 0.101487 > 0, \qquad \Phi_5(16) > 0.058427 > 0, \qquad \Phi_6(16) > 0.016842 > 0.$$
Thus $N_{N,<}(W_{d,\alpha}; z^2) > W_d(z)$ for all $z \ge 16$, $\alpha \in (0, 2\pi]$, and $d \in \{4, 5, 6\}$. Combining Regimes 1-3 with Lemma \ref{lem.counting}(b) completes the proof of Theorem \ref{thm.neumann}. $\square$

Table 1 summarizes the numerical margins across dimensions $d \in \{3, 4, 5, 6\}$: the analytic small-frequency radial trial ratios at the transition roots, the certified 90-subinterval exact rational minima over $[7, 16]$, the rational large-frequency lower bounds at $z = 16$, and numerically sampled slit-ball ($\alpha = 2\pi$) eigenvalue counts at $z = 18$.

| $d$ | $p = d - 1$ | $C_p$ | $z \le 7$ ratio at $7$ | $[7, 16]$ min ratio | $z \ge 16$ margin LB | Slit-ball $N_D$ ($z=18$) | Slit-ball $N_{N,<}$ ($z=18$) |
|:---:|:---:|---:|---:|---:|---:|:---:|:---:|
| $3$ | $2$ | $1/4$ | $1.061648^*$ | $1.122521$ | $0.146399^*$ | $321$ | $526$ |
| $4$ | $3$ | $1$ | $1.099265$ | $1.178591$ | $0.101487$ | $1{,}126$ | $2{,}291$ |
| $5$ | $4$ | $5/2$ | $1.316521$ | $1.183424$ | $0.058427$ | $3{,}187$ | $8{,}085$ |
| $6$ | $5$ | $5$ | $1.625795$ | $1.034267$ | $0.016842$ | $7{,}454$ | $25{,}033$ |

: Analytic small-frequency lower-bound ratios at actual roots (50-digit values at $z = 7$, and $z = 6$ for $d = 3$ from [Per26d]), certified exact rational $[7, 16]$ 90-subinterval minima, and further rational lower bounds at $z \ge 16$ obtained with $545/634$ and upper moment bounds (all truncated to 6 decimals), alongside numerical 25-digit root-finding slit-ball ($\alpha = 2\pi$) counts at $z = 18$ ($\Lambda = 324$) across $d \in \{3, 4, 5, 6\}$. $^*$For $d = 3$, the companion 3D proof [Per26d] transitions at $z = 6$, giving truncated ratio $1.061648$ at $z = 6$ and rational lower bound $0.146399 < (3(545/634)^2 - 1)/8 - (16/3.1415 + 3/4)/(4 \cdot 256)$ at $z = 16$.

Between Table 1 and the asymptotic high-frequency regime, Figure \ref{fig.margins} illustrates both the seamless stitching of the three analytic and certified Neumann lower-bound regimes for $d \in \{4, 5, 6\}$ (together with the $d = 3$ companion bound switching at $z = 6$) across $z \in [3, 30]$ and numerically sampled slit-ball ($\alpha = 2\pi$) Dirichlet and Neumann eigenvalue ratios for $d \in \{3, 4, 5, 6\}$.

![Neumann proof margins across regimes and numerically sampled slit-ball Weyl ratios for dimensions three to six. Panel (a) plots the aperture-uniform lower-bound ratio relative to $W_d(z)$ across $z \in [3, 30]$: solid curves for $d = 4, 5, 6$ show Regime I ($z \in (0, 7]$, radial trial), Regime II ($z \in [7, 16]$, five-level phase bound), and Regime III ($z \ge 16$, convex trapezoid minus angular deficit), all staying strictly above the dashed Weyl line $1.0$, alongside the dashed $d = 3$ companion lower bound switching at $z = 6$. Panel (b) plots numerically sampled slit-ball ($\alpha = 2\pi$) ratios $N_{N,<}/W_d \ge 1$ (solid) and $N_D/W_d \le 1$ (dash-dotted) from 25-digit sign-change root finding up to $z = 18$ ($\Lambda = 324$).](figures/fig1_neumann_regime_margins.pdf){#fig.margins}

<!-- audio-description
Two-panel vector plot. Panel (a) shows aperture-uniform lower-bound ratios relative to W_d(z) versus frequency parameter z from 3 to 30 across dimensions d = 3 (dashed blue switching at z = 6) and d = 4, 5, 6 (solid orange, green, vermilion) over shaded regions for Regime I (0, 7], Regime II [7, 16], and Regime III [16, infinity), all strictly above the horizontal dashed line 1.0. Panel (b) shows numerically sampled slit-ball (alpha = 2*pi) ratios versus z from 4 to 18 for d = 3, 4, 5, 6: solid Neumann curves remain above 1.0 and dash-dotted Dirichlet curves remain below 1.0.
-->

Panel (a) of Figure \ref{fig.margins} shows the aperture-uniform lower bounds remaining strictly above $1.0$ across both transition seams $z = 7$ and $z = 16$, while in panel (b) the sampled slit-ball ratios fluctuate across the sampled frequency range, with Neumann ratios staying above $1.0$ and Dirichlet ratios staying below $1.0$. Together these bounds close Theorem \ref{thm.neumann} uniformly for every opening angle $\alpha \in (0, 2\pi]$ in dimensions three to six.

# Verification {#sec.verify}

```{=latex}
\begingroup\sloppy
```

Theorem \ref{thm.dirichlet} is proved purely analytically for every $d \ge 3$, and Regimes 1 and 3 of Theorem \ref{thm.neumann} are proved purely analytically for $d \in \{4, 5, 6\}$ (as is the imported $d = 3$ companion theorem [Per26d] switching at $z = 6$ without computer assistance); Regime 2 ($z \in [7, 16]$ for $d = 4, 5, 6$) uses an exhaustive finite exact computer-assisted rational check over 90 subintervals. Within a layered verification boundary, the pure ordered-field arithmetic, exact rational floor helpers, the full unconditional all-dimension Dirichlet midpoint-convexity recursion \texttt{dirichlet\_\allowbreak angular\_\allowbreak bound\_\allowbreak all\_d} (every $d \ge 3$), the full unconditional all-dimension Neumann rising-product recursion \texttt{neumann\_\allowbreak product\_\allowbreak bound\_\allowbreak all\_d} (every $d \ge 3$) and sharp $C_p = p(p^2 - 1)/24$ polynomial inequalities for $d = 3, 4, 5, 6$, the all-dimension radial trial quotient identity, the explicit positive small-frequency monotonicity polynomials and $z \le 7$ rational endpoint bounds for $d = 4, 5, 6$ (conditional on rational root equations and monotonicity hypothesis), and the $z \ge 16$ rational surplus versus deficit inequalities for $d = 4, 5, 6$ (conditional on rational $\pi$, cube-root, and phase hypotheses, with conditional master assembly theorems) are verified in a standalone zero-Mathlib, zero-sorry, zero-native-decide Lean 4.36.0 library (53 audited declarations in \texttt{AxiomsCheck.lean}, 93 total public theorems, standard axioms propext, Classical.choice, and Quot.sound only, verified by the Lean kernel and leanchecker). Real-valued extensions, tuple bijections, the $M \to \infty$ optimality limit, Sobolev and Gegenbauer completeness, Bessel zero phase inequalities [FLPS23, Proposition 3.1], convexity of $F_p$, real logarithm differentiation, real $z^{1/3}$ and $\pi$, and intermediate $[7, 16]$ enumeration remain in prose in Sections \ref{sec.setup} through \ref{sec.neumann-proof} and in the executable certificates below.

Independently, a zero-libm strict C99 exact 256-bit integer certifier (compiled without the math library under strict C99 flags with FMA contraction disabled) certifies all 90 intermediate subintervals $[i/10, (i+1)/10]$ on $[7, 16]$ strictly against the 5-decimal lower thresholds ($1.12252, 1.17859, 1.18342, 1.03426$) for $d = 3, 4, 5, 6$, small-frequency and large-frequency boundary overlaps, and paired sabotage controls, producing byte-identical certification and sabotage outputs with zero FMA instructions across GCC 15.2.0 (at optimization levels O0, O1, O2, O3, plus O1 with AddressSanitizer and UndefinedBehaviorSanitizer) and Clang 21.1.8 (at O0, O2, and O3; archived in \texttt{results/c99\_dual\_compiler.txt}). In parallel, a pure-Python rational and 50-digit \texttt{mpmath} verifier checks 980 exact grid evaluations (945 distinct $(d, a, y)$ triples across $d = 3..7$, with recursion verified directly for $d \le 6, y \le 4$), identical 5-decimal thresholds on $[7, 16]$, Weyl integrals, Robin monotonicity across 6 radial orders, 6 paired single-target sabotage controls (matching baseline and broken predicates on identical evaluations, with S5 comparing a rational surrogate threshold at $d = 6$ and $d = 7$), and a separate finite-grid 25-digit heuristic sign-change spectral probe across 5,507 probe evaluations for 7 opening angles $\alpha \in [10^{-4}, 2\pi]$ up to $z = 18$ ($\Lambda = 324$, seams $z = 7, 16$; heuristic numerical probe without validated zero enclosures).

```{=latex}
\endgroup
```

# Scope and consequences {#sec.scope}

Theorems \ref{thm.dirichlet} and \ref{thm.neumann} apply to $d$-dimensional solid spherical wedges $W_{d,\alpha} \subset B^d$ across all continuous opening angles $\alpha \in (0, 2\pi]$ (including the slit ball $\alpha = 2\pi$ with independent cut faces along one meridian half-hyperplane) and all spectral thresholds $\Lambda > 0$: Dirichlet Pólya holds in every dimension $d \ge 3$, and aperture-uniform Neumann Pólya (under the strict counting convention $N_{N,<}$) holds in dimensions $d \in \{3, 4, 5, 6\}$. Both inequalities hold strictly at every $\Lambda > 0$.

For Neumann Pólya, terminating Theorem \ref{thm.neumann} at $d = 6$ reflects our choice of unified regime breakpoints $(7, 16)$, not an intrinsic barrier of the elementary method. Because $C_p = p(p^2 - 1)/24$ grows cubically in $p = d - 1$ ($C_6 = \frac{35}{4}$ at $d = 7$) while $(1 - 0.89\, z^{-2/3})^p$ shrinks with $p$ at fixed $z = 16$, keeping the $(7, 16)$ partition fixed fails at $d = 7$: directly at $z = 16$, since $\sqrt{1 - 0.87^2} < 0.494$ and $\arccos(0.87) > 0.52$, we have $G(0.87 \cdot 16, 16) < \frac{1}{4}$ (numerically $\approx 0.226560$), so $X_{16}(1/4)/16 < 0.87$ and $(3 \cdot 0.87^6 - 1)/8 < 0.03761$; subtracting the positive angular deficit $D_7(16) > \frac{35}{4}\bigl(\frac{1}{256} + \frac{8}{16 \cdot 75 \cdot (22/7)}\bigr)$ (using $I_4 = 8/(75\pi)$ and $\pi < 22/7$) gives $\Phi_7(16) < -0.015 < 0$ unconditionally (more precisely $\Phi_7(16) \approx -0.024735$ and $\widetilde{\Phi}_7(16) \approx -0.026211$), while at $z = 7$ the five-level intermediate lower bound with $0.89$ evaluates to approximately $0.914815 < 1.0$. Shifting to larger dimension-adapted breakpoints (for instance $(0, 9]$, $[9, 20]$, $[20, \infty)$ for $d = 7$) allows the same five-level and single-trapezoid proof to close further individual dimensions. Closing all dimensions $d \ge 3$ uniformly at once faces the asymptotic transition scale $z \asymp p^{3/2}$: under $z = K p^{3/2}$, $(1 - c\, z^{-2/3})^p \to e^{-c K^{-2/3}}$ while $C_p(z^{-2} + I_{p-2} z^{-1}) = O(K^{-1})$, so large fixed $K$ already keeps the quadratic-deficit large-frequency margin positive as $p \to \infty$, leaving the intermediate transition up to $z \asymp p^{3/2}$ as the uniform-dimension frontier. Multi-angle polyhedral cones and non-pure Robin boundary conditions on the meridian faces also lie outside the present scope.

# Code and data {#sec.code-data .unnumbered}

The code and data are archived at https://github.com/mik-tf/solid-spherical-wedges-all-dimension-polya (DOI: 10.5281/zenodo.25774944).

Verification scripts (exact C99 certifier \texttt{code/\allowbreak verify\_\allowbreak wedges\_\allowbreak all\_d.c}, build driver \texttt{code/\allowbreak run\_c99.sh}, Python verifier \texttt{code/\allowbreak verify\_\allowbreak wedges\_\allowbreak all\_d.py}, and runner \texttt{code/\allowbreak run\_all.py}), figure generator (\texttt{figures/\allowbreak make\_\allowbreak figures.py}), standalone Lean 4.36.0 project (\texttt{lean/}), archived logs (\texttt{results/}), manifest (\texttt{results/\allowbreak SHA256SUMS}), and the plain-language companion (\texttt{intro/\allowbreak intro.md}) accompany this manuscript; see also the companion three-dimensional study [Per26d]. Running \texttt{OMP\_NUM\_THREADS=1} \texttt{python3} \texttt{code/\allowbreak run\_all.py} reproduces all C99, exact rational, 50-digit \texttt{mpmath}, spectral-probe, and sabotage certificates, and running \texttt{lake build}, \texttt{lake env lean AxiomsCheck.lean}, and \texttt{lake env leanchecker SphericalWedgesAllD} inside \texttt{lean/} reproduces the Lean 4 audit.

# Acknowledgements {#sec.acknowledgements .unnumbered}

We are grateful to N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher for their foundational Bessel-phase framework and higher-dimensional ball theorems [FLPS23; FLPS26b], Y. Li for the ball and spherical-shell Robin comparisons, quarter-step layer-cake arrangements, and integrated phase estimates [Li26a; Li26b; Li26c], G. Dai and Y. Sun [DS26], and P. Freitas, J. Mao, I. Salavessa, J. S. Dowker, M. Bakr, and S. Amari [Dow11; FMS25; FS26; BA25] for related spectral geometry, and acknowledge George Pólya's classical conjecture [Pol54; Pol61].

# Use of AI {#sec.use-of-ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, Lean 4 formalization, C99 and Python verification code, and independent review.

# References {#sec.references .unnumbered}

```{=latex}
\begingroup\sloppy
```

- **[BA25]** M. Bakr, S. Amari, *Quantum Mechanics in a Spherical Wedge: Complete Solution and Implications for Angular Momentum Theory*, arXiv:2512.17558 (2025).
- **[Dow11]** J. S. Dowker, *Spherical Casimir pistons*, Class. Quantum Grav. **28** (2011), 155018, doi:10.1088/0264-9381/28/15/155018, arXiv:1102.1946.
- **[DS26]** G. Dai, Y. Sun, *Pólya's conjecture for Neumann eigenvalues of annuli*, arXiv:2610.05146 (2026).
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. (2026), doi:10.1112/jlms.70425, arXiv:2505.21737.
- **[FLPS26b]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for higher-dimensional Neumann balls*, arXiv:2607.29305 (2026).
- **[FMS25]** P. Freitas, J. Mao, I. Salavessa, *Pólya-type inequalities on spheres and hemispheres*, Ann. Inst. Fourier (Grenoble) **75** (2025), no. 3, 979-1051, doi:10.5802/aif.3657, arXiv:2204.07277.
- **[FS26]** P. Freitas, I. Salavessa, *Spherical n-lunes: billiards and eigenvalues*, arXiv:2608.09557 (2026).
- **[Li26a]** Y. Li, *Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli*, arXiv:2610.27707 (2026).
- **[Li26b]** Y. Li, *Pólya's conjecture for Neumann eigenvalues of spherical shells*, arXiv:2610.31464 (2026).
- **[Li26c]** Y. Li, *Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls*, arXiv:2607.25958 (2026).
- **[Per26a]** M. Perreault, *The Sharp Pólya Radius for Geodesic Caps: Dirichlet and Neumann on the Two-Sphere, Dirichlet on the Three-Sphere*, doi:10.5281/zenodo.25571429 (2026).
- **[Per26b]** M. Perreault, *Sharp Neumann Pólya Radii, Equatorial Trapping, and Dimensional Phase Transitions on Geodesic Spherical Caps*, doi:10.5281/zenodo.25645555 (2026).
- **[Per26c]** M. Perreault, *Continuous-Angle Spherical Lune Pólya Classification Through Dimension 15 and Universal Neumann Pólya*, companion manuscript (commit 250741eb6, 2026).
- **[Per26d]** M. Perreault, *All-Frequency Dirichlet and Neumann Pólya Conjecture for All Three-Dimensional Solid Spherical Wedges*, companion manuscript (commit c6d54ee9c, 2026).
- **[Pol54]** G. Pólya, *Mathematics and Plausible Reasoning*, Vol. I-II, Princeton University Press, 1954.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.

```{=latex}
\endgroup
```
