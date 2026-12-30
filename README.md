# All-Dimension Pólya Inequalities for Solid Spherical Wedges: Dirichlet for Every Dimension and Aperture-Uniform Neumann in Dimensions Three to Six

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25774944.svg)](https://doi.org/10.5281/zenodo.25774944)

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774944](https://doi.org/10.5281/zenodo.25774944). Preprint. CC BY 4.0.*

Purely analytical proof of the all-frequency Dirichlet Pólya inequality across every space dimension $d \ge 3$ and every continuous opening angle $\alpha \in (0, 2\pi]$, together with the aperture-uniform strict Neumann Pólya inequality in dimensions $d \in \{3, 4, 5, 6\}$, on solid spherical wedges $W_{d,\alpha} \subset B^d$.

## Main results

- **All-dimension Dirichlet Pólya (Theorem 1):** For every $d \ge 3$, every $\alpha \in (0, 2\pi]$, and every $\Lambda > 0$,
  $$N_D(W_{d,\alpha}; \Lambda) \le W_d(\sqrt{\Lambda}) = \frac{\alpha\, \Lambda^{d/2}}{2\pi \cdot 4^{d/2}\Gamma(d/2 + 1)^2}.$$
- **Aperture-uniform Neumann Pólya (Theorem 2):** For every $d \in \{3, 4, 5, 6\}$, every $\alpha \in (0, 2\pi]$ (including the slit ball $\alpha = 2\pi$ with independent cut faces), and every $\Lambda > 0$,
  $$N_{N,<}(W_{d,\alpha}; \Lambda) \ge W_d(\sqrt{\Lambda}) = \frac{\alpha\, \Lambda^{d/2}}{2\pi \cdot 4^{d/2}\Gamma(d/2 + 1)^2}.$$

## Contents

- `solid-spherical-wedges-all-dimension-polya.pdf` and `paper.md`: the research paper.
- `intro/`: plain-English companion introduction (`intro.md`, `intro.pdf`) and figure (`intro/figures/fig1_higher_dim_wedge_polya.pdf`).
- `figures/`: manuscript figure (`fig1_neumann_regime_margins.pdf`) and `figures/make_figures.py`.
- `code/`: zero-libm strict C99 256-bit exact certifier (`verify_wedges_all_d.c`, `run_c99.sh`), pure-Python exact rational, 50-digit `mpmath`, finite-grid 5,507-probe spectral scan, and paired sabotage verifier (`verify_wedges_all_d.py`), and `run_all.py`.
- `lean/`: standalone zero-`sorry` Lean 4.36.0 library (`lean/SphericalWedgesAllD/`, `lean/AxiomsCheck.lean`, 53 audited declarations).
- `results/`: verification outputs (`c99_certify.txt`, `c99_dual_compiler.txt`, `verify_wedges_all_d.txt`, `mpmath_crosscheck.txt`, `verify_sabotage.txt`, `lean_check.txt`, `boundary_scan.txt`) and `results/SHA256SUMS`.
- `PROVENANCE.md`: timeline, model-family provenance, unformalized-prose inventory, and authorship record.

## Verification

```bash
make c99        # zero-libm strict C99 certifier (-O0 == -O2 == -O3 == ASan+UBSan, FMA=0)
make check      # exact rational certificates (--exact -> results/verify_wedges_all_d.txt)
make mpmath     # 50-digit mpmath cross-checks (--mpmath -> results/mpmath_crosscheck.txt)
make scan       # finite-grid 5,507-probe heuristic Bessel scan (--scan -> results/boundary_scan.txt)
make sabotage   # paired controls and 6/6 sabotage suite (--sabotage -> results/verify_sabotage.txt)
make figures    # redraws vector PDF figures
make pdf        # builds both PDFs via mdtexpdf
make lean       # runs lake build, AxiomsCheck.lean, and leanchecker
```

## Licenses

The manuscripts and figures are under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean formalization are under the MIT License (`LICENSE`).
