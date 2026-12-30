PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := solid-spherical-wedges-all-dimension-polya.pdf
PUBLIC_INPUTS := README.md Makefile PROVENANCE.md paper.md $(PAPER_PDF) \
	intro/intro.md intro/intro.pdf intro/figures/fig1_higher_dim_wedge_polya.pdf \
	figures/make_figures.py figures/fig1_neumann_regime_margins.pdf \
	code/requirements.txt code/verify_wedges_all_d.c code/run_c99.sh code/c99_certify_record.txt code/verify_wedges_all_d.py code/run_all.py \
	lean/AxiomsCheck.lean lean/SphericalWedgesAllD.lean lean/lakefile.toml lean/lean-toolchain lean/lake-manifest.json \
	lean/SphericalWedgesAllD/Basic.lean lean/SphericalWedgesAllD/DirichletAllD.lean \
	lean/SphericalWedgesAllD/NeumannProduct.lean lean/SphericalWedgesAllD/SmallZ.lean \
	lean/SphericalWedgesAllD/LargeZ.lean lean/SphericalWedgesAllD/Assembly.lean \
	results/c99_certify.txt results/c99_dual_compiler.txt results/verify_wedges_all_d.txt \
	results/mpmath_crosscheck.txt results/verify_sabotage.txt results/lean_check.txt results/boundary_scan.txt

.PHONY: all c99 check mpmath scan sabotage figures pdf lean sums verify-sums clean

all: c99 check mpmath scan sabotage figures pdf

c99:
	@mkdir -p results
	bash code/run_c99.sh > results/c99_certify.txt || { rm -f results/c99_certify.txt; exit 1; }
	@tail -n 6 results/c99_certify.txt

check:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges_all_d.py --exact > results/verify_wedges_all_d.txt || { rm -f results/verify_wedges_all_d.txt; exit 1; }
	@tail -n 3 results/verify_wedges_all_d.txt

mpmath:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges_all_d.py --mpmath > results/mpmath_crosscheck.txt || { rm -f results/mpmath_crosscheck.txt; exit 1; }
	@tail -n 3 results/mpmath_crosscheck.txt

scan:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges_all_d.py --scan > results/boundary_scan.txt || { rm -f results/boundary_scan.txt; exit 1; }
	@tail -n 3 results/boundary_scan.txt

sabotage:
	@mkdir -p results
	$(PYTHON) -I code/verify_wedges_all_d.py --sabotage > results/verify_sabotage.txt || { rm -f results/verify_sabotage.txt; exit 1; }
	@tail -n 3 results/verify_sabotage.txt

figures:
	$(PYTHON) -I figures/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.pdf)
	$(MDTEXPDF) convert --read-metadata $< $@ < /dev/null

intro/intro.pdf: intro/intro.md $(wildcard intro/figures/*.pdf)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf < /dev/null

lean:
	cd lean && lake build && lake env lean AxiomsCheck.lean && ulimit -s unlimited && lake env leanchecker SphericalWedgesAllD

sums:
	printf '%s\n' $(PUBLIC_INPUTS) | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
