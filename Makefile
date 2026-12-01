# Makefile for kernel-checking the Lean 4 formalization of The Impossible Dance (Saari N=4)

SHELL := /bin/bash
LEAN_DIR := lean

# Auto-detect lake on PATH, ~/.elan/bin, or ~/.local/bin
LAKE := $(shell command -v lake 2>/dev/null || \
	( [ -x "$$HOME/.elan/bin/lake" ] && echo "$$HOME/.elan/bin/lake" ) || \
	( [ -x "$$HOME/.local/bin/lake" ] && echo "$$HOME/.local/bin/lake" ))

LEAN_SOURCES := $(LEAN_DIR)/Saari.lean $(wildcard $(LEAN_DIR)/Saari/*.lean)

THEOREMS := \
	Saari.saariConjecturePlanar_iff_complex \
	Saari.relativeEquilibrium_of_J_eq_K \
	Saari.equal_mass_K_ge_54 \
	Saari.relativeEquilibrium_of_constant_distances \
	Saari.planarGram_square_obstruction \
	Saari.square_jet_rigidity \
	Saari.surface_divisor_forces_equal_masses \
	Saari.equal_mass_curve_r4_contradiction \
	Saari.finite_triangle_cubic_root_exclusion \
	Saari.saari_planar_four_equal_mass_of_positive_dim \
	Saari.saari_planar_four_body_of_positive_dim

.DEFAULT_GOAL := lean-verify

.PHONY: help check-lake lean lean-verify lean-build lean-cache \
        lean-sorry-check lean-axioms lean-stats \
        lean-definitions lean-conservation lean-d0 lean-pillars lean-spine \
        lean-clean lean-rebuild

help:
	@echo "Saari Planar Four-Body — Lean 4 Verification Makefile"
	@echo ""
	@echo "Primary targets:"
	@echo "  make               Build all Lean 4 modules, check 0 sorry/custom axioms, and verify kernel axioms"
	@echo "  make lean-verify   Alias for default full Lean 4 kernel + axiom audit"
	@echo "  make lean-build    Compile the Saari Lean 4 library (lake build)"
	@echo "  make lean-cache    Download precompiled Mathlib v4.33.1 oleans (run once on a fresh clone)"
	@echo "  make lean-axioms   Print and audit kernel axioms of all flagship theorems"
	@echo "  make lean-rebuild  Clean Saari build artifacts and re-verify from scratch against Mathlib"
	@echo "  make lean-stats    Print module line counts across lean/"
	@echo "  make lean-clean    Remove Saari build outputs (preserves downloaded Mathlib cache)"
	@echo ""
	@echo "Single-module targets:"
	@echo "  make lean-definitions   Build Saari.Definitions"
	@echo "  make lean-conservation  Build Saari.Conservation"
	@echo "  make lean-d0            Build Saari.DimensionZero"
	@echo "  make lean-pillars       Build Saari.AlgebraicPillars"
	@echo "  make lean-spine          Build Saari.Spine"

check-lake:
	@if [ -z "$(LAKE)" ]; then \
		echo "Error: 'lake' (Lean 4 build tool) not found on PATH, ~/.elan/bin, or ~/.local/bin." >&2; \
		echo "Install elan via: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2; \
		exit 1; \
	fi
	@echo "==> Using lake: $(LAKE) ($$($(LAKE) --version | head -n 1))"

lean: lean-verify

lean-cache: check-lake
	@echo "==> Fetching precompiled Mathlib cache in $(LEAN_DIR)/ ..."
	cd "$(LEAN_DIR)" && "$(LAKE)" exe cache get

lean-build: check-lake
	@echo "==> Kernel-compiling Saari Lean 4 library ..."
	cd "$(LEAN_DIR)" && "$(LAKE)" build

lean-definitions: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Definitions

lean-conservation: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Conservation

lean-d0: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.DimensionZero

lean-pillars: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.AlgebraicPillars

lean-spine: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Spine

lean-sorry-check:
	@echo "==> Scanning Lean sources for forbidden 'sorry', 'admit', or custom 'axiom' declarations ..."
	@python3 -c 'import glob, pathlib, re, sys; files = ["$(LEAN_DIR)/Saari.lean"] + sorted(glob.glob("$(LEAN_DIR)/Saari/*.lean")); strip = lambda s: re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S)); bad = [(f, t) for f in files for t in ("sorry", "admit", "axiom") if re.search(rf"\b{t}\b", strip(pathlib.Path(f).read_text(encoding="utf-8")))]; sys.exit(f"FAIL: Forbidden tokens: {bad}") if bad else print(f"OK: 0 sorry, 0 admit, 0 custom axiom declarations across {len(files)} Lean files.")'

lean-axioms: lean-build
	@echo "==> Auditing kernel axiom dependencies of flagship theorems ..."
	@OUT=$$( { \
		echo "import Saari"; \
		for thm in $(THEOREMS); do \
			echo "#print axioms $$thm"; \
		done; \
	} | ( cd "$(LEAN_DIR)" && "$(LAKE)" env lean --stdin ) 2>&1 ); \
	echo "$$OUT"; \
	printf "%s\n" "$$OUT" | python3 -c 'import re, sys; allowed = {"propext", "Classical.choice", "Quot.sound"}; txt = sys.stdin.read(); sys.exit("FAIL: sorryAx found!") if "sorryAx" in txt else None; lines = [l for l in txt.splitlines() if "depends on axioms:" in l]; sys.exit(f"FAIL: Expected $(words $(THEOREMS)) axiom lines, got {len(lines)}") if len(lines) != $(words $(THEOREMS)) else None; bad = [(l, {a.strip() for a in re.search(r"\[(.*)\]", l).group(1).split(",") if a.strip()} - allowed) for l in lines if re.search(r"\[(.*)\]", l)]; bad = [(l, ex) for l, ex in bad if ex]; sys.exit(f"FAIL: Non-standard axioms: {bad}") if bad else print(f"OK: All {len(lines)} flagship theorems depend strictly on standard Lean axioms {sorted(allowed)}.")'

lean-stats:
	@wc -l $(LEAN_SOURCES)

lean-clean:
	@echo "==> Cleaning Saari build outputs ($(LEAN_DIR)/.lake/build) ..."
	rm -rf "$(LEAN_DIR)/.lake/build"

lean-rebuild: lean-clean lean-verify

lean-verify: lean-build lean-sorry-check lean-axioms
	@echo "==> Lean 4 verification succeeded (0 sorry, 0 custom axioms)."
