# Makefile for kernel-checking the Lean 4 formalization of Saari's conjecture for four equal masses

SHELL := /bin/bash
LEAN_DIR := lean

# Auto-detect lake on PATH, ~/.elan/bin, or ~/.local/bin
LAKE := $(shell command -v lake 2>/dev/null || \
	( [ -x "$$HOME/.elan/bin/lake" ] && echo "$$HOME/.elan/bin/lake" ) || \
	( [ -x "$$HOME/.local/bin/lake" ] && echo "$$HOME/.local/bin/lake" ))

# All Lean sources: the root module and every file below Saari/, at any depth.
LEAN_SOURCES := $(LEAN_DIR)/Saari.lean $(shell find $(LEAN_DIR)/Saari -name '*.lean' | sort)
PYTHON ?= python3

# The audited theorems are listed in $(LEAN_DIR)/Saari/Audit.lean (`#print axioms` lines).

.DEFAULT_GOAL := lean-verify

.PHONY: help check-lake lean lean-verify lean-build lean-cache \
        lean-sorry-check lean-axioms lean-purity lean-light lean-stats \
        lean-definitions lean-conservation lean-d0 lean-collinear lean-pillars \
        lean-mass-strata lean-surface-rank1 lean-jetflow lean-spine \
        lean-clean lean-rebuild lean-build-limited \
        lean-doppio lean-nanoda lean-con-leche lean-checkers

help:
	@echo "Saari Planar Four-Body (four equal masses) — Lean 4 Verification Makefile"
	@echo ""
	@echo "Primary targets:"
	@echo "  make               Build all Lean 4 modules, check 0 sorry/custom axioms, and verify kernel axioms"
	@echo "  make lean-verify   Alias for default full Lean 4 kernel + axiom audit"
	@echo "  make lean-build    Compile the Saari Lean 4 library (lake build)"
	@echo "  make lean-cache    Download precompiled Mathlib v4.35.0 oleans (run once on a fresh clone)"
	@echo "  make lean-axioms   Build, then audit kernel axioms of the theorems listed in lean/Saari/Audit.lean"
	@echo "  make lean-purity   Source scan + axiom audit, without building (library must be built)"
	@echo "  make lean-light    Build only the supporting modules (minutes, < 4 GB); no certificate modules"
	@echo "NOTE: the full build needs a large-memory machine and hours of CPU; see lean/README.md."
	@echo "  make lean-rebuild  Clean Saari build artifacts and re-verify from scratch against Mathlib"
	@echo "  make lean-build-limited MEM=24  Full build within a memory budget in GiB"
	@echo "  make lean-checkers Check the built proof with Doppio, nanoda and con-leche, one after the other"
	@echo "  make lean-doppio   Check the built proof with Doppio (x86-64 Linux)"
	@echo "  make lean-nanoda   Check the built proof with nanoda"
	@echo "  make lean-con-leche  Check the built proof with con-leche"
	@echo "  make lean-stats    Print module line counts across lean/"
	@echo "  make lean-clean    Remove Saari build outputs (preserves downloaded Mathlib cache)"
	@echo ""
	@echo "Single-module targets:"
	@echo "  make lean-definitions   Build Saari.Definitions"
	@echo "  make lean-conservation  Build Saari.Conservation"
	@echo "  make lean-d0            Build Saari.DimensionZero"
	@echo "  make lean-collinear     Build Saari.Collinear"
	@echo "  make lean-pillars       Build Saari.AlgebraicPillars"
	@echo "  make lean-mass-strata   Build Saari.MassStrata"
	@echo "  make lean-surface-rank1 Build Saari.SurfaceAndRankOne"
	@echo "  make lean-jetflow       Build Saari.JetFlow"
	@echo "  make lean-spine         Build Saari.Spine"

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

# The same library, one `lake build <Module>` at a time within MEM GiB (for machines with about 30 GB of RAM).
MEM ?= 24
lean-build-limited: check-lake
	LAKE="$(LAKE)" $(PYTHON) "$(LEAN_DIR)/scripts/build_limited.py" --mem $(MEM) "$(LEAN_DIR)"

# Export the built proof and check it with another proof checker; see verification/proof-checkers.md.
lean-doppio lean-nanoda lean-con-leche: check-lake
	PATH="$(dir $(LAKE)):$$PATH" verification/checkers/run.sh $(@:lean-%=%)

lean-checkers: check-lake
	for c in doppio nanoda con-leche; do PATH="$(dir $(LAKE)):$$PATH" verification/checkers/run.sh $$c || exit 1; done

# Supporting modules only (no certificate-heavy module): what hosted CI can build.
lean-light: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Definitions Saari.Conservation Saari.DimensionZero \
		Saari.Collinear Saari.AlgebraicPillars Saari.MassStrata Saari.SurfaceAndRankOne Saari.JetFlow \
		Saari.Spine Saari.EqualMassDimBound Saari.EqualMassHaar

lean-definitions: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Definitions

lean-conservation: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Conservation

lean-d0: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.DimensionZero

lean-collinear: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Collinear

lean-pillars: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.AlgebraicPillars

lean-mass-strata: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.MassStrata

lean-surface-rank1: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.SurfaceAndRankOne

lean-jetflow: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.JetFlow

lean-spine: check-lake
	cd "$(LEAN_DIR)" && "$(LAKE)" build Saari.Spine

lean-sorry-check:
	@echo "==> Scanning all Lean sources (every subdirectory) for 'sorry', 'admit', 'native_decide', 'axiom' ..."
	@$(PYTHON) "$(LEAN_DIR)/scripts/purity_scan.py" "$(LEAN_DIR)"

lean-axioms: lean-build
	@echo "==> Auditing kernel axiom dependencies of the headline theorems ($(LEAN_DIR)/Saari/Audit.lean) ..."
	@LAKE="$(LAKE)" $(PYTHON) "$(LEAN_DIR)/scripts/audit_axioms.py" "$(LEAN_DIR)"

# Purity gate without a build (assumes the library is built): source scan + axiom audit.
lean-purity: check-lake lean-sorry-check
	@LAKE="$(LAKE)" $(PYTHON) "$(LEAN_DIR)/scripts/audit_axioms.py" "$(LEAN_DIR)"

lean-stats:
	@wc -l $(LEAN_SOURCES) | sort -n | tail -n 40
	@echo "$(words $(LEAN_SOURCES)) Lean files"

lean-clean:
	@echo "==> Cleaning Saari build outputs ($(LEAN_DIR)/.lake/build) ..."
	rm -rf "$(LEAN_DIR)/.lake/build"

lean-rebuild: lean-clean lean-verify

lean-verify: lean-build lean-sorry-check lean-axioms
	@echo "==> Lean 4 verification succeeded (no sorry/admit/native_decide/axiom in the sources; audited theorems use only propext, Classical.choice, Quot.sound)."
