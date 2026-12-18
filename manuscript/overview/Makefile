TEX := saari-overview.tex
ENGINE := -pdf
BUILD_DIR := $(HOME)/Library/Caches/latex-build/saari-overview

.PHONY: pdf
pdf:
	python3 tools/build_pdf.py "$(TEX)" "$(ENGINE)" "$(BUILD_DIR)"
