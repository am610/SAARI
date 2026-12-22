TEX := human_ai_pipeline.tex
BUILD_DIR := $(HOME)/Library/Caches/latex-build/saari-human-ai-pipeline
PHONE := $(BUILD_DIR)/human_ai_pipeline_phone.pdf

.PHONY: pdf
pdf: $(PHONE)
	python3 ../../manuscript/overview/tools/build_pdf.py "$(TEX)" -pdf "$(BUILD_DIR)"
	python3 export_svg.py human_ai_pipeline.pdf "$(PHONE)"

$(PHONE): $(TEX) Makefile
	mkdir -p "$(BUILD_DIR)"
	pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$(BUILD_DIR)" \
		-jobname=human_ai_pipeline_phone '\def\phonefigure{1}\input{$(TEX)}'
