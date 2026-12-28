PYTHON ?= python3
LATEX ?= pdflatex
BIBTEX ?= bibtex
OUT := build
PAPER := $(OUT)/grid-research-report-v2.pdf
TEXFLAGS := -file-line-error -interaction=nonstopmode -halt-on-error -no-shell-escape
export PYTHONDONTWRITEBYTECODE=1

.PHONY: paper test verify reproduce full integrity
paper:
	mkdir -p $(OUT)
	cp -R paper/. $(OUT)/
	cd $(OUT) && $(LATEX) $(TEXFLAGS) main.tex > pass1.txt
	cd $(OUT) && $(BIBTEX) main
	cd $(OUT) && $(LATEX) $(TEXFLAGS) main.tex > pass2.txt
	cd $(OUT) && $(LATEX) $(TEXFLAGS) main.tex > pass3.txt
	cd $(OUT) && $(LATEX) $(TEXFLAGS) main.tex > pass4.txt
	! grep -E 'undefined references|undefined citations|multiply defined|Overfull|Rerun to get' $(OUT)/main.log
	cp $(OUT)/main.pdf $(PAPER)
	@echo "$(PAPER)"

test verify reproduce:
	$(PYTHON) scripts/run.py $@ $(ONLY)

full: reproduce
	$(PYTHON) code/Cyclic/run.py full --jobs 2

integrity:
	$(PYTHON) scripts/integrity.py
