export SOURCE_DATE_EPOCH = 1798444800
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check constants
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build main.tex
	cp build/main.pdf paper/erasures-wide.pdf

check:
	python3 -B check.py

constants:
	python3 -B constants.py
