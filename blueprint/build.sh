#!/usr/bin/env bash
# The PDF, in blueprint/numerical_analysis.pdf. Fails on any LaTeX error and on any undefined or repeated label.
# It works in a folder of its own, since an editor may compile the same file in src/ at the same time.
set -euo pipefail
cd "$(dirname "$0")/src"; out=../../.lake/blueprint; mkdir -p $out
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=$out print.tex > $out/run.txt 2>&1 ||
  { grep -E "^[^ ]+:[0-9]+: |^!" $out/run.txt || tail -20 $out/run.txt; echo "LaTeX: failed"; exit 1; }
if grep -E "LaTeX Warning: (Reference|Citation|Label|There were)" $out/print.log; then echo "LaTeX: wrong labels"; exit 1; fi
cp $out/print.pdf ../numerical_analysis.pdf
echo "LaTeX: $(tr -d "\n" < $out/print.log | grep -oP "Output written on .*?\(\K[0-9]+ pages")"
