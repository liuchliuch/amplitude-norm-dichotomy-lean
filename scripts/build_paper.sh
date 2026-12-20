#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
name=amplitude-norm-dichotomy
out=.lake/paper
mkdir -p "$out"

latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
  -outdir="$out" "Paper/$name.tex"

# Inspect the last pass. Cross-references can be unresolved on an initial pass.
if grep -E '(^!|LaTeX Warning:|Package .* Warning:|Overfull \\[hv]box|Underfull \\[hv]box|pdfTeX warning)' "$out/$name.log"; then
  echo "Please inspect the final LaTeX log at $out/$name.log" >&2
  exit 1
fi
cp "$out/$name.pdf" "Paper/$name.pdf"
printf 'Built Paper/%s.pdf\n' "$name"
