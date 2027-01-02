# Reproducing the article

[Published paper](README.md) · [TeX source](P01v4.tex) · [Version DOI](https://doi.org/10.5281/zenodo.25673753)

## Scope

The prescribed-means bound is optimized over joint laws. Attainment at a finite frequency for a given law is a separate question.

## Building the PDF

The bibliography is included in the source. Use pdfLaTeX with AMS packages, mathtools, geometry, hyperref and microtype. Install Latin Modern for papers using the lmodern package. The published PDF was built with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). The following commands run three passes in a temporary directory, using the release timestamp and a trailer identifier derived from the source.

```sh
set -eu
build=$(mktemp -d)
cp P01v4.tex "$build/"
(
  cd "$build"
  export SOURCE_DATE_EPOCH=1798848000 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -jobname=P01v4 -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -recorder '\pdftrailerid{<2863268cb1ba826b600d4c478862e433><0ba5496cb305ea0c541f1c42cf2011a5>}\input{P01v4.tex}'
  done
  sha256sum P01v4.tex P01v4.pdf
)
```

Check the final log for unresolved references and the output for 30 pages. The [file manifest](materials.json) includes the SHA-256 values for the distributed PDF and source. Package and font versions can affect the PDF bytes.

## Lean 4

Two [auxiliary lemmas](../../formal/ProductMoments/README.md#p01) are supplied with a statement map and build instructions. The analytic proofs in the article cover the full results.
