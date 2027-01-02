# Reproducing the article

[Published paper](README.md) · [TeX source](P53v1.tex) · [Version DOI](https://doi.org/10.5281/zenodo.25673778)

## Scope

For means in (0, 1) below saturation, the full analytic germ at the left contact determines even an unknown finite dimension. The finite derivative bound assumes known dimension. For fixed d ≥ 3 the full disk does not identify the interior profile. For d = 2 the centre and radius determine the unordered pair, even at the boundary.

## Dependencies

- [P01 v4](https://doi.org/10.5281/zenodo.25673753)

## Building the PDF

The bibliography is included in the source. Use pdfLaTeX with AMS packages, mathtools, geometry, hyperref and microtype. Install Latin Modern for papers using the lmodern package. The published PDF was built with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). The following commands run three passes in a temporary directory, using the release timestamp and a trailer identifier derived from the source.

```sh
set -eu
build=$(mktemp -d)
cp P53v1.tex "$build/"
(
  cd "$build"
  export SOURCE_DATE_EPOCH=1798848000 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -jobname=P53v1 -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -recorder '\pdftrailerid{<193c3099e925397d15188a87d7c931f5><3b0dcb839c9b73d9012691e2f788f020>}\input{P53v1.tex}'
  done
  sha256sum P53v1.tex P53v1.pdf
)
```

Check the final log for unresolved references and the output for 38 pages. The [file manifest](materials.json) includes the SHA-256 values for the distributed PDF and source. Package and font versions can affect the PDF bytes.

## Lean 4

Two [auxiliary lemmas](../../formal/ProductMoments/README.md#p53) are supplied with a statement map and build instructions. The analytic proofs in the article cover the full results.
