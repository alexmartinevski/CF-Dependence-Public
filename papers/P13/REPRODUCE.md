# Reproducing the article

[Published paper](README.md) · [TeX source](P13v2.tex) · [Version DOI](https://doi.org/10.5281/zenodo.25673762)

## Scope

The fixed-dimension expansion and the growing-dimension limit use different quantifiers. The threshold of 2d points concerns matching both terms at fixed dimension. For quadratic transport the two leading expressions for the squared distance meet at d√h = π. The asymptotic formula does not locate an exact change of optimizer at finite d. Appendix A is included in this article.

## Dependencies

- [P01 v4](https://doi.org/10.5281/zenodo.25673753)
- [P53 v1](https://doi.org/10.5281/zenodo.25673778)

## Building the PDF

The bibliography is included in the source. Use pdfLaTeX with AMS packages, mathtools, geometry, hyperref and microtype. Install Latin Modern for papers using the lmodern package. The published PDF was built with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). The following commands run three passes in a temporary directory, using the release timestamp and a trailer identifier derived from the source.

```sh
set -eu
build=$(mktemp -d)
cp P13v2.tex "$build/"
(
  cd "$build"
  export SOURCE_DATE_EPOCH=1798848000 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -jobname=P13v2 -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -recorder '\pdftrailerid{<f8cc4e08716ca02e994f579d3c527545><089aae0df9823a31fdea0992a8fe4cee>}\input{P13v2.tex}'
  done
  sha256sum P13v2.tex P13v2.pdf
)
```

Check the final log for unresolved references and the output for 37 pages. The [file manifest](materials.json) includes the SHA-256 values for the distributed PDF and source. Package and font versions can affect the PDF bytes.

## Lean 4

Four [auxiliary lemmas](../../formal/ProductMoments/README.md#p13) are supplied with a statement map and build instructions. The analytic proofs in the article cover the full results.
