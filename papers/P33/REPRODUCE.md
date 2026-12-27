# Reproducing the article

[Paper](README.md) · [Source](P33_v1.tex) · [Lean build](../../formal/P33/README.md) · [Statement map and limitations](../../formal/P33/STATEMENTS.md)

The paper is self-contained. Its bibliography and tables are in the TeX file. The build uses pdfLaTeX, Latin Modern, AMS packages, mathtools, booktabs, array, microtype, geometry and hyperref. The reference build used pdfTeX 1.40.26.

Run from the paper directory. Keep the compilation output in a temporary directory to preserve the distributed PDF.

```sh
build=$(mktemp -d)
cp P33_v1.tex "$build/"
(
  cd "$build" || exit 1
  export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -shell-restricted -interaction=nonstopmode -halt-on-error -file-line-error P33_v1.tex || exit 1
  done
)
```

Check the final log for missing references and inspect the 17-page document. PDF encoding and metadata may differ between builds. Use the distributed PDF for citation. The proofs do not require external computations.

The companion covers the 15 numbered statements within the hypotheses listed in the statement map, plus the equality classification in Section 7. Start with Theorems 1.1–1.3. See Example 5.3 for a degree-five instance. Other table rows, two unnumbered counterexamples and the real-kernel dimension are outside the formal scope.
