# Reproducing the article

[Paper](README.md) · [Source](P10_v1.tex)

The distributed TeX is the approved source of the published Version DOI. It is self-contained, including the bibliography, and uses pdfLaTeX, Latin Modern, AMS packages, mathtools, microtype, geometry and hyperref. The PDF distributed here is byte-identical to the approved Zenodo PDF.

Run in a temporary directory, preserving the distributed PDF:

```sh
build=$(mktemp -d)
cp P10_v1.tex "$build/"
(
  cd "$build" || exit 1
  for pass in 1 2 3
  do
    pdflatex -shell-restricted -interaction=nonstopmode -halt-on-error -file-line-error P10_v1.tex || exit 1
  done
)
```

Check the final log for missing references and inspect the 22-page document. Local PDF encoding and metadata may differ between builds; cite the distributed PDF. Paper-specific formalization status is tracked separately.
