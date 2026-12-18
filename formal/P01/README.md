# Sharp characteristic-function bounds in Lean 4

**Alexandr Martinevski** · [ORCID](https://orcid.org/0009-0000-4230-4414) · [Русский](README.ru.md)

This is the Lean companion to [*A sharp universal profile for multivariate characteristic-function factorization*](https://doi.org/10.5281/zenodo.24300033). Start with the [17 statements and their proofs](STATEMENTS.md) or import [CF.P01](CF/P01.lean).

The main question is how large the difference between the expectation of a product and the product of the expectations can be, given the magnitudes of the means. [The prescribed-mean theorem](CF/P01/GlobalProfile.lean#L119) proves the sharp bound and attainment in both regimes. Other modules cover equality cases, the universal constant and its dependence on the dimension, real variables, and rational parameters.

## Which edition should I use?

| Article | Connection to the code |
| --- | --- |
| [Version 3 · 17 November 2026](https://doi.org/10.5281/zenodo.24300033) | Reference text for this formalization. Use its notation and hypotheses when reading the statement map. |
| [Version 2 · 14 October 2026](https://doi.org/10.5281/zenodo.23355587) | The release source contains the same 17 statement blocks verbatim. This comparison concerns those blocks only. |
| [Version 1 · 28 September 2026](https://doi.org/10.5281/zenodo.23021780) | Historical predecessor. There is no separate correspondence claim for this edition. |

[All article versions](https://doi.org/10.5281/zenodo.23021779) · [Project page](https://math.a-martinevski.com/publications/P01/) · [Machine-readable map](statements.json)

## Build

Use [elan](https://github.com/leanprover/elan) with Lake on your path. Work in the directory containing `lean-toolchain`, `lakefile.lean` and `lake-manifest.json`. In a checkout of [CF Dependence](https://github.com/alexmartinevski/CF-Dependence-Public) this is `formal/P01`. The source archive has the same project at its top level inside `P01-Lean-1.0.0`.

```sh
python3 verify.py
lake exe cache get
lake build +CF.P01:olean
lake build +CF:olean
```

The release number 1.0.0 identifies this standalone distribution. The original Lake package version 0.1.0 is retained for reproducibility. To recreate the source archive, run `python3 verify.py --zip P01-Lean-1.0.0.zip`.

The Python integrity check uses only the standard library and runs without a network connection. The first Lean build needs network access. The optional cache command downloads precompiled Mathlib dependencies. Keep the lockfile unchanged. The pinned versions are Lean 4.35.0 and Mathlib `f0b4c8150aa0dbc758aff1291410c5ae335aff3a`.

## What was checked

The original build and batch kernel replay covered 198 modules and 2,725 distinct kernel-checked declarations. The replay used a separate driver. The commands above compile the sources and do not rerun that historical driver. The mapping relates 17 article statements to 32 Lean declarations. Some statements require several declarations together. Independent review of the mapping and the replay driver is pending. The map makes no claim to cover later work outside the reference manuscript.

## Citation and licence

For the mathematical results cite [the article, version 3](https://doi.org/10.5281/zenodo.24300033). For this software use [CITATION.cff](CITATION.cff) and identify the release as P01 Lean 1.0.0.

The source code is distributed under [Apache-2.0](LICENSE). The article is under CC BY 4.0. See [NOTICE](NOTICE) and [Díaz provenance](CF/P01/External/Diaz/PROVENANCE.md) for the 36 adapted modules and their original source.
