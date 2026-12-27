# P33 · Lean proofs

[Paper and materials](../../papers/P33/) · [Statement guide](STATEMENTS.md) · [Lean entry point](CF/P33.lean)

This package contains the proofs for the 15 numbered statements in P33 within the scopes listed in the [guide](STATEMENTS.md). The guide also covers the classification of equality cases in Section 7. It links each result to the corresponding Lean declarations, including their hypotheses.

## Build the proofs

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run

```sh
cd formal/P33
lake exe cache get
lake build CF.P33
```

The cache step downloads compiled mathlib dependencies and can be omitted if building them locally. The first build requires network access to obtain the pinned dependencies. The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake configuration](lakefile.lean) pins mathlib to `f0b4c8150aa0dbc758aff1291410c5ae335aff3a`. Keep the [manifest](lake-manifest.json) unchanged.

## Inspect the statements

From the same directory, run the following to inspect three representative types and the axioms used by the main theorem.

```sh
lake env lean --stdin <<'LEAN'
import CF.P33
#check CF.P33.main_theorem
#check CF.P33.R10.lemma_4_1
#check CF.P33.R11.modulus_equality_iff
#print axioms CF.P33.main_theorem
LEAN
```

The entry point imports 28 modules. The only external imports are from mathlib. A successful build checks the Lean statements. Comparing their hypotheses and conclusions with the paper is a separate mathematical task.

## License and coverage

The Lean companion is released under the [Apache License 2.0](LICENSE), with authorship attributed to Alexandr Martinevski (2026). The paper and its TeX source are separately licensed CC BY 4.0.

This source is the checked formalization corresponding to [P33 v1](https://doi.org/10.5281/zenodo.25674199). The 29 CF modules were compiled locally against the pinned dependencies; the original Lean environment was also checked in the source audit. See the statement guide for precise coverage and exclusions. No independent external mathematical review was performed, and Palomar submission or Comparator verification is not claimed.
