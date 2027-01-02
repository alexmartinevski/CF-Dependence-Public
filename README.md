# CF Dependence

**[Research papers](papers/README.md) · [Lean 4 proofs](formal/README.md) · [Research website](https://math.a-martinevski.com/) · [Publication updates](https://math.a-martinevski.com/news.html)**

How far can the mean of a product deviate from the product of the means? Which joint laws attain the largest gap, and how does the answer change when we prescribe each marginal distribution? CF Dependence studies these questions using probability, harmonic analysis and extremal geometry.

[Alexandr Martinevski](https://math.a-martinevski.com/author/) · Independent researcher, Lithuania · [ORCID](https://orcid.org/0009-0000-4230-4414) · math@a-martinevski.com

## Product moments and dependence · 2 January 2027

- [Sharp universal profile, v4](papers/P01/) gives tests for equality with the sharp bound and attainment at a finite frequency. [Version DOI](https://doi.org/10.5281/zenodo.25673753)
- [Boundary geometry and inverse recovery, v1](papers/P53/) describes the product moments possible for prescribed means. Below saturation, derivatives of the support function recover the positive mean moduli in the interior. [Version DOI](https://doi.org/10.5281/zenodo.25673778)
- [Wasserstein stability, v2](papers/P13/) identifies when stability is uniform in the dimension and how many support points recover the first two terms of the worst-case W₁ distance. [Version DOI](https://doi.org/10.5281/zenodo.25673762)

Each page links to the PDF, TeX source and build instructions. The [Lean project for this release](formal/ProductMoments/) proves eight auxiliary lemmas and lists the precise scope for each article.

## Explore the research

The [paper catalogue](papers/README.md) groups preprints by subject and gives a short summary of each result. The [bilingual website](https://math.a-martinevski.com/publications/) adds English and Russian introductions, full abstracts and publication history.

- [The price of agreement](papers/P10/) gives sharp local-to-global bounds for convex losses, optimal checks and a covering description of the common price.
- [A common arithmetic choice across scales](papers/P54/) and [almost primes](papers/P60/) develop the same type of question for arithmetic averages and Dirichlet series, with exact cost and endpoint-selection laws.
- [Prescribed marginals](papers/P02/) link sharp bounds to complete mixability, with exact results for uniform and spline laws and a strict gap for Gaussian laws.
- [Fourier factorization and planar GHZ correlations](papers/P04/) determine the constants for four or more parties. The three-party lower bound includes computer verification. The exact three-party constant remains open.
- The paper on [three qubits and zeta zeros](papers/P52/) derives conditional arithmetic restrictions on admissible Bell functionals. This paper proves neither the Riemann hypothesis nor the exact three-party constant.

[Selected mathematical results](https://math.a-martinevski.com/achievements.html) · [Bibliography and version DOIs](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/CITATION.md)

## Formal proofs

The [Lean 4 catalogue](formal/README.md) links statements in the papers to their formal counterparts and build instructions. The [first companion](https://github.com/alexmartinevski/CF-Dependence-Public/tree/main/formal/P01) covers [17 statements and 32 declarations](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/formal/P01/STATEMENTS.md) in the [third edition of the universal profile paper](https://doi.org/10.5281/zenodo.24300033). The same statement blocks appear verbatim in the second edition. See the [version history](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/formal/P01/README.md) for the scope of comparison. [Lean 1.0.0](https://math.a-martinevski.com/software/P01-Lean-1.0.0.zip) is distributed under Apache-2.0.

## Earlier published research

A. V. Martinevskii and Yu. S. Kharin. *Estimation of stochastic dependence and testing for the N-dimensional uniformity by sample characteristic functions.* In *Probabilistic Methods in Discrete Mathematics*, 2002, starting p. 227. The [German National Library contents listing](https://d-nb.info/964176513/04) documents the chapter title and starting page. A chapter DOI has not been verified. This work is listed separately from the Zenodo preprints.

## Publication and reproducibility

Use the published title and version DOI when citing a paper. Each version has a distinct DOI. The concept DOI links its release history. Supplementary PDFs belong to the same publication, including the [GHZ proof supplement](papers/P04/). Computation-dependent results are identified explicitly. Numerical exploration alone does not establish a proof.

The public catalogue lists verified Zenodo releases. Manuscript drafts, research logs and publication operations stay private. For new releases, Zenodo holds the article PDF and any scientific supplements in PDF. The paper page in GitHub connects these files with the corresponding TeX sources, dependencies, computational materials and formal proofs where available. Earlier records keep their original attachments.

**Historical files.** The three original folders under `papers/01-…` through `papers/03-…` and the root `SHA256SUMS` belong to the GitHub release of 28 September 2026. Consult the article page for the current PDF. The original checksums apply only to that historical release.

[Website source](https://github.com/alexmartinevski/CF-Dependence-Public/tree/main/website) · [Publication data](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/website/data/publications.json) · [Updates](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/website/data/news.json) · [Publication checks](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/docs/PUBLICATION_DATA.md) · [Historical release notes](https://github.com/alexmartinevski/CF-Dependence-Public/blob/main/RELEASE_NOTES.md)

## Authorship and AI disclosure

AI systems assisted with mathematical exploration, proof critique, symbolic and numerical checking, literature searches and manuscript preparation, as disclosed in the individual papers. Alexandr Martinevski is responsible for the mathematical content. The preprints carry no claim of journal peer review unless explicitly documented in their records.
