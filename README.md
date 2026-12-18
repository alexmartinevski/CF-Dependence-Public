# Sharp bounds for characteristic-function factorization

[Alexandr Martinevski](https://orcid.org/0009-0000-4230-4414) · [Article, version 3](https://doi.org/10.5281/zenodo.24300033) · [Article page](https://math.a-martinevski.com/publications/P01/) · [Full Lean release](https://github.com/alexmartinevski/CF-Dependence-Public/tree/6572242aa6112d685a3693a7f09752dd2c8db609/formal/P01)

How large can the error be when we replace the expectation of a product by the product of the expectations? For complex variables in the unit disk, the answer depends on the magnitudes of their means through a sum of angles. This gives a sharp dimension-dependent bound for the uniform difference between a joint characteristic function and the product of its marginals, even when the underlying variables have no finite moments.

[Challenge.lean](Challenge.lean) states the three results using only Mathlib. [Solution.lean](Solution.lean) proves the same statements using the included [proofs](CF/P01/Core.lean). [The Comparator configuration](comparator.json) lists the exact declarations. [The metadata](formalization.yaml) identifies the mathematical source and scope.

## Prescribed means

**P01Palomar.sharp_profile** corresponds to the theorem on prescribed mean moduli in Section 2 of the paper. Let $Z_1,\ldots,Z_d$ be measurable complex random variables on a common probability space with $|Z_j|\le 1$ almost surely. They may be dependent. Prescribe only $r_j=|\mathbb{E} Z_j|\in[0,1]$. The full marginal laws remain free. Set

$$
R=\prod_j r_j,\qquad S=\sum_j\arccos r_j,\qquad
\Delta=\mathbb E\left[\prod_j Z_j\right]-\prod_j\mathbb E[Z_j].
$$

Every such family satisfies $|\Delta|\le R-\cos(\min\{S,\pi\})$. The theorem also gives attaining distributions for every admissible vector of moduli. These witnesses have real nonnegative means $r_j$ and can use a separate probability space.

- If $S\le\pi$, two equally likely outcomes suffice. The proof uses the same fair sign $\varepsilon$ in every coordinate, taking $Z_j=\exp(i\varepsilon\arccos r_j)$.
- If $S\ge\pi$, a distribution on a finite set suffices. The product is $-1$ at every atom and the maximum is $1+R$.

Both existence statements apply at $S=\pi$. Both allow endpoints $r_j=0,1$. For $d=1$ the defect vanishes. The paper begins at $d=1$, while the Lean statement also includes the empty family with defect zero.

## Sharp Fourier bound

**P01Palomar.sharp_fourier** treats the characteristic-function part of the universal constant theorem in Section 4. For $d\ge 2$, let $X_j$ be real vector blocks with measurable coordinates and arbitrary finite dimensions $m_j$. For frequency vectors $t_j$ put $Z_j=\exp(i\langle t_j,X_j\rangle)$. Multiplying these phases adds the exponents, so $\Delta$ is the joint characteristic function minus the product of the marginal characteristic functions. The result gives

$$
\sup_{t_1,\ldots,t_d}|\Delta|
\le C_d,\qquad
C_d=\max_{0\le\alpha\le\pi/d}
\left(\cos^d\alpha-\cos(d\alpha)\right).
$$

The formal statement uses a supremum for the scalar expression. The proof identifies this value with a maximum. The bound also covers a block of dimension zero, whose phase is one. Sharpness holds over the whole class, since scalar coordinates on a fair coin already attain the bound. The proof uses identical signs and a common frequency. The two attainment results involving a fair coin assert existence of suitable functions on that space and leave their specific formulas to the proofs.

## Growth in dimension

**P01Palomar.dimension_growth** treats the last assertion of the same theorem in Section 4. For every integer $d\ge2$,

$$
C_d<C_{d+1},\qquad 0\le 2-C_d\le\frac{\pi^2}{2d},\qquad
\lim_{n\to\infty} C_n=2.
$$

The quantitative estimate follows from the endpoint $\alpha=\pi/d$ used in the paper, together with the quadratic lower bound for cosine and Bernoulli's inequality. No assertion about $C_0$ or $C_1$ is needed for the limit.

## Scope and provenance

The reference is [*A sharp universal profile for multivariate characteristic-function factorization*, v3](https://doi.org/10.5281/zenodo.24300033), 17 November 2026. Its TeX labels are **thm:profile** and **thm:Cd**. These formulations also appear in [v2](https://doi.org/10.5281/zenodo.23355587). [V1](https://doi.org/10.5281/zenodo.23021780) is linked for historical context. [The series DOI](https://doi.org/10.5281/zenodo.23021779) groups the editions.

This selection covers the three statements above. The full article also treats the unrestricted complex extremum, its Chebyshev norm representation, equality classifications, continuous parameters and other topics outside this comparison. The article provides the mathematical results. This project translates a selection into standalone statements and reuses the author's Lean proofs. No separate novelty claim is made for this selection.

[ORIGIN.json](ORIGIN.json) maps the 58 files needed from P01 Lean 1.0.0 into the local proof module. The project consolidates imports, groups the sources in dependency order and removes trailing diagnostic commands. The proofs are included here. Historical references in source comments refer to earlier stages of the development. The larger release has a [map of 17 article statements](https://github.com/alexmartinevski/CF-Dependence-Public/blob/6572242aa6112d685a3693a7f09752dd2c8db609/formal/P01/STATEMENTS.md).

## Checking the statements

Use Lean 4.35.0 with the committed Lake manifest. The following commands fetch the Mathlib cache and compile the two modules separately.

~~~sh
lake exe cache get
lake build +Challenge:olean
lake build +Solution:olean
~~~

The three deliberate proof holes in the Challenge specify targets for Comparator. The Solution and its proof module contain no such holes. Comparator permits only the standard axioms of propositional extensionality, classical choice and quotient soundness. For the full check, the [preflight workflow](.github/workflows/palomar-preflight.yml) calls the pinned Palomar verifier at the exact Git commit. Passing that check is separate from editorial review and registration.

## Authorship and review

Alexandr Martinevski is the author and responsible maintainer. The paper discloses the use of GPT-5.6 Sol and Claude Opus 5.5 for research and manuscript preparation. The author reports having personally checked and understood most of the manuscript. AI agents assisted with the Lean development under the author's direction. For this selection, OpenAI Codex agents adapted the source layout, prepared the standalone statements and proofs, checked them against the paper and wrote the metadata and verification workflow. Independent human review of the precise correspondence between these statements and the paper remains open.

The Lean project uses [Apache-2.0](LICENSE). The article is available under CC BY 4.0.
