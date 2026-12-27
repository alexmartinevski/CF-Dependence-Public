# Fourier dependence maxima of prescribed odd degree

[Alexandr Martinevski](https://orcid.org/0009-0000-4230-4414) · [Article v1, DOI](https://doi.org/10.5281/zenodo.25674199) · [Article page](https://github.com/alexmartinevski/CF-Dependence-Public/tree/320c48f6d30e616b31fdeaaac994e8cbad447055/papers/P33) · [Full Lean release](https://github.com/alexmartinevski/CF-Dependence-Public/tree/320c48f6d30e616b31fdeaaac994e8cbad447055/formal/P33)

Three standalone selected statements for Palomar. For a law p on 0 through M, set F(u) = Σ p_j u^j, H(u) = u²(F(u²) − F(u)²), and D(p) = sup H(u) for 0 ≤ u ≤ 1.

- **Prescribed degree (Theorem 1.1, arithmetic part).** For M ≥ 3, the explicit congruence family consists of positive rational laws with a unique interior maximum. D and the maximizing argument generate the same number field, of degree 2M − 1. Its normal closure has full symmetric Galois group. The global denominator bounds and the exact least denominator within the family, including equality cases for the base sum ≤ 10M − 3, are asserted.
- **Field generation (Theorem 1.2, selected part).** In the same family, every nonzero rational redistribution with zero total mass has directional derivative of D generating Q(D).
- **Sharp full-simplex modulus (Theorem 1.3, selected part).** For M ≥ 1 and radius ε ≥ 0, the greatest attainable |D(p) − D(q)| at total variation distance ≤ ε equals M²/(M+1)^(2+2/M) times t(1−t), t = min(ε,1/2).

The statements do not include the Gaussian probabilistic reduction (Proposition 2.1 in the paper), all derivative independence claims, or nonattainment inside the dense family. The reference article supplies the scientific results; this selection makes no independent novelty claim.

[Challenge.lean](Challenge.lean) contains the explicit definitions and statements with three intentional proof holes. [Solution.lean](Solution.lean) proves them using the included modules, and [comparator-P33.json](comparator-P33.json) selects exactly those declarations. No hole is asserted in Solution. [formalization.yaml](formalization.yaml) identifies the release and scope. [ORIGIN.json](ORIGIN.json) maps the 22 adapted modules to the published source; proof bodies are unchanged.

## Reproduce

Lean 4.35.0; Mathlib f0b4c8150aa0dbc758aff1291410c5ae335aff3a. `lake exe cache get` and `lake build Challenge Solution`. The external mechanical preflight uses the pinned official Palomar workflow; a successful clean build is not an official Comparator or registry result. No independent human fidelity review is claimed.

License: Apache-2.0.


## Comparator repair (R08)
The standalone Challenge enumerates the same definitions in a dedicated `P33Contract` namespace. The copy of these declarations in `P33Contract.lean` is text-identical to the contract prefix of Challenge and imports exactly the same allowlisted Mathlib modules. Solution imports both this contract and the unchanged original 22 proof modules. Explicit equivalences for Law and Good, an equality for Hmin, and definitional equality bridges connect the three original statements to the independently stated versions. No theorem scope is weakened. R08 explicitly transports the seven conjuncts of the first theorem and uses equality of the partially applied base-weight functions. Local Lean 4.35.0 compilation of the contract and Solution succeeded; R08 passed the official mechanical preflight ([run 52127935029](https://github.com/alexmartinevski/CF-Dependence-Public/actions/runs/52127935029)). R09 makes the comparator configuration path article-specific to preserve an independent Palomar registration identity; the configuration and all Lean declarations/proofs are unchanged. Mechanical preflight for the new pinned commit is required before intake.
