# From the article to Lean

Use the TeX labels in the [version 3 source archive](https://zenodo.org/records/24300033/files/P01_Source_and_Reproducibility.zip?download=1). Each link opens the corresponding Lean declaration. Where a row lists several declarations, read them together. The labels also occur with the same statement text in the version 2 release source.

| Article label | Result | Lean declarations |
| --- | --- | --- |
| `thm:profile` | The sharp profile at prescribed mean moduli | [`profile_global_prescribed_sharp`](CF/P01/GlobalProfile.lean#L119) |
| `thm:continuous` | The analytic maximizing branch | [`source_continuous_branch`](CF/P01/ContinuousBranch.lean#L869) |
| `thm:Cd` | The universal constant and Chebyshev norm | [`universal_complex_defect_no_prescribed_means`](CF/P01/UniversalComplexEnvelope.lean#L18)<br>[`realBlockFourierDependence_sharp_fair_sign`](CF/P01/RealFourierSharp.lean#L21)<br>[`chebyshev_gap_full_interval_sharp`](CF/P01/ChebyshevGlobalNorm.lean#L95)<br>[`sharpScalarConstant_strict_succ`](CF/P01/StrictDimensionGrowth.lean#L171)<br>[`sharpScalarConstant_tendsto_two`](CF/P01/ScalarLimit.lean#L49) |
| `cor:critical` | Critical polynomial and low-dimensional values | [`source_critical_geometry`](CF/P01/CriticalGeometry.lean#L226)<br>[`exists_unique_selected_polynomial_root`](CF/P01/CriticalPolynomial.lean#L257)<br>[`constant_three_eq_two_div_sqrt_three`](CF/P01/DiscreteConcavity.lean#L75)<br>[`constant_four_eq_nine_sevenths`](CF/P01/DiscreteConcavity.lean#L135)<br>[`sharpScalarConstant_two_eq_one`](CF/P01/ContinuousBranch.lean#L834) |
| `thm:equality` | Equality in the universal bound | [`source_global_extremizers`](CF/P01/ExtremizerClassification.lean#L1013)<br>[`source_global_extremizers_two`](CF/P01/ExtremizerClassification.lean#L1111) |
| `prop:unequal-equality` | Equality for interior prescribed means | [`profile_equality_iff_commonSignLaw`](CF/P01/ExtremizerClassification.lean#L682)<br>[`rotated_prescribed_unequal_equality`](CF/P01/ExtremizerClassification.lean#L903) |
| `lem:angular` | Angular inequalities | [`source_angular_package`](CF/P01/CurvatureAngularV.lean#L256) |
| `prop:curvature` | Curvature of the maximizing branch | [`source_curvature_package`](CF/P01/CurvatureFormula.lean#L280) |
| `thm:inflection` | The unique inflection point | [`source_unique_inflection`](CF/P01/CurvatureInflection.lean#L135)<br>[`exists_unique_inflection_parameter`](CF/P01/CurvatureInflection.lean#L47) |
| `cor:discrete` | Strict concavity in integer dimension | [`sharpScalarConstant_second_difference_neg`](CF/P01/DiscreteConcavity.lean#L165) |
| `prop:uniform` | Uniform estimates | [`source_uniform_approximation`](CF/P01/UniformApproximation.lean#L15) |
| `prop:asymptotics` | Endpoint asymptotics | [`source_endpoint_asymptotics`](CF/P01/EndpointAsymptotics.lean#L18) |
| `cor:asymp` | Four-term expansion in dimension | [`source_four_term_asymptotics`](CF/P01/FourTermSource.lean#L41) |
| `prop:gamma` | Gamma laws | [`source_gamma_distance`](CF/P01/GammaDistance.lean#L78) |
| `prop:real` | Real random variables | [`source_real_unit_intervals`](CF/P01/RealInterval.lean#L21) |
| `thm:real-prescribed` | The real interval at prescribed means | [`source_range_bound`](CF/P01/RealPrescribedSource.lean#L60)<br>[`source_range_attainment`](CF/P01/RealPrescribedSource.lean#L71)<br>[`source_defect_bound`](CF/P01/RealPrescribedSource.lean#L91)<br>[`source_defect_attained`](CF/P01/RealPrescribedSource.lean#L99)<br>[`sourceCost_published`](CF/P01/RealPrescribedSource.lean#L26) |
| `prop:rational` | Rational parameters | [`source_rational_parameter_rat`](CF/P01/RationalParameter.lean#L138) |

## How to read the map

The prescribed-mean theorem includes attainment in the saturated regime. The universal bound uses several declarations, including the passage to real random blocks and the Chebyshev representation. For the unequal-means equality result, keep the interior hypotheses and the strict bound on the total angle. For rational parameters the transcendence arguments use the attributed Díaz modules.

The [machine-readable map](statements.json) includes the statement domains and the source hashes for all three editions. The numbers of matched blocks measure literal agreement of the TeX statements. They do not measure the mathematical overlap of different editions or establish an independent equivalence review.
