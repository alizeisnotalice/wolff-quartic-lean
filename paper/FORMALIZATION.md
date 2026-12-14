# Theorems in the paper and in Lean

All declarations in this guide belong to the `WolffQuartic` namespace. We use m ≥ 2 horizontal coordinates in ambient dimension m + 1.

**Theorem 1. Negative fourth variation.** In `Primary.lean`, `lvv_secondConjecture` gives a nonzero, smooth, compactly supported, centrally odd function f with `primaryCubic` equal to zero and `primaryFourth` strictly negative. These quantities are C(f) and 24 Q(f), respectively. Thus Theorem 1 disproves Conjecture 2 on p. 163 of Lewis, Verchota and Vogel (2005).

**The boundary trace in (1).** The definition `upwardTrace` takes the right derivative of the upper half-space Poisson convolution. The lemma `hasDerivWithinAt_upwardTrace` proves existence at every boundary point. The lemma `primaryCubic_integrable` proves absolute integrability for every smooth compactly supported datum. The declaration `lvv_secondConjecture_integrable` includes both facts for the witness in Theorem 1.

**The periodic calculation in (4) to (7).** The identities `primaryFourth_eq`, `integrated_variation` and `originalFourth_eq_fourierFourth` relate the fourth integral to the reduced Fourier expression. The polynomial is identified by `profile_matches_sine`. The proof uses `numerator_exact` for the signed pair sums, `quartic_closed_form` for the radical, `strict_negative` for the rational bound and `periodic_integral_eq` for the normalized mean.

**Table and modulation.** In `checks/Table.lean`, `PaperTable.cover_exact` and `PaperTable.table_exact` verify the eight classes and all their entries. The lemmas `PaperTable.table_total` and `PaperTable.sqrt_two_by_row` check the sum and the three contributions to the coefficient of the square root of two. The sum with exactly one modulated factor is evaluated by `PaperTable.linear_value` and is negative by `PaperTable.linear_negative`.

**The localization in (8) and (9).** The Euclidean profile uses 2π times the first two coordinates, contributing four factors of 2π. The lemma `resonantCutoff_eq_integral_fourth` evaluates the fourfold convolution at zero. The limit is `literal_localization`. The oddness argument in `cutoffRoof_cubic` works at each finite radius.

**Theorem 2. Radial quadratic tests.** In `RadialFeedback.lean`, `radialFeedback_limit_pos` proves the limit in Theorem 2 and its strict positivity for every admissible radial cutoff and every nonzero smooth compactly supported f. The lemma `tendsto_originalFeedback_radial` also gives the limit for m = 1, where it is zero. The proof uses `CompactFeedback.mass_cancellation`, `CompactFeedback.physical_Euler` and `boundaryLambda_weighted_square` for (10) to (12).

**Existence in Theorem 2.** The special family in `tendsto_originalFeedback_quadratic` supplies the test in `exists_positive_originalFeedback` without a cubic hypothesis. This proves Conjecture 1. The joint statement `lvv_conjectures` records the positive answer to Conjecture 1 and the counterexample to Conjecture 2 in their original order.

**Scope.** Lean starts with the boundary integrals in Lewis, Verchota and Vogel, §§3 and 6. The identification with the derivatives of moving-domain entropy and the deduction about snowflake dimensions use the published analytic results. The planar remark and the one-variable comparison are arguments in the text. The files `checks/Axioms.lean` and `checks/PaperCheck.lean` give the axiom queries and separately stated targets.
