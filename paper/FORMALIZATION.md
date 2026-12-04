# Theorems in the paper and in Lean

All names below belong to the `WolffQuartic` namespace. The horizontal dimension is m, and the ambient dimension is m + 1. Lean uses cycles per unit length, so its Euclidean witness evaluates the sine roof at coordinates multiplied by 2π.

**The two conjectures.** `lvv_conjectures` proves the original quantified statements for every m ≥ 2. On p. 163 of Lewis, Verchota and Vogel, the first conclusion asks for a nonzero integral and the second asks about positivity. Lean gives a positive test in the first case and a strictly negative compact counterexample in the second.

**Theorem 1, compact quadratic feedback.** `tendsto_originalFeedback_quadratic` gives the limit of the original single integral, with two upward derivatives, as 12(m − 1) times the half-Laplacian energy. `exists_positive_originalFeedback` gives a smooth compact test for every nonzero smooth compact real profile. `lvv_firstConjecture` specializes to vanishing cubic variation. The proof uses `CompactFeedback.mass_cancellation`, `CompactFeedback.physical_Euler` and `boundaryLambda_weighted_square`.

**Theorem 2, the original fourth variation.** `lvv_secondConjecture` constructs a real, nonzero, centrally odd, smooth compact profile whose cubic integral is zero and whose fourth integral is negative. `primaryCubic_eq` and `primaryFourth_eq` check the upward traces in (1–2) and (3–20), using the boundary data for the second shape field from (3–5). `originalFourth_eq_fourierFourth` accounts for 24 and all four factors of 2π.

**Fourier polynomial and exact sign.** `profile_matches_sine` identifies the translated polynomial. `numerator_exact` enumerates the signed pair convolutions, including zero frequency. `quartic_closed_form` evaluates the radical, and `strict_negative` proves the margin. `periodic_integral_eq` identifies the normalized Haar integral with this finite calculation.

**Localization and physical fields.** `literal_localization` identifies the normalized Euclidean limit with the torus mean times the fourth moment of the window. `cutoffRoof_cubic` proves exact cancellation at finite scale. `boundaryLambda_eq_halfLaplacian` and `laplaceX_eq_inverse_multiplier` identify the physical operators. `PhysicalVariation.reducedDensity_integral_eq_quarticSymbol_schwartz` proves the physical Fourier pairing, including absolute convergence.

**Shape differentiation.** The identification of the published integrals with derivatives of moving-domain boundary entropy uses the shape differentiation in LVV, §3. Lean starts with the integral formulas. The finite table, Fourier analysis, Poisson boundary traces, localization, compact tests and both integral conclusions above are kernel-checked. `checks/Axioms.lean` prints their transitive axiom dependencies.
