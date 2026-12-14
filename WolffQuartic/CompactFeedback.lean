import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The compact quadratic tests for the feedback term in the fourth variation. -/

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology ContDiff FourierTransform Gradient SchwartzMap

namespace WolffQuartic.CompactFeedback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A scalar bump for the square of the radius. -/
noncomputable def testBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The compact radial quadratic test at scale `R`. -/
noncomputable def quadraticTest (R : ℝ) (x : E) : ℝ :=
  testBump (‖R⁻¹ • x‖ ^ 2) * (‖x‖ ^ 2 / 2)

theorem quadraticTest_smooth (R : ℝ) :
    ContDiff ℝ ∞ (quadraticTest (E := E) R) := by
  exact (testBump.contDiff.comp ((contDiff_id (E := E)).const_smul R⁻¹ |>.norm_sq ℝ)).mul
    ((contDiff_norm_sq ℝ).div_const 2)

theorem quadraticTest_radial (R : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    quadraticTest R x = quadraticTest R y := by
  simp [quadraticTest, norm_smul, h]

theorem quadraticTest_even (R : ℝ) :
    Function.Even (quadraticTest (E := E) R) :=
  fun x => quadraticTest_radial R (norm_neg x)

theorem quadraticTest_eq_quadratic {R : ℝ} (hR : 0 < R) {x : E}
    (hx : ‖x‖ ≤ R) : quadraticTest R x = ‖x‖ ^ 2 / 2 := by
  have hscaled : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hR.le, ← div_eq_inv_mul, div_le_one hR]
    exact hx
  have hmem : ‖R⁻¹ • x‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall_iff_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (R⁻¹ • x)]
  rw [quadraticTest, testBump.one_of_mem_closedBall hmem, one_mul]

theorem quadraticTest_dilation {R : ℝ} (hR : 0 < R) (x : E) :
    quadraticTest R x = R ^ 2 * quadraticTest 1 (R⁻¹ • x) := by
  simp only [quadraticTest, inv_one, one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hR.le)]
  field_simp [ne_of_gt hR]

theorem quadraticTest_hasCompactSupport [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (quadraticTest (E := E) R) := by
  refine (isCompact_closedBall (0 : E) (2 * R)).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [mem_closedBall_iff_norm, sub_zero]
  by_contra! hlarge
  have hn : 2 < ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hR.le, ← div_eq_inv_mul, lt_div_iff₀ hR]
    exact hlarge
  have hout : (‖R⁻¹ • x‖ ^ 2 : ℝ) ∉ Metric.ball 0 testBump.rOut := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ¬ ‖R⁻¹ • x‖ ^ 2 < 4
    nlinarith
  exact hx (by rw [quadraticTest, testBump.zero_of_le_dist (by
    simpa [Metric.mem_ball, not_lt] using hout), zero_mul])

theorem quadraticTest_hasFDerivAt {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) :
    HasFDerivAt (quadraticTest R) (innerSL ℝ x) x := by
  have hd : HasFDerivAt (fun y : E => ‖y‖ ^ 2 / 2) (innerSL ℝ x) x := by
    convert ((hasFDerivAt_id x).norm_sq.const_smul (1 / 2 : ℝ)) using 1
    · ext y
      simp [div_eq_inv_mul]
    · ext y
      simp
  apply hd.congr_of_eventuallyEq
  filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hx)] with y hy
  exact quadraticTest_eq_quadratic hR hy.le

variable [MeasurableSpace E] [BorelSpace E]

/-- The real cosine transform of an even inverse Fourier multiplier. The frequency
variable uses the convention with the factor `2 * π` in the phase. -/
noncomputable def cosineTransform (μ : Measure E) (g : E → ℝ) (x : E) : ℝ :=
  ∫ ξ, Real.cos (2 * Real.pi * ⟪ξ, x⟫) * g ξ ∂μ

private theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have h := Real.abs_sin_le_abs (x := t / 2)
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (Real.sin (t / 2))) h 2)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one t))]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    nth_rw 1 [show t = 2 * (t / 2) by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hcos]
  nlinarith

theorem cosineTransform_integrable {μ : Measure E} {g : E → ℝ}
    (hg : Integrable g μ) (x : E) :
    Integrable (fun ξ => Real.cos (2 * Real.pi * ⟪ξ, x⟫) * g ξ) μ := by
  refine hg.norm.mono' ((by fun_prop : Continuous fun ξ : E =>
    Real.cos (2 * Real.pi * ⟪ξ, x⟫)).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The even Fourier kernel supplies the quadratic Taylor bound directly, using
only the absolute second moment in frequency. -/
theorem cosineTransform_quadratic_bound {μ : Measure E} {g : E → ℝ}
    (hg : Integrable g μ) (h₂ : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) μ) (x : E) :
    ‖cosineTransform μ g x - cosineTransform μ g 0‖ ≤
      (2 * Real.pi ^ 2 * (∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ ∂μ)) * ‖x‖ ^ 2 := by
  simp only [cosineTransform, inner_zero_right, mul_zero, Real.cos_zero, one_mul]
  have hx := cosineTransform_integrable hg x
  rw [← integral_sub hx hg]
  have hbound (ξ : E) :
      ‖Real.cos (2 * Real.pi * ⟪ξ, x⟫) * g ξ - g ξ‖ ≤
        (2 * Real.pi ^ 2 * ‖x‖ ^ 2) * (‖ξ‖ ^ 2 * ‖g ξ‖) := by
    rw [← sub_one_mul, norm_mul, Real.norm_eq_abs (Real.cos _ - 1)]
    have hCS : ⟪ξ, x⟫ ^ 2 ≤ (‖ξ‖ * ‖x‖) ^ 2 := by
      simpa only [sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg ⟪ξ, x⟫) (abs_real_inner_le_norm ξ x) 2)
    calc
      _ ≤ ((2 * Real.pi * ⟪ξ, x⟫) ^ 2 / 2) * ‖g ξ‖ :=
        mul_le_mul_of_nonneg_right (abs_cos_sub_one_le _) (norm_nonneg _)
      _ ≤ ((2 * Real.pi) ^ 2 * (‖ξ‖ * ‖x‖) ^ 2 / 2) * ‖g ξ‖ := by
        rw [mul_pow]
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ∫ ξ, ‖Real.cos (2 * Real.pi * ⟪ξ, x⟫) * g ξ - g ξ‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (2 * Real.pi ^ 2 * ‖x‖ ^ 2) * (‖ξ‖ ^ 2 * ‖g ξ‖) ∂μ :=
      integral_mono (hx.sub hg).norm (h₂.const_mul _) hbound
    _ = _ := by rw [integral_const_mul]; ring

/-- Cancellation of the mass of `p` removes the constant term in the rescaled
multiplier. The weighted absolute moment gives a quantitative `R⁻¹` bound. -/
theorem scaled_pairing_bound {μ : Measure E} {p u : E → ℝ}
    (hp : Integrable p μ) (hweight : Integrable (fun x => ‖x‖ ^ 2 * ‖p x‖) μ)
    (hzero : ∫ x, p x ∂μ = 0) (hu : Continuous u)
    {C R : ℝ} (hR : 0 < R)
    (hquad : ∀ x, ‖u x - u 0‖ ≤ C * ‖x‖ ^ 2) :
    ‖∫ x, R * u (R⁻¹ • x) * p x ∂μ‖ ≤
      C * (∫ x, ‖x‖ ^ 2 * ‖p x‖ ∂μ) / R := by
  have hpoint (x : E) :
      ‖(R * u (R⁻¹ • x) - R * u 0) * p x‖ ≤
        (C / R) * (‖x‖ ^ 2 * ‖p x‖) := by
    rw [← mul_sub, norm_mul, norm_mul, Real.norm_eq_abs R, abs_of_pos hR]
    calc
      _ ≤ R * (C * ‖R⁻¹ • x‖ ^ 2) * ‖p x‖ := by gcongr; exact hquad _
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
        field_simp [ne_of_gt hR]
  have hdom := hweight.const_mul (C / R)
  have hcenter : Integrable (fun x => (R * u (R⁻¹ • x) - R * u 0) * p x) μ := by
    refine hdom.mono' ((by fun_prop : Continuous fun x : E =>
      R * u (R⁻¹ • x) - R * u 0).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall hpoint
  have hconst := hp.const_mul (R * u 0)
  have heq : (fun x => R * u (R⁻¹ • x) * p x) =
      (fun x => ((R * u (R⁻¹ • x) - R * u 0) * p x) + (R * u 0) * p x) := by
    funext x
    ring
  rw [heq, integral_add hcenter hconst, integral_const_mul, hzero, mul_zero, add_zero]
  calc
    _ ≤ ∫ x, ‖(R * u (R⁻¹ • x) - R * u 0) * p x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (C / R) * (‖x‖ ^ 2 * ‖p x‖) ∂μ := integral_mono hcenter.norm hdom hpoint
    _ = _ := by rw [integral_const_mul]; ring

theorem tendsto_scaled_pairing_zero {μ : Measure E} {p u : E → ℝ}
    (hp : Integrable p μ) (hweight : Integrable (fun x => ‖x‖ ^ 2 * ‖p x‖) μ)
    (hzero : ∫ x, p x ∂μ = 0) (hu : Continuous u)
    {C : ℝ} (hquad : ∀ x, ‖u x - u 0‖ ≤ C * ‖x‖ ^ 2) :
    Tendsto (fun R : ℝ => ∫ x, R * u (R⁻¹ • x) * p x ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => C * (∫ x, ‖x‖ ^ 2 * ‖p x‖ ∂μ) / R) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (C * (∫ x, ‖x‖ ^ 2 * ‖p x‖ ∂μ))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact scaled_pairing_bound hp hweight hzero hu hR hquad

theorem cosineTransform_continuous {μ : Measure E} {g : E → ℝ} (hg : Integrable g μ) :
    Continuous (cosineTransform μ g) := by
  refine continuous_of_dominated
    (fun x => (cosineTransform_integrable hg x).aestronglyMeasurable) ?_ hg.norm ?_
  · intro x
    filter_upwards with ξ
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · filter_upwards with ξ
    fun_prop

theorem tendsto_scaled_cosine_pairing_zero {μ ν : Measure E} {p g : E → ℝ}
    (hp : Integrable p μ) (hweight : Integrable (fun x => ‖x‖ ^ 2 * ‖p x‖) μ)
    (hzero : ∫ x, p x ∂μ = 0) (hg : Integrable g ν)
    (h₂ : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) ν) :
    Tendsto (fun R : ℝ => ∫ x, R * cosineTransform ν g (R⁻¹ • x) * p x ∂μ)
      atTop (𝓝 0) :=
  tendsto_scaled_pairing_zero hp hweight hzero (cosineTransform_continuous hg)
    (cosineTransform_quadratic_bound hg h₂)

omit [BorelSpace E] in
/-- On the support of the gradient of a fixed compact function the derivative
of the test agrees eventually with the derivative of the quadratic. -/
theorem quadraticTest_gradient_pairing_eventually_eq [CompleteSpace E] {f a : E → ℝ} {μ : Measure E}
    (hf : HasCompactSupport f) :
    (fun R : ℝ => ∫ x, fderiv ℝ f x (∇ (quadraticTest R) x) *
      a x ∂μ) =ᶠ[atTop] fun _ => ∫ x, fderiv ℝ f x x * a x ∂μ := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (hf.fderiv ℝ).isBounded
  filter_upwards [eventually_gt_atTop (max r 0)] with R hR
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : ‖x‖ < R
  · have hgrad : HasGradientAt (quadraticTest R) x x :=
      quadraticTest_hasFDerivAt (lt_of_le_of_lt (le_max_right _ _) hR) hx
    rw [hgrad.gradient]
  · have hz : fderiv ℝ f x = 0 := by
      by_contra hne
      have hx' := hr (subset_closure hne)
      rw [mem_closedBall_iff_norm, sub_zero] at hx'
      exact hx (lt_of_le_of_lt (hx'.trans (le_max_left _ _)) hR)
    simp [hz]

/-- The derivative at one of the homogeneous quadratic energy determines the
mixed Euler pairing. The bilinear form is symmetric and continuous. -/
theorem mixed_energy_eq_of_scaling {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ u v : F, B u v = B v u)
    {v : ℝ → F} {w : F} (hv : HasDerivAt v w 1) (m : ℝ)
    (hscale : (fun b => B (v b) (v b)) =ᶠ[𝓝 (1 : ℝ)]
      fun b => b ^ (1 - m) * B (v 1) (v 1)) :
    2 * B w (v 1) = (1 - m) * B (v 1) (v 1) := by
  have hd₁ := B.hasDerivAt_of_bilinear (fun _ => hv) (fun _ => hv)
  have hd₂ := (Real.hasDerivAt_rpow_const (x := 1) (p := 1 - m)
    (Or.inl one_ne_zero)).mul_const (B (v 1) (v 1))
  have heq := hscale.deriv_eq
  rw [hd₁.deriv, hd₂.deriv] at heq
  rw [hB (v 1) w, Real.one_rpow, mul_one] at heq
  linarith

omit [InnerProductSpace ℝ E] [BorelSpace E] in
/-- Positivity of the quadratic energy on the frequency side. A continuous
profile which is nonzero at a nonzero frequency gives a strictly positive energy. -/
theorem spectral_energy_pos {μ : Measure E} [μ.IsOpenPosMeasure]
    {g : E → ℂ} (hg : Continuous g)
    (hi : Integrable (fun ξ => (2 * Real.pi * ‖ξ‖) * ‖g ξ‖ ^ 2) μ)
    {ξ : E} (hξ : ξ ≠ 0) (hng : g ξ ≠ 0) :
    0 < ∫ η, (2 * Real.pi * ‖η‖) * ‖g η‖ ^ 2 ∂μ := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := ξ) (by fun_prop) hi
  · intro η
    positivity
  · exact ne_of_gt (mul_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ))
      (pow_pos (norm_pos_iff.mpr hng) 2))

section Homogeneity

variable [FiniteDimensional ℝ E]

/-- Change of variables in the Fourier transform under a positive dilation. -/
theorem fourier_dilation (f : E → ℂ) {R : ℝ} (hR : 0 < R) (ξ : E) :
    𝓕 (fun x => f (R • x)) ξ =
      (R ^ Module.finrank ℝ E)⁻¹ • (𝓕 f) (R⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  convert Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => Real.fourierChar (-⟪x, R⁻¹ • ξ⟫) • f x) R (hR := hR.le) using 3
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  congr 2
  field_simp [hR.ne']

/-- The positive first-order Fourier multiplier with symbol `2π‖ξ‖`. -/
noncomputable def halfLaplacian (f : E → ℝ) (x : E) : ℝ :=
  (𝓕⁻ (fun ξ : E => (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 fun y => (f y : ℂ)) ξ) x).re

theorem halfLaplacian_dilation (f : E → ℝ) {R : ℝ} (hR : 0 < R) (x : E) :
    halfLaplacian (fun y => f (R • y)) x = R * halfLaplacian f (R • x) := by
  let D := Module.finrank ℝ E
  let F := 𝓕 (fun y : E => (f y : ℂ))
  have hd (ξ : E) : 𝓕 (fun y : E => (f (R • y) : ℂ)) ξ = (R ^ D)⁻¹ • F (R⁻¹ • ξ) :=
    fourier_dilation (E := E) (fun y : E => (f y : ℂ)) hR ξ
  simp only [halfLaplacian, Real.fourierInv_eq]
  simp_rw [hd]
  have hphase (ξ : E) : ⟪R⁻¹ • ξ, R • x⟫ = ⟪ξ, x⟫ := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hR.ne']
  have hshape (ξ : E) :
      Real.fourierChar ⟪ξ, x⟫ •
        ((2 * Real.pi * ‖ξ‖ : ℝ) • ((R ^ D)⁻¹ • F (R⁻¹ • ξ))) =
      (R * (R ^ D)⁻¹) • (Real.fourierChar ⟪R⁻¹ • ξ, R • x⟫ •
        ((2 * Real.pi * ‖R⁻¹ • ξ‖ : ℝ) • F (R⁻¹ • ξ))) := by
    rw [hphase, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_pow]
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp [hRc]
  simp_rw [hshape]
  let K (ξ : E) := Real.fourierChar ⟪ξ, R • x⟫ • ((2 * Real.pi * ‖ξ‖ : ℝ) • F ξ)
  rw [integral_smul]
  change ((R * (R ^ D)⁻¹) • (∫ ξ, K (R⁻¹ • ξ))).re = R * (∫ ξ, K ξ).re
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) K hR.le,
    smul_smul, inv_mul_cancel_right₀ (pow_ne_zero D hR.ne'), Complex.smul_re]
  rfl

/-- Positive dilation changes the physical quadratic energy by the degree
`1 - dim E`. -/
theorem halfLaplacian_energy_dilation (f : E → ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ x, f (R • x) * halfLaplacian (fun y => f (R • y)) x) =
    R ^ (1 - (Module.finrank ℝ E : ℝ)) * ∫ x, f x * halfLaplacian f x := by
  simp_rw [halfLaplacian_dilation f hR, mul_left_comm (f (R • _)) R]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => f x * halfLaplacian f x) R (hR := hR.le)]
  rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_natCast]
  simp [div_eq_mul_inv, mul_assoc]

theorem halfLaplacian_const_mul (f : E → ℝ) (c : ℝ) (x : E) :
    halfLaplacian (fun y => c * f y) x = c * halfLaplacian f x := by
  have hFourier (ξ : E) : (𝓕 fun y : E => ((c * f y : ℝ) : ℂ)) ξ =
      c • (𝓕 fun y : E => (f y : ℂ)) ξ := by
    simp_rw [Real.fourier_eq, Complex.ofReal_mul, ← Complex.real_smul,
      smul_comm (Real.fourierChar _) c, integral_smul]
  simp_rw [halfLaplacian, Real.fourierInv_eq, hFourier,
    smul_comm (2 * Real.pi * ‖_‖ : ℝ) c, smul_comm (Real.fourierChar _) c,
    integral_smul, Complex.smul_re]
  rfl

theorem halfLaplacian_quadraticTest_dilation {R : ℝ} (hR : 0 < R) (x : E) :
    halfLaplacian (quadraticTest R) x = R * halfLaplacian (quadraticTest 1) (R⁻¹ • x) := by
  conv_lhs => rw [show quadraticTest (E := E) R = (fun y => R ^ 2 * quadraticTest 1 (R⁻¹ • y)) from
    funext (quadraticTest_dilation hR)]
  rw [halfLaplacian_const_mul, halfLaplacian_dilation (quadraticTest 1) (inv_pos.mpr hR)]
  field_simp [hR.ne']

private theorem integral_even_re_fold {F : E → ℂ} {u : E → ℝ} (hF : Integrable F)
    (hpoint : ∀ ξ, (F ξ + F (-ξ)).re = 2 * u ξ) :
    (∫ ξ, F ξ).re = ∫ ξ, u ξ := by
  have hp : MeasurePreserving (fun ξ : E => -ξ) (volume : Measure E) volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  have hineg : Integrable (fun ξ : E => F (-ξ)) := hp.integrable_comp_of_integrable hF
  have hneg : ∫ ξ, F (-ξ) = ∫ ξ, F ξ :=
    hp.integral_comp (Homeomorph.neg E).measurableEmbedding F
  have hsum : (∫ ξ, F ξ + F (-ξ)) = (∫ ξ, F ξ) + ∫ ξ, F ξ := by
    rw [integral_add hF hineg, hneg]
  have him : ∫ ξ, Complex.re (F ξ + F (-ξ)) = Complex.re (∫ ξ, F ξ + F (-ξ)) :=
    integral_re (hF.add hineg)
  simp_rw [hpoint] at him
  rw [hsum, Complex.add_re, integral_const_mul] at him
  linarith

private theorem cosine_phase_identity (t : ℝ) (w : ℂ) :
    ((Real.fourierChar t : ℂ) * w + (Real.fourierChar (-t) : ℂ) * w).re =
      2 * (Real.cos (2 * Real.pi * t) * w.re) := by
  rw [← add_mul]
  have hstar : -(↑(2 * Real.pi * t) * Complex.I) =
      (starRingEnd ℂ) (↑(2 * Real.pi * t) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  simp only [Real.fourierChar_apply, mul_neg, Complex.ofReal_neg, neg_mul]
  rw [hstar, Complex.exp_conj, Complex.add_conj, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]

/-- A real cosine formula for the inverse Fourier transform of an even multiplier. -/
theorem inverseFourier_re_eq_cosineTransform {g : E → ℂ} (hg : Integrable g)
    (he : Function.Even g) (x : E) :
    (𝓕⁻ g x).re = cosineTransform volume (fun ξ => (g ξ).re) x := by
  let F (ξ : E) := Real.fourierChar ⟪ξ, x⟫ • g ξ
  have hi : Integrable F := by
    rw [show F = (fun ξ => Real.fourierChar (-⟪ξ, -x⟫) • g ξ) from by funext; simp [F]]
    exact (Real.fourierIntegral_convergent_iff (-x)).mpr hg
  rw [Real.fourierInv_eq, cosineTransform]
  refine integral_even_re_fold (F := F) hi fun ξ => ?_
  simpa only [F, he ξ, inner_neg_left, Circle.smul_def, smul_eq_mul] using
    cosine_phase_identity ⟪ξ, x⟫ (g ξ)

set_option maxHeartbeats 800000 in
/-- The multiplier of any smooth compact even profile has a cosine
representation with integrable absolute second moment. -/
theorem even_multiplier_cosine {φ : E → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (he : Function.Even φ) :
    ∃ g : E → ℝ, Integrable g ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) ∧
      ∀ x : E, halfLaplacian φ x = cosineTransform volume g x := by
  let q := fun x : E => (φ x : ℂ)
  have hq_smooth : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff (n := ∞)).comp hs
  have hq_compact : HasCompactSupport q := hc.comp_left (g := Complex.ofReal) (by simp)
  let Q := hq_compact.toSchwartzMap hq_smooth
  let g (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  have hQ (ξ : E) : (𝓕 Q) ξ = (𝓕 q) ξ := rfl
  have hgnorm (ξ : E) : ‖g ξ‖ = (2 * Real.pi) * (‖ξ‖ ^ (1 : ℕ) * ‖(𝓕 Q) ξ‖) := by
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
    ring
  have hg_cont : Continuous g := by
    have hFt : Continuous (𝓕 q) := (𝓕 Q).continuous
    fun_prop
  have hg : Integrable g := by
    exact (((𝓕 Q).integrable_pow_mul volume 1).const_mul (2 * Real.pi)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (hgnorm ξ).le)
  have hgp : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖(g ξ).re‖) := by
    refine (((𝓕 Q).integrable_pow_mul volume 3).const_mul (2 * Real.pi)).mono'
      (by exact (by fun_prop : Continuous fun ξ => ‖ξ‖ ^ 2 * ‖(g ξ).re‖).aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ‖ξ‖ ^ 2 * ‖g ξ‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ = _ := by rw [hgnorm]; ring
  have heven : Function.Even g := by
    intro ξ
    have heq : q ∘ (LinearIsometryEquiv.neg ℝ (E := E)) = q := by
      funext ξ
      change (φ (-ξ) : ℂ) = (φ ξ : ℂ)
      exact congrArg Complex.ofReal (he ξ)
    dsimp [g]
    rw [norm_neg]
    have hFourier := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := E)) q ξ
    rw [heq] at hFourier
    change 𝓕 q ξ = 𝓕 q (-ξ) at hFourier
    rw [← hFourier]
  have hreal (x : E) : halfLaplacian φ x =
      cosineTransform volume (fun ξ => (g ξ).re) x := inverseFourier_re_eq_cosineTransform hg heven x
  have hgre : Integrable (fun ξ => (g ξ).re) :=
    hg.norm.mono' ((Complex.continuous_re.comp hg_cont).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => Complex.abs_re_le_norm _)
  exact ⟨_, hgre, hgp, hreal⟩

/-- Specialization to the explicit cutoff used for the existence theorem. -/
theorem quadraticTest_multiplier_cosine :
    ∃ g : E → ℝ, Integrable g ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) ∧
      ∀ x : E, halfLaplacian (quadraticTest 1) x = cosineTransform volume g x :=
  even_multiplier_cosine (quadraticTest_smooth 1) (quadraticTest_hasCompactSupport zero_lt_one)
    (quadraticTest_even 1)

theorem quadraticTest_multiplier_bound :
    ∃ C : ℝ, ∀ x : E,
      ‖halfLaplacian (quadraticTest 1) x - halfLaplacian (E := E) (quadraticTest 1) 0‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨g, hg, hg₂, heq⟩ := quadraticTest_multiplier_cosine (E := E)
  simp_rw [heq]
  exact ⟨_, cosineTransform_quadratic_bound hg hg₂⟩

/-- The physical pairing with the first-order multiplier equals its Fourier
pairing. The displayed integrability assumptions justify taking real parts. -/
theorem halfLaplacian_energy_spectral {f : E → ℝ}
    (hf : Integrable (fun x : E => (f x : ℂ)))
    (hm : Integrable (fun ξ : E => (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 fun x => (f x : ℂ)) ξ))
    (hp : Integrable (fun x : E => (f x : ℂ) *
      (𝓕⁻ (fun ξ : E => (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 fun y => (f y : ℂ)) ξ)) x))
    (hs : Integrable (fun ξ : E => (2 * Real.pi * ‖ξ‖) * ‖(𝓕 fun x => (f x : ℂ)) ξ‖ ^ 2)) :
    (∫ x, f x * halfLaplacian f x) =
      ∫ ξ, (2 * Real.pi * ‖ξ‖) * ‖(𝓕 fun x => (f x : ℂ)) ξ‖ ^ 2 := by
  let q (x : E) := (f x : ℂ)
  let g (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  let k (ξ : E) := (2 * Real.pi * ‖ξ‖) * ‖(𝓕 q) ξ‖ ^ 2
  have hswap := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (L := innerₗ E) (e := Real.fourierChar) (innerSL ℂ) Real.continuous_fourierChar
    (by exact continuous_inner (𝕜 := ℝ)) hf hm
  rw [flip_innerₗ] at hswap
  change (∫ ξ, inner ℂ (𝓕 q ξ) (g ξ)) = ∫ x, inner ℂ (q x) (𝓕⁻ g x) at hswap
  have hL (ξ : E) : inner ℂ (𝓕 q ξ) (g ξ) = (k ξ : ℂ) := by
    rw [show g ξ = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 q ξ from rfl,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [k, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rfl
  have hR (x : E) : inner ℂ (q x) (𝓕⁻ g x) = q x * 𝓕⁻ g x := by
    change (𝓕⁻ g x) * (starRingEnd ℂ) (q x) = q x * 𝓕⁻ g x
    rw [show (starRingEnd ℂ) (q x) = q x from Complex.conj_ofReal _, mul_comm]
  simp_rw [hL, hR] at hswap
  have hsr : (∫ ξ, k ξ) = Complex.re (∫ ξ, (k ξ : ℂ)) := by
    have hi : Integrable (fun ξ => (k ξ : ℂ)) := Complex.ofRealCLM.integrable_comp hs
    have he := integral_re hi
    change (∫ ξ, Complex.re (k ξ : ℂ)) = Complex.re (∫ ξ, (k ξ : ℂ)) at he
    simpa only [Complex.ofReal_re] using he
  have hpr : (∫ x, f x * halfLaplacian f x) = Complex.re (∫ x, q x * 𝓕⁻ g x) := by
    have he := integral_re hp
    change (∫ x, Complex.re (q x * 𝓕⁻ g x)) = Complex.re (∫ x, q x * 𝓕⁻ g x) at he
    simpa only [q, halfLaplacian, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using he
  rw [hpr, ← hswap, ← hsr]

/-- Every nonzero smooth compact profile has strictly positive first-order
Fourier energy. -/
theorem halfLaplacian_energy_pos [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0) :
    0 < ∫ x, f x * halfLaplacian f x := by
  let q (x : E) := (f x : ℂ)
  have hqs : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff (n := ∞)).comp hf
  have hqc : HasCompactSupport q := hc.comp_left (g := Complex.ofReal) (by simp)
  let Q := hqc.toSchwartzMap hqs
  let g (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  let k (ξ : E) := (2 * Real.pi * ‖ξ‖) * ‖(𝓕 q) ξ‖ ^ 2
  have hq : Integrable q := Q.integrable
  have hQ (ξ : E) : (𝓕 Q) ξ = 𝓕 q ξ := rfl
  have hh : Continuous (𝓕 q) := (𝓕 Q).continuous
  have hg_cont : Continuous g := by fun_prop
  have hgnorm (ξ : E) : ‖g ξ‖ = (2 * Real.pi) * (‖ξ‖ ^ (1 : ℕ) * ‖(𝓕 Q) ξ‖) := by
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
    ring
  have hg : Integrable g :=
    (((𝓕 Q).integrable_pow_mul volume 1).const_mul (2 * Real.pi)).mono'
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun ξ => (hgnorm ξ).le)
  have hG (x : E) : ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hGcont : Continuous (𝓕⁻ g) := by
    have hgF : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg
    simp_rw [Real.fourierInv_eq_fourier_comp_neg]
    have h : 𝓕 (fun ξ => g (-ξ)) = fun x => 𝓕 g (-x) := by
      funext x
      rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg]
    rw [h]
    exact hgF.comp continuous_neg
  have hp : Integrable (fun x => q x * 𝓕⁻ g x) volume := by
    have hhq := hq.bdd_mul hGcont.aestronglyMeasurable (Eventually.of_forall hG)
    simpa only [mul_comm] using hhq
  have hk : Integrable k := by
    let M := SchwartzMap.seminorm ℂ 0 0 (𝓕 Q)
    have hm (ξ : E) : ‖𝓕 q ξ‖ ≤ M := by
      rw [← hQ]
      exact (𝓕 Q).norm_le_seminorm ℂ ξ
    refine (((𝓕 Q).integrable_pow_mul volume 1).const_mul ((2 * Real.pi) * M)).mono'
      (by exact (by fun_prop : Continuous k).aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k ξ by dsimp [k]; positivity)]
    calc
      k ξ ≤ (2 * Real.pi * ‖ξ‖) * (M * ‖𝓕 q ξ‖) := by
        dsimp [k]
        rw [pow_two]
        gcongr
        exact hm ξ
      _ = _ := by rw [hQ]; ring
  have hNQ : 𝓕 Q ≠ 0 := by
    intro hz
    apply hn
    have hzQ : Q = 0 := by
      have hi := FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) Q
      rw [hz, FourierTransform.fourierInv_zero] at hi
      exact hi.symm
    funext x
    have hx := congrArg (fun u : 𝓢(E, ℂ) => u x) hzQ
    change (f x : ℂ) = 0 at hx
    exact_mod_cast hx
  have hex : ∃ ξ : E, ξ ≠ 0 ∧ (𝓕 Q) ξ ≠ 0 := by
    by_contra! hz
    apply hNQ
    apply SchwartzMap.ext
    intro x
    have hsubset : ({(0 : E)}ᶜ : Set E) ⊆ {ξ | (𝓕 Q) ξ = 0} :=
      fun y hy => hz y (by simpa using hy)
    have hc' : IsClosed {ξ : E | (𝓕 Q) ξ = 0} := isClosed_eq (𝓕 Q).continuous continuous_const
    have hall := closure_minimal hsubset hc'
    rw [(dense_compl_singleton (0 : E)).closure_eq] at hall
    exact hall (mem_univ x)
  obtain ⟨ξ, hξ, hnξ⟩ := hex
  rw [halfLaplacian_energy_spectral hq hg hp hk]
  exact spectral_energy_pos hh hk hξ (by rw [← hQ]; exact hnξ)

private theorem complexFourier_continuous {u : E → ℂ} (hu : Integrable u) :
    Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hu

private theorem complexInverseFourier_continuous {u : E → ℂ} (hu : Integrable u) :
    Continuous (𝓕⁻ u) := by
  have h : 𝓕⁻ u = fun x => 𝓕 u (-x) := funext (Real.fourierInv_eq_fourier_neg u)
  rw [h]
  exact (complexFourier_continuous hu).comp continuous_neg

private theorem compact_profile_fourier_data {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x : E => (f x : ℂ)) ∧
      Integrable (fun ξ : E => (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 fun x => (f x : ℂ)) ξ) := by
  let q (x : E) := (f x : ℂ)
  have hq_cont : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff (n := ∞)).comp hf
  have hq_comp : HasCompactSupport q := hc.comp_left (g := Complex.ofReal) (by simp)
  let Q := hq_comp.toSchwartzMap hq_cont
  have hq : Integrable q := Q.integrable
  let G (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  have hg : Integrable G := by
    have hgNorm (ξ : E) : ‖G ξ‖ = (2 * Real.pi) * (‖ξ‖ ^ (1 : ℕ) * ‖(𝓕 Q) ξ‖) := by
      have hQ (ξ : E) : (𝓕 Q) ξ = (𝓕 q) ξ := rfl
      dsimp [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
      ring
    have hFc := complexFourier_continuous hq
    exact (((𝓕 Q).integrable_pow_mul volume 1).const_mul (2 * Real.pi)).mono'
      (by exact (by fun_prop : Continuous G).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => (hgNorm ξ).le)
  exact ⟨hq, hg⟩

/-- The mixed physical-space pairing equals the real part of its weighted
Fourier inner product. -/
theorem halfLaplacian_mixed_spectral {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x, f x * halfLaplacian g x) =
      ∫ ξ, (2 * Real.pi * ‖ξ‖) * (inner ℂ (𝓕 (fun x => (f x : ℂ)) ξ)
        (𝓕 (fun x => (g x : ℂ)) ξ)).re := by
  let q (x : E) := (f x : ℂ)
  let u (x : E) := (g x : ℂ)
  let G (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 u) ξ
  obtain ⟨hq, _⟩ := compact_profile_fourier_data hf hc
  obtain ⟨hu, hG⟩ := compact_profile_fourier_data hg hgc
  have hFc : Continuous (𝓕 q) := complexFourier_continuous hq
  have hUc : Continuous (𝓕 u) := complexFourier_continuous hu
  have hGc : Continuous G := by fun_prop
  have hpc : Continuous (𝓕⁻ G) := complexInverseFourier_continuous hG
  have hswap := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (L := innerₗ E) (e := Real.fourierChar) (innerSL ℂ) Real.continuous_fourierChar
    (by exact continuous_inner (𝕜 := ℝ)) hq hG
  rw [flip_innerₗ] at hswap
  change (∫ ξ, inner ℂ (𝓕 q ξ) (G ξ)) = ∫ x, inner ℂ (q x) (𝓕⁻ G x) at hswap
  have hiF : Integrable (fun ξ => inner ℂ (𝓕 q ξ) (G ξ)) := by
    refine (hG.norm.const_mul (∫ x, ‖q x‖)).mono' ((hFc.inner hGc).aestronglyMeasurable) ?_
    filter_upwards with ξ
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm q ξ) (norm_nonneg _))
  have hphys (x : E) : inner ℂ (q x) (𝓕⁻ G x) = q x * 𝓕⁻ G x := by
    change (𝓕⁻ G x) * (starRingEnd ℂ) (q x) = q x * 𝓕⁻ G x
    rw [show (starRingEnd ℂ) (q x) = q x from Complex.conj_ofReal _, mul_comm]
  have hiP : Integrable (fun x => inner ℂ (q x) (𝓕⁻ G x)) := by
    simp_rw [hphys]
    have hcF (x : E) : ‖𝓕⁻ G x‖ ≤ ∫ ξ, ‖G ξ‖ := by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
    simpa only [mul_comm] using hq.bdd_mul hpc.aestronglyMeasurable (Eventually.of_forall hcF)
  have hi := congrArg Complex.re hswap
  rw [← show (∫ ξ, Complex.re (inner ℂ (𝓕 q ξ) (G ξ))) =
      Complex.re (∫ ξ, inner ℂ (𝓕 q ξ) (G ξ)) from integral_re hiF,
      ← show (∫ x, Complex.re (inner ℂ (q x) (𝓕⁻ G x))) =
      Complex.re (∫ x, inner ℂ (q x) (𝓕⁻ G x)) from integral_re hiP] at hi
  have hleft (ξ : E) : Complex.re (inner ℂ (𝓕 q ξ) (G ξ)) =
      (2 * Real.pi * ‖ξ‖) * (inner ℂ (𝓕 q ξ) (𝓕 u ξ)).re := by
    rw [show G ξ = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 u ξ from rfl, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hright (x : E) : Complex.re (inner ℂ (q x) (𝓕⁻ G x)) =
      f x * halfLaplacian g x := by
    rw [hphys]
    simp only [q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  simp_rw [hleft, hright] at hi
  exact hi.symm

/-- The first-order multiplier is symmetric on smooth compact profiles. -/
theorem halfLaplacian_symmetric {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x, f x * halfLaplacian g x) = ∫ x, g x * halfLaplacian f x := by
  rw [halfLaplacian_mixed_spectral hf hc hg hgc, halfLaplacian_mixed_spectral hg hgc hf hc]
  apply integral_congr_ae
  filter_upwards with ξ
  congr 1
  exact inner_re_symm (𝕜 := ℂ) (𝓕 (fun x => (f x : ℂ)) ξ) (𝓕 (fun x => (g x : ℂ)) ξ)

/-- A compact smooth input gives a smooth pointwise first-order multiplier,
since every absolute moment of the Fourier amplitude is finite. -/
theorem halfLaplacian_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (halfLaplacian f) := by
  let q (x : E) := (f x : ℂ)
  have hqs : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff (n := ∞)).comp hf
  have hqc : HasCompactSupport q := hc.comp_left (g := Complex.ofReal) (by simp)
  let Q := hqc.toSchwartzMap hqs
  let G (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  have hqc' : Continuous (𝓕 q) := (𝓕 Q).continuous
  have hGc : Continuous G := by fun_prop
  have hgnorm (ξ : E) : ‖G ξ‖ = (2 * Real.pi) * (‖ξ‖ * ‖(𝓕 Q) ξ‖) := by
    have hQ (ξ : E) : (𝓕 Q) ξ = (𝓕 q) ξ := rfl
    dsimp [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
    ring
  have hG (k : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ k * ‖G ξ‖) := by
    refine (((𝓕 Q).integrable_pow_mul volume (k + 1)).const_mul (2 * Real.pi)).mono'
      ((continuous_norm.pow k).mul hGc.norm).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hgnorm, pow_succ]
    apply le_of_eq
    ring
  have hF : ContDiff ℝ ∞ (𝓕 G) := Real.contDiff_fourier (N := ⊤) (fun k _ => hG k)
  have hneg : halfLaplacian f = Complex.reCLM ∘ (𝓕 G ∘ Neg.neg) :=
    funext (fun x => congrArg Complex.re (Real.fourierInv_eq_fourier_neg G x))
  rw [hneg]
  exact Complex.reCLM.contDiff.comp (hF.comp contDiff_neg)

private theorem inverseFourier_L2_schwartz_pair (A : Lp (α := E) ℂ 2 volume)
    (U : 𝓢(E, ℂ)) :
    (∫ x : E, U x * (𝓕⁻ A) x) = ∫ ξ : E, (𝓕⁻ U) ξ * A ξ := by
  let B : Lp (α := E) ℂ 2 volume := 𝓕⁻ A
  have ht := Lp.fourierInv_toTemperedDistribution_eq A
  have he := congrArg (fun t : 𝓢'(E, ℂ) => t U) ht.symm
  change (Lp.toTemperedDistribution B) U = (𝓕⁻ (Lp.toTemperedDistribution A)) U at he
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  exact he

private theorem inverseFourier_integral_pair {u g : E → ℂ}
    (hu : Integrable u) (hg : Integrable g) :
    (∫ ξ, (𝓕⁻ u) ξ * g ξ) = ∫ x, u x * (𝓕⁻ g) x := by
  have hc : Continuous (fun p : E × E => ((-innerₗ E) p.1) p.2) := by
    change Continuous (fun p : E × E => -⟪p.1, p.2⟫)
    exact (continuous_inner (𝕜 := ℝ)).neg
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    change -⟪y, x⟫ = -⟪x, y⟫
    rw [real_inner_comm]
  have hswap := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := -innerₗ E) (e := Real.fourierChar) (ContinuousLinearMap.mul ℂ ℂ)
    Real.continuous_fourierChar hc hu hg
  rw [hflip] at hswap
  exact hswap

/-- On an L¹ ∩ L² amplitude the continuous inverse Fourier function is a
representative of the L² inverse Fourier transform. -/
theorem inverseFourier_ae_eq_L2 {g : E → ℂ} (h₁ : Integrable g)
    (h₂ : MemLp g 2 volume) :
    (fun ξ : E => (𝓕⁻ (h₂.toLp g)) ξ) =ᵐ[volume] 𝓕⁻ g := by
  let A : Lp (α := E) ℂ 2 volume := h₂.toLp g
  let B : Lp (α := E) ℂ 2 volume := 𝓕⁻ A
  change (B : E → ℂ) =ᵐ[volume] 𝓕⁻ g
  refine ae_eq_of_integral_contDiff_smul_eq (f := (B : E → ℂ)) (f' := 𝓕⁻ g)
    ((Lp.memLp B).locallyIntegrable (by simp))
    (complexInverseFourier_continuous h₁).locallyIntegrable ?_
  intro v hv hvc
  let u (x : E) := (v x : ℂ)
  have hus : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff (n := ∞)).comp hv
  have huc : HasCompactSupport u := hvc.comp_left (g := Complex.ofReal) (by simp)
  let U := huc.toSchwartzMap hus
  have htest (x : E) : (𝓕⁻ U) x = (𝓕⁻ u) x := congrFun (SchwartzMap.fourierInv_coe U) x
  have hpair : (∫ ξ, (𝓕⁻ U) ξ * A ξ) = ∫ ξ, (𝓕⁻ u) ξ * g ξ := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with ξ hA
    change (𝓕⁻ U) ξ * (h₂.toLp g) ξ = _
    rw [htest, hA]
  exact (inverseFourier_L2_schwartz_pair A U).trans
    (hpair.trans (inverseFourier_integral_pair U.integrable h₁))

private theorem fourierChar_conj (t : ℝ) :
    (starRingEnd ℂ) (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ) := by
  simp only [Real.fourierChar_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem fourier_real_conj (f : E → ℝ) (ξ : E) :
    (starRingEnd ℂ) (𝓕 (fun x => (f x : ℂ)) ξ) = 𝓕 (fun x => (f x : ℂ)) (-ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, fourierChar_conj,
    neg_neg, inner_neg_right]

set_option maxHeartbeats 800000 in
theorem halfLaplacian_inverse_real (f : E → ℝ) (x : E) :
    𝓕⁻ (fun ξ : E => (2 * Real.pi * ‖ξ‖ : ℝ) • 𝓕 (fun y => (f y : ℂ)) ξ) x =
      (halfLaplacian f x : ℂ) := by
  let G (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • 𝓕 (fun y => (f y : ℂ)) ξ
  let F (ξ : E) := Real.fourierChar ⟪ξ, x⟫ • G ξ
  have hG (ξ : E) : (starRingEnd ℂ) (G ξ) = G (-ξ) := by
    simp only [G, Complex.real_smul, map_mul, Complex.conj_ofReal, fourier_real_conj, norm_neg]
  have hF (ξ : E) : (starRingEnd ℂ) (F ξ) = F (-ξ) := by
    simp only [F, Circle.smul_def, smul_eq_mul, map_mul, fourierChar_conj, hG, inner_neg_left]
  have hp : MeasurePreserving (fun ξ : E => -ξ) (volume : Measure E) volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  have hneg : ∫ ξ, F (-ξ) = ∫ ξ, F ξ :=
    hp.integral_comp (Homeomorph.neg E).measurableEmbedding F
  have hs : (starRingEnd ℂ) (∫ ξ, F ξ) = ∫ ξ, F ξ := by
    rw [← integral_conj]
    simp_rw [hF]
    exact hneg
  have hz := congrArg Complex.im hs
  rw [Complex.conj_im] at hz
  change 𝓕⁻ G x = (Complex.re (𝓕⁻ G x) : ℂ)
  rw [show 𝓕⁻ G x = ∫ ξ, F ξ from Real.fourierInv_eq G x]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

end Homogeneity

section Plancherel

variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

private theorem integral_sq_norm_lp (v : Lp (α := E) ℂ 2 volume) :
    (∫ x, ‖v x‖ ^ 2) = ‖v‖ ^ 2 := by
  calc
    _ = ∫ x, RCLike.re (inner ℂ (v x) (v x)) := by
      simp only [← @norm_sq_eq_re_inner ℂ]
    _ = _ := by rw [integral_re (L2.integrable_inner v v), ← L2.inner_def,
      ← @norm_sq_eq_re_inner ℂ]

private theorem integral_sq_norm_sum_lp (v : ι → Lp (α := E) ℂ 2 volume) :
    (∫ x, ∑ i, ‖v i x‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  rw [integral_finsetSum Finset.univ (f := fun i x => ‖v i x‖ ^ 2)
    (fun i _ => ((Lp.memLp (v i)).norm).integrable_sq)]
  simp_rw [integral_sq_norm_lp]

private theorem mass_cancellation_of_spectral_partition
    (D : ι → Lp (α := E) ℂ 2 volume) (A : Lp (α := E) ℂ 2 volume)
    (hpartition : (fun ξ => ∑ i, ‖(𝓕 (D i)) ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ => ‖(𝓕 A) ξ‖ ^ 2)) :
    (∫ x, (∑ i, ‖D i x‖ ^ 2) - ‖A x‖ ^ 2) = 0 := by
  have hsum : Integrable (fun x : E => ∑ i, ‖D i x‖ ^ 2) :=
    integrable_finsetSum Finset.univ (f := fun i x => ‖D i x‖ ^ 2)
      (fun i _ => ((Lp.memLp (D i)).norm).integrable_sq)
  rw [integral_sub hsum ((Lp.memLp A).norm.integrable_sq),
    integral_sq_norm_sum_lp, integral_sq_norm_lp, sub_eq_zero]
  let D' (i : ι) : Lp (α := E) ℂ 2 volume := 𝓕 (D i)
  let A' : Lp (α := E) ℂ 2 volume := 𝓕 A
  have hD (i : ι) : ‖D i‖ = ‖D' i‖ := (Lp.norm_fourier_eq (D i)).symm
  have hA : ‖A'‖ = ‖A‖ := Lp.norm_fourier_eq A
  simp_rw [hD, ← hA, ← integral_sq_norm_sum_lp D', ← integral_sq_norm_lp A']
  exact integral_congr_ae hpartition

/-- Plancherel cancellation from the coordinate derivative and first-order multiplier
moduli, with the pointwise sum over an arbitrary orthonormal basis. -/
theorem mass_cancellation_of_multipliers
    (b : OrthonormalBasis ι ℝ E)
    (D : ι → Lp (α := E) ℂ 2 volume) (A : Lp (α := E) ℂ 2 volume)
    {F : E → ℂ}
    (hD : ∀ i, ∀ᵐ ξ ∂volume, ‖(𝓕 (D i)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ⟪ξ, b i⟫ ^ 2 * ‖F ξ‖ ^ 2)
    (hA : ∀ᵐ ξ ∂volume, ‖(𝓕 A) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖F ξ‖ ^ 2) :
    (∫ x, (∑ i, ‖D i x‖ ^ 2) - ‖A x‖ ^ 2) = 0 := by
  apply mass_cancellation_of_spectral_partition D A
  have hD' : ∀ᵐ ξ ∂volume, ∀ i, ‖(𝓕 (D i)) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ⟪ξ, b i⟫ ^ 2 * ‖F ξ‖ ^ 2 := ae_all_iff.mpr hD
  filter_upwards [hD', hA] with ξ hDξ hAξ
  rw [hAξ]
  simp_rw [hDξ, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]

set_option maxHeartbeats 1000000 in
/-- Plancherel's mass cancellation for the concrete physical half-Laplacian. -/
theorem mass_cancellation {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖fderiv ℝ f x‖ ^ 2 - halfLaplacian f x ^ 2) = 0 := by
  let q (x : E) := (f x : ℂ)
  have hqs : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff (n := ∞)).comp hf
  have hqc : HasCompactSupport q := hc.comp_left (g := Complex.ofReal) (by simp)
  let Q := hqc.toSchwartzMap hqs
  let g (ξ : E) := (2 * Real.pi * ‖ξ‖ : ℝ) • (𝓕 q) ξ
  have hg₁ : Integrable g := (compact_profile_fourier_data hf hc).2
  have hgCont : Continuous g := by
    have hFc : Continuous (𝓕 q) := (𝓕 Q).continuous
    fun_prop
  have hgnorm (ξ : E) : ‖g ξ‖ = (2 * Real.pi * ‖ξ‖) * ‖(𝓕 Q) ξ‖ := by
    have hQ (ξ : E) : (𝓕 Q) ξ = (𝓕 q) ξ := rfl
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
  have hg₂ : MemLp g 2 volume := by
    let M := SchwartzMap.seminorm ℂ 0 0 (𝓕 Q)
    apply (memLp_two_iff_integrable_sq_norm hgCont.aestronglyMeasurable).mpr
    refine (((𝓕 Q).integrable_pow_mul volume 2).const_mul ((2 * Real.pi) ^ 2 * M)).mono'
      (hgCont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hgnorm]
    have hM : ‖(𝓕 Q) ξ‖ ≤ M := (𝓕 Q).norm_le_seminorm ℂ ξ
    calc
      _ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * (M * ‖(𝓕 Q) ξ‖) := by
        have hsq : ‖(𝓕 Q) ξ‖ ^ 2 ≤ M * ‖(𝓕 Q) ξ‖ := by
          calc
            ‖(𝓕 Q) ξ‖ ^ 2 = ‖(𝓕 Q) ξ‖ * ‖(𝓕 Q) ξ‖ := pow_two _
            _ ≤ _ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  let A : Lp (α := E) ℂ 2 volume := 𝓕⁻ (hg₂.toLp g)
  have hAmul : ∀ᵐ ξ ∂volume, ‖(𝓕 A) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 Q) ξ‖ ^ 2 := by
    have hA : 𝓕 A = hg₂.toLp g := FourierInvPair.fourier_fourierInv_eq _
    filter_upwards [hg₂.coeFn_toLp] with ξ hξ
    rw [hA, hξ, hgnorm]
    ring
  have hAphys : (A : E → ℂ) =ᵐ[volume] (fun x => (halfLaplacian f x : ℂ)) := by
    filter_upwards [inverseFourier_ae_eq_L2 hg₁ hg₂] with x hx
    exact hx.trans (halfLaplacian_inverse_real f x)
  let b := stdOrthonormalBasis ℝ E
  let d (i : Fin (Module.finrank ℝ E)) : 𝓢(E, ℂ) := LineDeriv.lineDerivOp (b i) Q
  let D (i : Fin (Module.finrank ℝ E)) : Lp (α := E) ℂ 2 volume := (d i).toLp 2
  have hDmul (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ ξ ∂volume, ‖(𝓕 (D i)) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ⟪ξ, b i⟫ ^ 2 * ‖(𝓕 Q) ξ‖ ^ 2 := by
    filter_upwards [(𝓕 (d i)).coeFn_toLp 2 volume] with ξ hξ
    have hD : 𝓕 (D i) = (𝓕 (d i)).toLp 2 := (d i).toLp_fourier_eq
    rw [hD, hξ]
    have hgrowth : (fun y : E => ⟪y, b i⟫).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b i)).hasTemperateGrowth
    have hmul : 𝓕 (d i) =
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (fun y : E => ⟪y, b i⟫) (𝓕 Q) := by
      convert SchwartzMap.fourier_lineDerivOp_eq Q (b i) using 1
      push_cast
      rfl
    rw [hmul, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgrowth,
      norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs (2 * Real.pi), abs_of_nonneg (by positivity),
      Real.norm_eq_abs ⟪ξ, b i⟫]
    simp only [mul_pow, sq_abs]
    ring
  have hDphys (i : Fin (Module.finrank ℝ E)) :
      (D i : E → ℂ) =ᵐ[volume] fun x => (fderiv ℝ f x (b i) : ℂ) := by
    filter_upwards [(d i).coeFn_toLp 2 volume] with x hx
    have hDerivative : HasFDerivAt q (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
    have hd : (d i) x = (fderiv ℝ f x (b i) : ℂ) := by
      rw [show (d i) x = lineDeriv ℝ q x (b i) from SchwartzMap.lineDerivOp_apply _ _ _,
        hDerivative.differentiableAt.lineDeriv_eq_fderiv, hDerivative.fderiv]
      rfl
    exact hx.trans hd
  have hsum := mass_cancellation_of_multipliers b D A hDmul hAmul
  rw [← hsum]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hDphys, hAphys] with x hxD hxA
  simp_rw [hxD, hxA, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
    rw [← toDual_gradient]
    exact ((InnerProductSpace.toDual ℝ E).norm_map _).symm
  simp_rw [← inner_gradient_left, b.sum_sq_inner_left, hnorm]

end Plancherel

section WeightedTail

variable [FiniteDimensional ℝ E]

/-- Far from a fixed support ball, the nonsingular kernel integral decays at
the order dictated by its denominator. -/
theorem far_field_kernel_bound {f : E → ℝ} (hf : Integrable f) {r : ℝ} (hr : 1 ≤ r)
    (hsupp : ∀ y, r < ‖y‖ → f y = 0) {x : E} (hx : 2 * r ≤ ‖x‖) (k : ℕ) :
    ‖∫ y : E, f y / ‖x - y‖ ^ k‖ ≤
      (4 / (1 + ‖x‖)) ^ k * (∫ y, ‖f y‖) := by
  have hpoint (y : E) : ‖f y / ‖x - y‖ ^ k‖ ≤ (4 / (1 + ‖x‖)) ^ k * ‖f y‖ := by
    by_cases hy : ‖y‖ ≤ r
    · have htriangle := norm_sub_norm_le x y
      have hd : 0 < ‖x - y‖ := by linarith
      have hc : 1 / ‖x - y‖ ≤ 4 / (1 + ‖x‖) := by
        apply (div_le_div_iff₀ hd (by positivity)).mpr
        linarith
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ‖x - y‖) hc k
      rw [one_div_pow] at hp
      rw [norm_div, Real.norm_eq_abs (‖x - y‖ ^ k), abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hp) (norm_nonneg _)
    · simp [hsupp y (lt_of_not_ge hy)]
  calc
    _ ≤ ∫ y, ‖f y / ‖x - y‖ ^ k‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (4 / (1 + ‖x‖)) ^ k * ‖f y‖ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hf.norm.const_mul _) (Eventually.of_forall hpoint)
    _ = _ := integral_const_mul _ _

/-- The far-field kernel description and continuity control the multiplier on
all of space. This lemma isolates the off-support representation from the
compact-region estimate. -/
theorem global_decay_of_far_field_kernel {f a : E → ℝ} (hf : Integrable f) (ha : Continuous a)
    {r c : ℝ} (hr : 1 ≤ r) (hsupp : ∀ y, r < ‖y‖ → f y = 0) (k : ℕ)
    (ha_kernel : ∀ x, 2 * r ≤ ‖x‖ → a x = c * ∫ y : E, f y / ‖x - y‖ ^ k) :
    ∃ C : ℝ, ∀ x : E, ‖a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ)) := by
  have hc : Continuous (fun x : E => a x * (1 + ‖x‖) ^ k) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (2 * r)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C (‖c‖ * 4 ^ k * ∫ y, ‖f y‖), fun x => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hx : ‖x‖ ≤ 2 * r
  · apply le_trans _ (le_max_left _ _)
    have hxmem : x ∈ Metric.closedBall (0 : E) (2 * r) := by
      simpa [mem_closedBall_iff_norm] using hx
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 + ‖x‖ by positivity)]
      using hC x hxmem
  · apply le_trans _ (le_max_right _ _)
    rw [ha_kernel x (le_of_lt (lt_of_not_ge hx)), norm_mul]
    calc
      _ ≤ (‖c‖ * ((4 / (1 + ‖x‖)) ^ k * ∫ y, ‖f y‖)) * (1 + ‖x‖) ^ k := by
        gcongr
        exact far_field_kernel_bound hf hr hsupp (le_of_lt (lt_of_not_ge hx)) k
      _ = _ := by rw [div_pow]; field_simp

/-- For a profile with decay of order `d`, the square has a finite absolute
second moment when `2d - 2` exceeds the dimension. -/
theorem weightedSquare_integrable_of_decay {a : E → ℝ} (ha : Continuous a)
    {d C : ℝ} (hd : (Module.finrank ℝ E : ℝ) < 2 * d - 2)
    (hdecay : ∀ x : E, ‖a x‖ ≤ C * (1 + ‖x‖) ^ (-d)) :
    Integrable (fun x => (1 + ‖x‖) ^ 2 * a x ^ 2) := by
  refine ((integrable_one_add_norm (μ := (volume : Measure E)) hd).const_mul (C ^ 2)).mono'
    (by exact (by fun_prop : Continuous (fun x => (1 + ‖x‖) ^ 2 * a x ^ 2)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hbase : 0 < (1 : ℝ) + ‖x‖ := by positivity
  have ha2 : a x ^ 2 ≤ (C * (1 + ‖x‖) ^ (-d)) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg (a x)) (hdecay x) 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1 + ‖x‖) ^ 2 * (C * (1 + ‖x‖) ^ (-d)) ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)
    _ = C ^ 2 * (1 + ‖x‖) ^ (-(2 * d - 2)) := by
      have heq : (1 + ‖x‖) ^ ((2 : ℝ) + (-d + -d)) =
          (1 + ‖x‖) ^ (-(2 * d - 2)) := by congr 1; ring
      rw [Real.rpow_add hbase, Real.rpow_add hbase, Real.rpow_two] at heq
      rw [mul_pow, ← mul_left_comm, pow_two ((1 + ‖x‖) ^ (-d)), heq]

theorem feedback_density_integrable {f a : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (ha : Continuous a)
    (ha₂ : Integrable (fun x => (1 + ‖x‖) ^ 2 * a x ^ 2)) :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2 - a x ^ 2) ∧
      Integrable (fun x => ‖x‖ ^ 2 * ‖‖fderiv ℝ f x‖ ^ 2 - a x ^ 2‖) := by
  have hdf := hf.continuous_fderiv (by simp)
  have hcS : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (hcf.fderiv ℝ).comp_left (g := fun B : E →L[ℝ] ℝ => ‖B‖ ^ 2) (by simp)
  have hS : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (hdf.norm.pow 2).integrable_of_hasCompactSupport hcS
  have hSw : Integrable (fun x => ‖x‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2) :=
    (continuous_norm.pow 2 |>.mul (hdf.norm.pow 2)).integrable_of_hasCompactSupport
      hcS.mul_left
  have hmeas : AEStronglyMeasurable (fun x => a x ^ 2) volume := (ha.pow 2).aestronglyMeasurable
  have hcomp (x : E) : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  have haSq : Integrable (fun x => a x ^ 2) := by
    refine ha₂.mono' hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    conv_lhs => rw [← one_mul (a x ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (sq_nonneg _)
  have haSw : Integrable (fun x => ‖x‖ ^ 2 * a x ^ 2) := by
    refine ha₂.mono' ((continuous_norm.pow 2 |>.mul (ha.pow 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hcomp x) (sq_nonneg _)
  refine ⟨hS.sub haSq, (hSw.add haSw).mono' (by exact
    (continuous_norm.pow 2 |>.mul ((hdf.norm.pow 2).sub (ha.pow 2)).norm).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
  gcongr
  exact (norm_sub_le _ _).trans_eq (by simp [Real.norm_eq_abs])

end WeightedTail

/-- The limit is positive once the cancellation, weighted integrability, and
the mixed energy identity are available for the physical-space profile. -/
theorem quadratic_feedback_limit [CompleteSpace E] {μ ν : Measure E} {f a g : E → ℝ}
    (hf : HasCompactSupport f) (hg : Integrable g ν)
    (h₂ : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) ν)
    (hp : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2 - a x ^ 2) μ)
    (hweight : Integrable (fun x => ‖x‖ ^ 2 * ‖‖fderiv ℝ f x‖ ^ 2 - a x ^ 2‖) μ)
    (hzero : ∫ x, (‖fderiv ℝ f x‖ ^ 2 - a x ^ 2) ∂μ = 0)
    (m : ℝ)
    (hEuler : 2 * (∫ x, fderiv ℝ f x x * a x ∂μ) =
      (1 - m) * ∫ x, f x * a x ∂μ) :
    Tendsto (fun R : ℝ =>
      -12 * (∫ x, R * cosineTransform ν g (R⁻¹ • x) *
        (‖fderiv ℝ f x‖ ^ 2 - a x ^ 2) ∂μ) -
      24 * ∫ x, fderiv ℝ f x (∇ (quadraticTest R) x) *
        a x ∂μ)
      atTop (𝓝 (12 * (m - 1) * ∫ x, f x * a x ∂μ)) := by
  have hfirst := tendsto_scaled_cosine_pairing_zero hp hweight hzero hg h₂
  have hsecond := (tendsto_const_nhds
    (x := (∫ x, fderiv ℝ f x x * a x ∂μ))).congr'
      (quadraticTest_gradient_pairing_eventually_eq (a := a) (μ := μ) hf).symm
  convert (hfirst.const_mul (-12)).sub (hsecond.const_mul 24) using 2
  linarith

section PhysicalFeedback

variable [FiniteDimensional ℝ E]

/-- Differentiation under an integral when a common compact support and a
jointly continuous path derivative supply an integrable domination. -/
theorem hasDerivAt_integral_compact_path {F F' : ℝ → E → ℝ}
    (hF : ∀ b, Continuous (F b)) (hF' : Continuous (fun p : ℝ × E => F' p.1 p.2))
    (hd : ∀ b x, HasDerivAt (fun t => F t x) (F' b x) b)
    {r : ℝ} (hsupp : ∀ b ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∀ x, r < ‖x‖ → F b x = 0) :
    HasDerivAt (fun b => ∫ x, F b x) (∫ x, F' 1 x) 1 := by
  let s := Ioo (1 / 2 : ℝ) (3 / 2)
  let K := Metric.closedBall (0 : E) r
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (1 / 2 : ℝ) (3 / 2) ×ˢ K) hF'.continuousOn
  let bound : E → ℝ := K.indicator (fun _ => C)
  have hb : Integrable bound := by
    have hc : IntegrableOn (fun _ : E => C) K := continuous_const.continuousOn.integrableOn_compact hK
    exact (integrable_indicator_iff hK.measurableSet).mpr hc
  have hf1 : Integrable (F 1) := by
    refine ((hF 1).continuousOn.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    apply hsupp 1 (by constructor <;> norm_num) x
    exact lt_of_not_ge (fun h => hx (by simpa [K, mem_closedBall_iff_norm] using h))
  have hmeas' : AEStronglyMeasurable (F' 1) volume :=
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    hs (Eventually.of_forall fun b => (hF b).aestronglyMeasurable)
    hf1 hmeas' ?_ hb (Eventually.of_forall fun x b _ => hd b x)).2
  filter_upwards with x
  intro b hb'
  by_cases hx : x ∈ K
  · rw [show bound x = C from indicator_of_mem hx _]
    exact hC (b, x) ⟨⟨hb'.1.le, hb'.2.le⟩, hx⟩
  · have hnx : r < ‖x‖ := lt_of_not_ge (fun h => hx (by simpa [K, mem_closedBall_iff_norm] using h))
    have heq : (fun t => F t x) =ᶠ[𝓝 b] fun _ => 0 :=
      Eventually.mono (Ioo_mem_nhds hb'.1 hb'.2) (fun t ht => hsupp t ht x hnx)
    have hz := (hd b x).unique ((hasDerivAt_const b (0 : ℝ)).congr_of_eventuallyEq heq)
    rw [hz, norm_zero, show bound x = 0 from indicator_of_notMem hx _]

/-- The physical Euler pairing follows by differentiating the symmetrized
energy increment. The symmetry hypothesis is the mixed self-adjointness
identity for the dilation of the fixed profile. -/
theorem physical_Euler_of_mixed_symmetry {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (ha : ContDiff ℝ 1 (halfLaplacian f))
    (hself : ∀ b ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      (∫ x, f (b • x) * halfLaplacian f x) =
        ∫ x, f x * (b * halfLaplacian f (b • x))) :
    2 * (∫ x, fderiv ℝ f x x * halfLaplacian f x) =
      (1 - (Module.finrank ℝ E : ℝ)) * ∫ x, f x * halfLaplacian f x := by
  let a := halfLaplacian f
  let A (b : ℝ) (x : E) := f (b • x) - f x
  let B (b : ℝ) (x : E) := b * a (b • x) + a x
  let F (b : ℝ) (x : E) := A b x * B b x
  let D (b : ℝ) (x : E) :=
    fderiv ℝ f (b • x) x * B b x + A b x * (a (b • x) + b * fderiv ℝ a (b • x) x)
  have hD : Continuous (fun p : ℝ × E => D p.1 p.2) := by
    have hf' := hf.continuous_fderiv (by simp)
    have ha' := ha.continuous_fderiv (by simp)
    dsimp only [D, A, B]
    fun_prop
  have hd (b : ℝ) (x : E) : HasDerivAt (fun t => F t x) (D b x) b := by
    have hm := (hasDerivAt_id b).smul_const x
    have hf' := (hf.differentiable (by simp) (b • x)).hasFDerivAt.comp_hasDerivAt b hm
    have ha' := (ha.differentiable (by simp) (b • x)).hasFDerivAt.comp_hasDerivAt b hm
    convert (hf'.sub_const (f x)).mul (((hasDerivAt_id b).mul ha').add_const (a x)) using 1
    · funext t
      simp [F, A, B, a, add_comm]
    · simp [D, A, B, a]
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hc.isBounded
  let R := max r 1
  have hr' : ∀ x : E, R < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have hx' := hr (subset_closure hne)
    rw [mem_closedBall_iff_norm, sub_zero] at hx'
    exact (not_lt_of_ge (hx'.trans (le_max_left r 1))) hx
  have hfar (b : ℝ) (hb : b ∈ Ioo (1 / 2 : ℝ) (3 / 2)) (x : E) (hx : 2 * R < ‖x‖) :
      F b x = 0 := by
    have hbpos : 0 < b := by linarith [hb.1]
    have hscaled : R < ‖b • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
      nlinarith [hb.1, mul_pos (sub_pos.mpr hb.1) (norm_pos_iff.mpr (show x ≠ 0 by
        intro h; simp [h, R] at hx; linarith [le_max_right r 1]))]
    have hnorm : R < ‖x‖ := by linarith [le_max_right r 1]
    simp [F, A, hr' _ hscaled, hr' _ hnorm]
  have hderiv := hasDerivAt_integral_compact_path (F := F) (F' := D)
    (fun b => by dsimp only [F, A, B]; fun_prop) hD hd hfar
  have hD1 (x : E) : D 1 x = 2 * (fderiv ℝ f x x * a x) := by
    simp [D, A, B]
    ring
  simp_rw [hD1, integral_const_mul] at hderiv
  let energy : ℝ := ∫ x, f x * a x
  let m : ℝ := Module.finrank ℝ E
  have hscale := (Real.hasDerivAt_rpow_const (x := 1) (p := 1 - m)
    (Or.inl one_ne_zero)).mul_const energy |>.sub_const energy
  have heq : (fun b => ∫ x, F b x) =ᶠ[𝓝 (1 : ℝ)] fun b => b ^ (1 - m) * energy - energy := by
    filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 3 / 2 by norm_num)] with b hb
    have hbpos : 0 < b := by linarith [hb.1]
    have hcfb : HasCompactSupport (fun x => f (b • x)) :=
      hc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr hbpos.ne').unit)
    have hi : ∀ q : E → ℝ, Continuous q → HasCompactSupport q →
        ∀ u : E → ℝ, Continuous u → Integrable (fun x => q x * u x) :=
      fun q hq hqc u hu => (hq.mul hu).integrable_of_hasCompactSupport hqc.mul_right
    have hfb : Continuous (fun x => f (b • x)) := hf.continuous.comp (continuous_id.const_smul b)
    have hab : Continuous (fun x => b * a (b • x)) :=
      (ha.continuous.comp (continuous_id.const_smul b)).const_mul b
    have h₁ := hi (fun x => f (b • x)) hfb hcfb (fun x => b * a (b • x)) hab
    have h₂ := hi (fun x => f (b • x)) hfb hcfb a ha.continuous
    have h₃ := hi f hf.continuous hc (fun x => b * a (b • x)) hab
    have h₄ := hi f hf.continuous hc a ha.continuous
    have hshape (x : E) : F b x =
        (f (b • x) * (b * a (b • x)) + f (b • x) * a x) -
          (f x * (b * a (b • x)) + f x * a x) := by
      dsimp only [F, A, B]
      ring
    simp_rw [hshape]
    have hsub :
        (∫ x, (f (b • x) * (b * a (b • x)) + f (b • x) * a x) -
          (f x * (b * a (b • x)) + f x * a x)) =
          (∫ x, f (b • x) * (b * a (b • x)) + f (b • x) * a x) -
          (∫ x, f x * (b * a (b • x)) + f x * a x) :=
      integral_sub (h₁.add h₂) (h₃.add h₄)
    rw [hsub, integral_add h₁ h₂, integral_add h₃ h₄]
    have he := halfLaplacian_energy_dilation f hbpos
    simp_rw [halfLaplacian_dilation f hbpos] at he
    change (∫ x, f (b • x) * (b * a (b • x))) = b ^ (1 - m) * energy at he
    have hmix : (∫ x, f (b • x) * a x) = ∫ x, f x * (b * a (b • x)) := hself b hb
    have hbase : (∫ x, f x * a x) = energy := rfl
    rw [he, hmix, hbase]
    ring
  have hfinal := hderiv.unique (hscale.congr_of_eventuallyEq heq)
  simpa only [m, energy, a, Real.one_rpow, mul_one] using hfinal

/-- The Euler identity for the concrete Fourier multiplier on all smooth
compact profiles. -/
theorem physical_Euler {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    2 * (∫ x, fderiv ℝ f x x * halfLaplacian f x) =
      (1 - (Module.finrank ℝ E : ℝ)) * ∫ x, f x * halfLaplacian f x := by
  apply physical_Euler_of_mixed_symmetry (hf.of_le (by simp)) hc
    ((halfLaplacian_smooth hf hc).of_le (by simp))
  intro b hb
  have hbpos : 0 < b := by linarith [hb.1]
  have hcfb : HasCompactSupport (fun x => f (b • x)) :=
    hc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr hbpos.ne').unit)
  have hfb : ContDiff ℝ ∞ (fun x => f (b • x)) := hf.comp (contDiff_id.const_smul b)
  simpa only [halfLaplacian_dilation f hbpos] using halfLaplacian_symmetric hfb hcfb hf hc

omit [MeasurableSpace E] [BorelSpace E] in
/-- The operator norm of the real derivative is the Euclidean norm of the gradient. -/
theorem norm_fderiv_eq_norm_gradient (f : E → ℝ) (x : E) :
    ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
  rw [← toDual_gradient]
  exact (InnerProductSpace.toDual ℝ E).norm_map _

/-- The linear feedback functional evaluated on the explicit compact quadratic test. -/
noncomputable def quadraticFeedback (f : E → ℝ) (R : ℝ) : ℝ :=
  -12 * (∫ x, halfLaplacian (quadraticTest R) x *
    (‖fderiv ℝ f x‖ ^ 2 - halfLaplacian f x ^ 2)) -
  24 * ∫ x, fderiv ℝ f x (∇ (quadraticTest R) x) * halfLaplacian f x

/-- The compact test limit for the concrete multiplier. The remaining profile
identities are stated on the physical-space integrals. -/
theorem tendsto_quadraticFeedback (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hcompact : HasCompactSupport f) (ha : Continuous (halfLaplacian f))
    (hweight : Integrable (fun x => (1 + ‖x‖) ^ 2 * halfLaplacian f x ^ 2))
    (hzero : ∫ x, (‖fderiv ℝ f x‖ ^ 2 - halfLaplacian f x ^ 2) = 0)
    (hEuler : 2 * (∫ x, fderiv ℝ f x x * halfLaplacian f x) =
      (1 - (Module.finrank ℝ E : ℝ)) * ∫ x, f x * halfLaplacian f x) :
    Tendsto (quadraticFeedback f) atTop
      (𝓝 (12 * ((Module.finrank ℝ E : ℝ) - 1) * ∫ x, f x * halfLaplacian f x)) := by
  obtain ⟨hp, hp₂⟩ := feedback_density_integrable hf hcompact ha hweight
  obtain ⟨g, hg, hg₂, heq⟩ := quadraticTest_multiplier_cosine (E := E)
  apply (quadratic_feedback_limit hcompact hg hg₂ hp hp₂ hzero _ hEuler).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp_rw [quadraticFeedback, halfLaplacian_quadraticTest_dilation hR, heq]

theorem eventually_pos_quadraticFeedback (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hcompact : HasCompactSupport f) (ha : Continuous (halfLaplacian f))
    (hweight : Integrable (fun x => (1 + ‖x‖) ^ 2 * halfLaplacian f x ^ 2))
    (hzero : ∫ x, (‖fderiv ℝ f x‖ ^ 2 - halfLaplacian f x ^ 2) = 0)
    (hEuler : 2 * (∫ x, fderiv ℝ f x x * halfLaplacian f x) =
      (1 - (Module.finrank ℝ E : ℝ)) * ∫ x, f x * halfLaplacian f x)
    (hdim : 1 < Module.finrank ℝ E)
    (henergy : 0 < ∫ x, f x * halfLaplacian f x) :
    ∀ᶠ R in atTop, 0 < quadraticFeedback f R := by
  have hlim := tendsto_quadraticFeedback f hf hcompact ha hweight hzero hEuler
  apply hlim.eventually
  apply lt_mem_nhds
  have hdim' : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  positivity

theorem eventually_pos_quadraticFeedback_of_profile_bounds [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0)
    (hweight : Integrable (fun x => (1 + ‖x‖) ^ 2 * halfLaplacian f x ^ 2))
    (hzero : ∫ x, (‖fderiv ℝ f x‖ ^ 2 - halfLaplacian f x ^ 2) = 0)
    (hdim : 1 < Module.finrank ℝ E) :
    ∀ᶠ R in atTop, 0 < quadraticFeedback f R :=
  eventually_pos_quadraticFeedback f (hf.of_le (by simp)) hc
    (halfLaplacian_smooth hf hc).continuous hweight hzero
    (physical_Euler hf hc) hdim (halfLaplacian_energy_pos hf hc hn)

/-- Explicit positive feedback for each nonzero compact smooth profile with
a finite second moment of the square of its half-Laplacian. -/
theorem eventually_pos_quadraticFeedback_of_weight [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0)
    (hweight : Integrable (fun x => (1 + ‖x‖) ^ 2 * halfLaplacian f x ^ 2))
    (hdim : 1 < Module.finrank ℝ E) :
    ∀ᶠ R in atTop, 0 < quadraticFeedback f R :=
  eventually_pos_quadraticFeedback_of_profile_bounds hf hc hn hweight (mass_cancellation hf hc) hdim

theorem tendsto_quadraticFeedback_of_weight {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hweight : Integrable (fun x => (1 + ‖x‖) ^ 2 * halfLaplacian f x ^ 2)) :
    Tendsto (quadraticFeedback f) atTop
      (𝓝 (12 * ((Module.finrank ℝ E : ℝ) - 1) * ∫ x, f x * halfLaplacian f x)) :=
  tendsto_quadraticFeedback f (hf.of_le (by simp)) hc (halfLaplacian_smooth hf hc).continuous
    hweight (mass_cancellation hf hc) (physical_Euler hf hc)

end PhysicalFeedback

end WolffQuartic.CompactFeedback
