import WolffQuartic.FirstConjecture

/-! The quantitative statement of Theorem 2 for a free choice of radial cutoff. -/
open MeasureTheory Filter
open scoped Topology ContDiff Gradient
noncomputable section
namespace WolffQuartic
open CompactFeedback

/-- Dilation by the spatial radius and multiplication by the square of that radius. -/
def scaledTest {m : ℕ} (φ : Plane m → ℝ) (R : ℝ) (x : Plane m) : ℝ :=
  R^2 * φ (R⁻¹ • x)

theorem scaledTest_smooth {m : ℕ} {φ : Plane m → ℝ} (hs : ContDiff ℝ ∞ φ) (R : ℝ) :
    ContDiff ℝ ∞ (scaledTest φ R) :=
  contDiff_const.mul (hs.comp (contDiff_id.const_smul R⁻¹))

theorem scaledTest_compact {m : ℕ} {φ : Plane m → ℝ} (hc : HasCompactSupport φ)
    {R : ℝ} (hR : 0 < R) : HasCompactSupport (scaledTest φ R) :=
  (hc.comp_smul (inv_ne_zero hR.ne')).mul_left

/-- The full gradient pairing eventually agrees with the one for the fixed bump. -/
private theorem scaledTest_gradient_pairing {m : ℕ} {f φ : Plane m → ℝ}
    (hc : HasCompactSupport f) (hq : ∀ x, ‖x‖ ≤ 1 → φ x = ‖x‖^2 / 2) (a : Plane m → ℝ) :
    ∀ᶠ R : ℝ in atTop,
      (∫ x, fderiv ℝ f x (∇ (scaledTest φ R) x) * a x) =
        ∫ x, fderiv ℝ f x (∇ (quadraticTest R) x) * a x := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane m)).mp
    (hc.fderiv ℝ).isBounded
  filter_upwards [eventually_gt_atTop r, eventually_gt_atTop (0 : ℝ)] with R hRr hR
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : fderiv ℝ f x = 0
  · simp [hx]
  have hmem := hr (subset_closure hx)
  rw [mem_closedBall_iff_norm, sub_zero] at hmem
  have hlt : ‖x‖ < R := hmem.trans_lt hRr
  have he : scaledTest φ R =ᶠ[𝓝 x] quadraticTest R := by
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hlt)]
      with y hy
    have hunit : ‖R⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, ← div_eq_inv_mul, div_le_one hR]
      exact hy.le
    rw [scaledTest, quadraticTest_dilation hR, hq _ hunit, quadraticTest_eq_quadratic zero_lt_one hunit]
  have hg : HasGradientAt (quadraticTest R) x x := quadraticTest_hasFDerivAt hR hlt
  rw [hg.gradient, (hg.congr_of_eventuallyEq he).gradient]

/-- Any smooth compact radial profile which agrees with the paraboloid on
the unit ball gives the same limit as the explicit test. -/
theorem tendsto_originalFeedback_radial {m : ℕ} (hm : 0 < m) {f φ : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → φ x = φ y)
    (hq : ∀ x, ‖x‖ ≤ 1 → φ x = ‖x‖^2 / 2) :
    Tendsto (fun R : ℝ => originalFeedback f (scaledTest φ R)) atTop
      (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * boundaryLambda f x)) := by
  have he : Function.Even φ := fun x => hr (-x) x (norm_neg x)
  obtain ⟨g, hg, hg₂, hcos⟩ := even_multiplier_cosine hs hk he
  have ha := (boundaryLambda_smooth_compact hf hc).continuous
  have hw := boundaryLambda_weighted_square hm hf.continuous hc ha
  obtain ⟨hp, hp₂⟩ := feedback_density_integrable (hf.of_le (by simp)) hc ha hw
  have hzero := mass_cancellation hf hc
  have hEuler := physical_Euler hf hc
  rw [← boundaryLambda_eq_halfLaplacian hf hc] at hzero hEuler
  simp only [finrank_euclideanSpace_fin] at hEuler
  apply (quadratic_feedback_limit hc hg hg₂ hp hp₂ hzero _ hEuler).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    scaledTest_gradient_pairing hc hq (boundaryLambda f)] with R hR hgrad
  have hts := scaledTest_smooth hs R
  have htc := scaledTest_compact hk hR
  have hscale (x : Plane m) : boundaryLambda (scaledTest φ R) x =
      R * cosineTransform volume g (R⁻¹ • x) := by
    rw [boundaryLambda_eq_halfLaplacian hts htc]
    unfold scaledTest
    rw [halfLaplacian_const_mul, halfLaplacian_dilation φ (inv_pos.mpr hR), hcos]
    field_simp [hR.ne']
  rw [originalFeedback_eq_lvvFeedback hm hf hc hts htc ha
    (boundaryLambda_smooth_compact hts htc).continuous, lvvFeedback, hgrad]
  simp_rw [hscale]

/-- Theorem 2 with the literal one-sided boundary integral and the strict sign. -/
theorem radialFeedback_limit_pos {m : ℕ} (hm : 2 ≤ m) {f φ : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0)
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → φ x = φ y)
    (hq : ∀ x, ‖x‖ ≤ 1 → φ x = ‖x‖^2 / 2) :
    Tendsto (fun R : ℝ => originalFeedback f (scaledTest φ R)) atTop
      (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * boundaryLambda f x)) ∧
    0 < 12 * ((m : ℝ) - 1) * ∫ x, f x * boundaryLambda f x := by
  have hm₀ : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
  refine ⟨tendsto_originalFeedback_radial hm₀ hf hc hs hk hr hq, ?_⟩
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  rw [boundaryLambda_eq_halfLaplacian hf hc]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm₁)) (halfLaplacian_energy_pos hf hc hn)

end WolffQuartic
