import WolffQuartic.CompactPairing
import WolffQuartic.PoissonMultiplier

open Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section
namespace WolffQuartic

/-- The trace of the negative upward derivative of the actual Poisson extension
is smooth for smooth compact boundary data. -/
theorem boundaryLambda_smooth_compact {m : ℕ} {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (boundaryLambda f) := by
  rw [boundaryLambda_eq_halfLaplacian hf hc]
  exact CompactFeedback.halfLaplacian_smooth hf hc

/-- The feedback limit for the actual upward Poisson derivatives of the compact
quadratic tests, in the normalization of Lewis–Verchota–Vogel. -/
theorem tendsto_lvvFeedback_quadratic {m : ℕ} (hm : 0 < m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (fun R : ℝ ↦ lvvFeedback f (CompactFeedback.quadraticTest R)) atTop
      (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * boundaryLambda f x)) := by
  have hLambda := boundaryLambda_eq_halfLaplacian hf hc
  have hw : Integrable (fun x ↦ (1 + ‖x‖) ^ 2 * CompactFeedback.halfLaplacian f x ^ 2) := by
    simpa only [hLambda] using boundaryLambda_weighted_square hm hf.continuous hc
      (boundaryLambda_smooth_compact hf hc).continuous
  have hlim := CompactFeedback.tendsto_quadraticFeedback_of_weight hf hc hw
  rw [hLambda]
  simp only [finrank_euclideanSpace_fin] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (lvvFeedback_quadratic f R hLambda
    (boundaryLambda_eq_halfLaplacian (CompactFeedback.quadraticTest_smooth R)
      (CompactFeedback.quadraticTest_hasCompactSupport hR))).symm

/-- The literal single integral in LVV Conjecture 1 converges along the compact
quadratic tests to the positive-energy expression. -/
theorem tendsto_originalFeedback_quadratic {m : ℕ} (hm : 0 < m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (fun R : ℝ ↦ originalFeedback f (CompactFeedback.quadraticTest R)) atTop
      (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * boundaryLambda f x)) := by
  apply (tendsto_lvvFeedback_quadratic hm hf hc).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hs := CompactFeedback.quadraticTest_smooth (E := Plane m) R
  have hsupp := CompactFeedback.quadraticTest_hasCompactSupport (E := Plane m) hR
  exact (originalFeedback_eq_lvvFeedback hm hf hc hs hsupp
    (boundaryLambda_smooth_compact hf hc).continuous
    (boundaryLambda_smooth_compact hs hsupp).continuous).symm

/-- For each fixed nonzero compact smooth profile, all sufficiently large compact
quadratic tests give strictly positive literal LVV feedback. -/
theorem eventually_pos_originalFeedback_quadratic {m : ℕ} (hm : 2 ≤ m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0) :
    ∀ᶠ R : ℝ in atTop, 0 < originalFeedback f (CompactFeedback.quadraticTest R) := by
  have hm₀ : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
  have henergy : 0 < ∫ x, f x * boundaryLambda f x := by
    rw [boundaryLambda_eq_halfLaplacian hf hc]
    exact CompactFeedback.halfLaplacian_energy_pos hf hc hn
  apply (tendsto_originalFeedback_quadratic hm₀ hf hc).eventually
  apply lt_mem_nhds
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm₁)) henergy

/-- Existence of a smooth compact test with positive feedback holds for every
nonzero compact smooth profile in horizontal dimension at least two. -/
theorem exists_positive_originalFeedback {m : ℕ} (hm : 2 ≤ m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0) :
    ∃ θ : Plane m → ℝ, HasCompactSupport θ ∧ ContDiff ℝ ∞ θ ∧ 0 < originalFeedback f θ := by
  obtain ⟨R, hR, hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_pos_originalFeedback_quadratic hm hf hc hn)).exists
  exact ⟨CompactFeedback.quadraticTest R, CompactFeedback.quadraticTest_hasCompactSupport hR,
    CompactFeedback.quadraticTest_smooth R, hpos⟩

/-- LVV (2005), Conjecture 1, p. 163. The cubic premise is expressed by the
LVV cubic formula and the conclusion is the original integral with upward
one-sided Poisson derivatives. -/
theorem lvv_firstConjecture {m : ℕ} (hm : 2 ≤ m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : f ≠ 0) (_hCubic : lvvCubic f = 0) :
    ∃ θ : Plane m → ℝ, HasCompactSupport θ ∧ ContDiff ℝ ∞ θ ∧ originalFeedback f θ ≠ 0 := by
  obtain ⟨θ, hθc, hθs, hθpos⟩ := exists_positive_originalFeedback hm hf hc hn
  exact ⟨θ, hθc, hθs, hθpos.ne'⟩

end WolffQuartic
