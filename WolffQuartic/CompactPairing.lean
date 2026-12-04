import WolffQuartic.PoissonTail
import WolffQuartic.CompactFeedback
open MeasureTheory Filter
open scoped ContDiff Gradient Topology RealInnerProductSpace
noncomputable section
namespace WolffQuartic

theorem boundaryLambda_global_decay {m} {f : Plane m → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (ha : Continuous (boundaryLambda f)) :
    ∃ C : ℝ, ∀ x : Plane m, ‖boundaryLambda f x‖ ≤ C * (1+‖x‖) ^ (-((m+1:ℕ):ℝ)) := by
  obtain ⟨r₀,hr₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane m)).mp hc.isBounded
  let r := max 1 r₀
  have hr : 1 ≤ r := le_max_left _ _
  have hsupp (y : Plane m) (hy : r < ‖y‖) : f y = 0 := by
    by_contra hh
    have hmem := hr₀ (subset_tsupport f hh)
    rw [Metric.mem_closedBall,dist_zero_right] at hmem
    exact (not_lt_of_ge (hmem.trans (le_max_right _ _))) hy
  have hi := hf.integrable_of_hasCompactSupport hc (μ:=volume)
  exact CompactFeedback.global_decay_of_far_field_kernel hi ha hr hsupp (m+1)
    (fun x hx => boundaryLambda_farField hi hr hsupp hx)

theorem boundaryLambda_weighted_square {m} (hm : 0 < m) {f : Plane m → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (ha : Continuous (boundaryLambda f)) :
    Integrable (fun x => (1+‖x‖)^2 * boundaryLambda f x^2) := by
  obtain ⟨C,hC⟩ := boundaryLambda_global_decay hf hc ha
  apply CompactFeedback.weightedSquare_integrable_of_decay ha (C:=C) (d:=((m+1:ℕ):ℝ)) _ hC
  simp only [finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

/-- The original Poisson-trace feedback in LVV p. 163, in gradient-dual coordinates. -/
def lvvFeedback {m} (f θ : Plane m → ℝ) : ℝ :=
  -12*(∫ x, boundaryLambda θ x * (‖fderiv ℝ f x‖^2 - boundaryLambda f x^2))
  -24*(∫ x, fderiv ℝ f x (∇ θ x) * boundaryLambda f x)

/-- The single integral in Conjecture 1, with upward Poisson derivatives. -/
def originalFeedback {m} (f θ : Plane m → ℝ) : ℝ :=
  ∫ x : Plane m,
    let ft := derivWithin (fun t => extension f t x) (Set.Ici 0) 0
    let θt := derivWithin (fun t => extension θ t x) (Set.Ici 0) 0
    12*θt*(‖∇ f x‖^2-ft^2) + 24*⟪∇ f x,∇ θ x⟫*ft

theorem originalFeedback_eq_lvvFeedback {m} (hm : 0 < m) {f θ : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (ha : Continuous (boundaryLambda f)) (hb : Continuous (boundaryLambda θ)) :
    originalFeedback f θ = lvvFeedback f θ := by
  have hw := boundaryLambda_weighted_square hm hf.continuous hc ha
  have hp := (CompactFeedback.feedback_density_integrable (hf.of_le (by simp)) hc ha hw).1
  obtain ⟨C,hC⟩ := boundaryLambda_global_decay hθ.continuous hcθ hb
  have hC₀ : 0 ≤ C := by
    have h := hC 0
    simp only [norm_zero,add_zero,Real.one_rpow,mul_one] at h
    exact (norm_nonneg _).trans h
  have hB (x : Plane m) : ‖boundaryLambda θ x‖ ≤ C := by
    apply (hC x).trans
    exact mul_le_of_le_one_right hC₀ (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg x]) (neg_nonpos.mpr (by positivity)))
  have h1 := hp.bdd_mul hb.aestronglyMeasurable (ae_of_all _ hB)
  have hDf := hf.continuous_fderiv (by simp)
  have hDθ := hθ.continuous_fderiv (by simp)
  have hg : Continuous (gradient θ) := (InnerProductSpace.toDual ℝ (Plane m)).symm.continuous.comp hDθ
  have hcompact : HasCompactSupport (fun x => fderiv ℝ f x (∇ θ x) * boundaryLambda f x) := by
    have h := hc.fderiv ℝ
    rw [hasCompactSupport_iff_eventuallyEq] at h ⊢
    filter_upwards [h] with x hx
    change fderiv ℝ f x = 0 at hx
    simp [hx]
  have h2 : Integrable (fun x => fderiv ℝ f x (∇ θ x)*boundaryLambda f x) :=
    ((hDf.clm_apply hg).mul ha).integrable_of_hasCompactSupport hcompact
  have hpoint (x : Plane m) :
      12 * derivWithin (fun t => extension θ t x) (Set.Ici 0) 0 *
          (‖∇ f x‖^2 - (derivWithin (fun t => extension f t x) (Set.Ici 0) 0)^2) +
        24 * ⟪∇ f x,∇ θ x⟫ * derivWithin (fun t => extension f t x) (Set.Ici 0) 0 =
      (-12)*(boundaryLambda θ x*(‖fderiv ℝ f x‖^2 - boundaryLambda f x^2)) +
      (-24)*(fderiv ℝ f x (∇ θ x)*boundaryLambda f x) := by
    rw [boundaryLambda,boundaryLambda,CompactFeedback.norm_fderiv_eq_norm_gradient,inner_gradient_left]
    ring
  unfold originalFeedback lvvFeedback
  simp_rw [hpoint]
  rw [integral_add (h1.const_mul (-12)) (h2.const_mul (-24)),integral_const_mul,integral_const_mul]
  ring

/-- Conversion of the original test pairing to the explicit compact quadratic tests. -/
theorem lvvFeedback_quadratic {m} (f : Plane m → ℝ) (R : ℝ)
    (hf : boundaryLambda f = CompactFeedback.halfLaplacian f)
    (hθ : boundaryLambda (CompactFeedback.quadraticTest (E:=Plane m) R) =
      CompactFeedback.halfLaplacian (CompactFeedback.quadraticTest (E:=Plane m) R)) :
    lvvFeedback f (CompactFeedback.quadraticTest R) = CompactFeedback.quadraticFeedback f R := by
  unfold lvvFeedback CompactFeedback.quadraticFeedback
  rw [hf,hθ]
end WolffQuartic
