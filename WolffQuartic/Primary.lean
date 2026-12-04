import WolffQuartic.FirstConjecture
import WolffQuartic.SecondConjecture

open MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace
noncomputable section
namespace WolffQuartic

def upwardTrace {m} (f : Plane m → ℝ) (x : Plane m) : ℝ :=
  derivWithin (fun t => extension f t x) (Ici 0) 0

private theorem upwardTrace_eq_neg {m} (f : Plane m → ℝ) :
    upwardTrace f = -boundaryLambda f := by
  funext x
  simp [upwardTrace,boundaryLambda]

private theorem upwardTrace_neg {m} (f : Plane m → ℝ) :
    upwardTrace (-f) = -upwardTrace f := by
  have he (x : Plane m) : (fun t => extension (-f) t x) = -(fun t => extension f t x) := by
    funext t
    simp only [extension, Pi.neg_apply, mul_neg, integral_neg]
    split_ifs <;> rfl
  funext x
  rw [upwardTrace,he,derivWithin.neg]
  rfl

/-- The integral in LVV (1-2), with the upward Poisson derivative. -/
def primaryCubic {m} (f : Plane m → ℝ) : ℝ :=
  ∫ x, (upwardTrace f x)^3 - 3*‖∇ f x‖^2 * upwardTrace f x

theorem primaryCubic_eq {m} (f : Plane m → ℝ) : primaryCubic f = lvvCubic f := by
  unfold primaryCubic lvvCubic
  apply integral_congr_ae
  filter_upwards with x
  rw [upwardTrace_eq_neg, CompactFeedback.norm_fderiv_eq_norm_gradient]
  simp only [Pi.neg_apply]
  ring

private theorem gradDotX_eq_inner {m} (f g : Plane m → ℝ) (x : Plane m) :
    gradDotX f g x = ⟪∇ f x, ∇ g x⟫ := by
  have h (u : Plane m → ℝ) (i : Fin m) : partialD i u x = (∇ u x) i := by
    rw [partialD,←inner_gradient_left,EuclideanSpace.inner_single_right]
    simp
  simp only [gradDotX,h,PiLp.inner_apply,Real.inner_apply]

/-- LVV (3-20) for θ=0. Equation (3-5) gives the second shape field
`g_{εε}=2P(f f_t)`, yielding the factor two in its upward derivative here. -/
def primaryFourth {m} (f : Plane m → ℝ) : ℝ :=
  ∫ x, let ft := upwardTrace f
       let S := ‖∇ f x‖^2
       let gt := 2 * upwardTrace (fun y => f y * ft y) x
       12*f x*S*laplaceX f x + 24*f x*ft x*⟪∇ f x, ∇ ft x⟫ +
       6*(S-ft x^2)*gt + 2*ft x^4 + 12*S*ft x^2 + 6*S^2

theorem primaryFourth_eq {m} (f : Plane m → ℝ) : primaryFourth f = originalFourth f := by
  have hfg : (fun y => f y * upwardTrace f y) = -(fun y => f y * boundaryLambda f y) := by
    funext y
    simp [upwardTrace_eq_neg]
  have hr (x : Plane m) : upwardTrace (fun y => f y * upwardTrace f y) x =
      boundaryLambda (fun y => f y * boundaryLambda f y) x := by
    rw [hfg,upwardTrace_neg,upwardTrace_eq_neg]
    simp
  have hg (x : Plane m) : ∇ (upwardTrace f) x = -∇ (boundaryLambda f) x := by
    rw [upwardTrace_eq_neg]
    simp [gradient,fderiv_neg]
  unfold primaryFourth originalFourth
  apply integral_congr_ae
  filter_upwards with x
  simp only []
  rw [hr,hg,inner_neg_right]
  simp only [upwardTrace_eq_neg,Pi.neg_apply,rawDensity,
    gradDotX_eq_inner,gradSq_eq_norm_fderiv_sq,CompactFeedback.norm_fderiv_eq_norm_gradient]
  ring

/-- The original pair of integrals in Conjecture 2, for every ambient dimension
n=m+1≥3. The counterexample is real, nonzero, smooth, compact and centrally odd. -/
theorem lvv_secondConjecture {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      primaryCubic f = 0 ∧ primaryFourth f < 0 := by
  simpa only [primaryCubic_eq,primaryFourth_eq] using secondConjecture_counterexample m hm

/-- Both conjectures using their original one-sided upper-half-space traces. -/
theorem lvv_conjectures {m : ℕ} (hm : 2 ≤ m) :
    (∀ f : Plane m → ℝ, f ≠ 0 → HasCompactSupport f → ContDiff ℝ ∞ f → primaryCubic f = 0 →
      ∃ θ : Plane m → ℝ, HasCompactSupport θ ∧ ContDiff ℝ ∞ θ ∧ originalFeedback f θ ≠ 0) ∧
    (∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      primaryCubic f = 0 ∧ primaryFourth f < 0) := by
  exact ⟨fun f hn hc hf h3 => lvv_firstConjecture hm hf hc hn ((primaryCubic_eq f) ▸ h3),
    lvv_secondConjecture hm⟩
end WolffQuartic
