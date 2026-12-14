import WolffQuartic.RadialFeedback
import WolffQuartic.SecondConjecture

open MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace FourierTransform SchwartzMap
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

set_option maxHeartbeats 800000 in
/-- The Poisson trace is a genuine derivative from the upper half-space,
including at boundary points inside the support of the datum. -/
theorem hasDerivWithinAt_upwardTrace {m : ℕ} {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Plane m) :
    HasDerivWithinAt (fun t => extension f t x) (upwardTrace f x) (Ici 0) 0 := by
  let q (x : Plane m) : ℂ := f x
  let Q := (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff (n := ∞)).comp hf)
  let F : Plane m → ℂ := 𝓕 q
  let a (ξ : Plane m) := 2 * Real.pi * ‖ξ‖
  have hF : Integrable F := (𝓕 Q).integrable
  have hMoment : Integrable (fun ξ => a ξ * ‖F ξ‖) := by
    have h := ((𝓕 Q).integrable_pow_mul volume 1).const_mul (2 * Real.pi)
    have hQ (ξ : Plane m) : (𝓕 Q) ξ = F ξ := rfl
    simpa only [a, pow_one, mul_assoc, hQ] using h
  have he : ∀ t ∈ Ici (0 : ℝ), extension f t x = PhysicalVariation.spectralPoisson F t x :=
    fun t ht => extension_eq_spectralPoisson_of_integrable_fourier (f := f) (t := t) hf.continuous hc hF ht x
  have hd := (PhysicalVariation.spectralPoisson_hasDerivWithinAt F hF hMoment x).congr_of_mem he
    (by simp)
  exact hd.differentiableWithinAt.hasDerivWithinAt

set_option maxHeartbeats 800000 in
/-- Absolute integrability of the cubic density, independently of the parity
argument used to prove that its integral vanishes for the odd example. -/
theorem primaryCubic_integrable {m : ℕ} {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => (upwardTrace f x)^3 - 3 * ‖∇ f x‖^2 * upwardTrace f x) := by
  have ha := (boundaryLambda_smooth_compact hf hc).continuous
  obtain ⟨C, hC⟩ := boundaryLambda_global_decay hf.continuous hc ha
  have hd : (Module.finrank ℝ (Plane m) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    simp [Plane]
  have hi : Integrable (boundaryLambda f) :=
    ((integrable_one_add_norm (μ := (volume : Measure (Plane m))) hd).const_mul C).mono'
      ha.aestronglyMeasurable (ae_of_all _ hC)
  have hC₀ : 0 ≤ C := by
    have h := hC 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hb : ∀ᵐ x ∂volume, ‖boundaryLambda f x‖ ≤ C := by
    filter_upwards with x
    exact (hC x).trans (mul_le_of_le_one_right hC₀
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
        (neg_nonpos.mpr (by positivity))))
  have hcube := (hi.mul_bdd ha.aestronglyMeasurable hb).mul_bdd ha.aestronglyMeasurable hb
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (hc.fderiv ℝ).comp_left (g := fun D : Plane m →L[ℝ] ℝ => ‖D‖ ^ 2) (by simp)
  have hS : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    ((hf.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport hcs
  simp_rw [upwardTrace_eq_neg, Pi.neg_apply, ← CompactFeedback.norm_fderiv_eq_norm_gradient]
  have hbn : ∀ᵐ x ∂volume, ‖-boundaryLambda f x‖ ≤ C := by simpa only [norm_neg] using hb
  have hcubem : Integrable (fun x => (-boundaryLambda f x)^3) := by
    have h3 (y : ℝ) : (-y)^3 = -(y * y * y) := by ring
    simp_rw [h3]
    exact hcube.neg
  exact hcubem.sub ((hS.const_mul 3).mul_bdd ha.neg.aestronglyMeasurable hbn)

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

/-- The same witness with integrability and pointwise differentiability explicit. -/
theorem lvv_secondConjecture_integrable {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      (∀ x, HasDerivWithinAt (fun t => extension f t x) (upwardTrace f x) (Ici 0) 0) ∧
      Integrable (fun x => (upwardTrace f x)^3 - 3 * ‖∇ f x‖^2 * upwardTrace f x) ∧
      primaryCubic f = 0 ∧ primaryFourth f < 0 := by
  obtain ⟨f, hn, hc, hf, ho, h3, h4⟩ := lvv_secondConjecture hm
  exact ⟨f, hn, hc, hf, ho, hasDerivWithinAt_upwardTrace hf hc, primaryCubic_integrable hf hc,
    h3, h4⟩

/-- Both conjectures using their original one-sided upper-half-space traces. -/
theorem lvv_conjectures {m : ℕ} (hm : 2 ≤ m) :
    (∀ f : Plane m → ℝ, f ≠ 0 → HasCompactSupport f → ContDiff ℝ ∞ f → primaryCubic f = 0 →
      ∃ θ : Plane m → ℝ, HasCompactSupport θ ∧ ContDiff ℝ ∞ θ ∧ originalFeedback f θ ≠ 0) ∧
    (∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      primaryCubic f = 0 ∧ primaryFourth f < 0) := by
  exact ⟨fun f hn hc hf h3 => lvv_firstConjecture hm hf hc hn ((primaryCubic_eq f) ▸ h3),
    lvv_secondConjecture hm⟩
end WolffQuartic
