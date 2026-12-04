import WolffQuartic.PoissonFourier
import WolffQuartic.CompactFeedback
import WolffQuartic.PhysicalVariation
import Mathlib.Analysis.Fourier.Convolution

/-!
# The boundary operator of the classical Poisson extension

Fourier inversion identifies the literal real convolution with its spectral
Poisson extension. For smooth compactly supported data the first spectral moment
is integrable, so the right boundary derivative is the positive half-Laplacian
after applying the sign in `boundaryLambda`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Convolution FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

namespace WolffQuartic

private theorem re_fourierInv_weighted {m : ℕ} (F : Plane m → ℂ) (a : Plane m → ℝ)
    (h : Integrable (fun ξ => (a ξ : ℂ) * F ξ)) (x : Plane m) :
    (𝓕⁻ (fun ξ => (a ξ : ℂ) * F ξ) x).re =
      ∫ ξ, a ξ * (positivePhase x ξ * F ξ).re := by
  have hphase : Integrable (fun ξ => positivePhase x ξ * ((a ξ : ℂ) * F ξ)) := by
    refine h.norm.mono' ?_ (ae_of_all _ fun ξ => by simp)
    exact ((continuous_positivePhase (E := Plane m)).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul h.aestronglyMeasurable
  rw [Real.fourierInv_eq']
  have hEq : (fun ξ : Plane m => Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) •
      ((a ξ : ℂ) * F ξ)) = (fun ξ => positivePhase x ξ * ((a ξ : ℂ) * F ξ)) := by
    funext ξ
    simp [positivePhase, real_inner_comm, smul_eq_mul]
  rw [hEq]
  change (RCLike.re (∫ ξ, positivePhase x ξ * ((a ξ : ℂ) * F ξ))) =
    ∫ ξ, a ξ * (positivePhase x ξ * F ξ).re
  rw [← integral_re hphase]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [mul_left_comm]
  change ((a ξ : ℂ) * (positivePhase x ξ * F ξ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The literal convolution and the spectral multiplier agree at all nonnegative heights. -/
theorem extension_eq_spectralPoisson_of_integrable_fourier
    {m : ℕ} {f : Plane m → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hF : Integrable (𝓕 (fun y : Plane m => (f y : ℂ))))
    {t : ℝ} (ht : 0 ≤ t) (x : Plane m) :
    extension f t x = PhysicalVariation.spectralPoisson
      (𝓕 (fun y : Plane m => (f y : ℂ))) t x := by
  let Q (y : Plane m) : ℂ := f y
  let F := 𝓕 Q
  let w (ξ : Plane m) := Real.exp (-t * (2 * Real.pi * ‖ξ‖))
  have hQcont : Continuous Q := Complex.continuous_ofReal.comp hf
  have hQc : HasCompactSupport Q := hc.comp_left (g := Complex.ofReal) (by simp)
  have hQ : Integrable Q := hQcont.integrable_of_hasCompactSupport hQc
  have hw (ξ : Plane m) : 0 ≤ w ξ ∧ w ξ ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity)
  have hW : Integrable (fun ξ => (w ξ : ℂ) * F ξ) := by
    refine hF.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (show Continuous (fun ξ => (w ξ : ℂ)) by unfold w; fun_prop)
        |>.aestronglyMeasurable.mul hF.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ξ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw ξ).2
  have hInv : (extension f t x : ℂ) = 𝓕⁻ (fun ξ => (w ξ : ℂ) * F ξ) x := by
    obtain rfl | ht' := ht.eq_or_lt
    · have h₀ : (fun ξ => (w ξ : ℂ) * F ξ) = F := by
        funext ξ
        simp [w]
      rw [h₀, hQcont.fourierInv_fourier_eq hQ hF]
      simp [extension, Q]
    let P (z : Plane m) : ℂ := poissonKernel m t z
    let B := ContinuousLinearMap.mul ℂ ℂ
    let C : Plane m → ℂ := Q ⋆[B] P
    have hP : Integrable P :=
      (integrable_poissonKernel m ht').ofReal
    have hCcont : Continuous C := hQc.continuous_convolution_left B hQcont hP.locallyIntegrable
    have hC : Integrable C := hQ.integrable_convolution B hP
    have hCfourier : 𝓕 C = fun ξ => (w ξ : ℂ) * F ξ := by
      funext ξ
      change 𝓕 (Q ⋆[ContinuousLinearMap.mul ℂ ℂ] P) ξ = _
      have hw_eq : Real.exp (-2 * Real.pi * t * ‖ξ‖) = w ξ := by
        unfold w
        congr 1
        ring
      rw [Real.fourier_mul_convolution_eq hQ hP, fourier_poissonKernel m ht' ξ, hw_eq, mul_comm]
    rw [← hCfourier, hCcont.fourierInv_fourier_eq hC (hCfourier ▸ hW)]
    rw [extension, ite_eq_right ht'.ne', ← integral_complex_ofReal]
    unfold C
    rw [convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    simp [P, Q, B, mul_comm]
  have hr := congrArg Complex.re hInv
  rw [Complex.ofReal_re, re_fourierInv_weighted F w hW] at hr
  exact hr

/-- For smooth compact real data, the negative right derivative of the actual Poisson extension is
the half-Laplacian with multiplier `2π‖ξ‖`. -/
theorem boundaryLambda_eq_halfLaplacian {m : ℕ} {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    boundaryLambda f = CompactFeedback.halfLaplacian f := by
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
  have hMomentC : Integrable (fun ξ => (a ξ : ℂ) * F ξ) := by
    refine hMoment.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (show Continuous (fun ξ => (a ξ : ℂ)) by unfold a; fun_prop)
        |>.aestronglyMeasurable.mul hF.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold a; positivity)]
  funext x
  rw [PhysicalVariation.boundaryLambda_eq_of_spectralPoisson f x F hF hMoment
    (fun t ht => extension_eq_spectralPoisson_of_integrable_fourier hf.continuous hc hF ht x)]
  exact (re_fourierInv_weighted F a hMomentC x).symm

end WolffQuartic
