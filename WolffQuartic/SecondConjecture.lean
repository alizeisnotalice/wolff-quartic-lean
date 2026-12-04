import WolffQuartic.Counterexample
import WolffQuartic.Laplacian
import WolffQuartic.PoissonMultiplier

open MeasureTheory FourierTransform
open scoped ContDiff Real

noncomputable section
namespace WolffQuartic
open PhysicalVariation

private def unitLambda {m} (u : Plane m → ℂ) : Plane m → ℂ :=
  𝓕⁻ (lambdaSpectrum (𝓕 u))

private theorem raw_inverse_smul {m} (c : ℝ) (u : Plane m → ℂ) (x : Plane m) :
    𝓕⁻ (fun y => c • u y) x = c • (𝓕⁻ u x) := by
  simp only [Real.fourierInv_eq, smul_comm (Real.fourierChar _) c, integral_smul]

private theorem unitLambda_smul {m} (c : ℝ) (u : Plane m → ℂ) :
    unitLambda (fun y => c • u y) = fun y => c • unitLambda u y := by
  have hF (ξ : Plane m) : 𝓕 (fun y => c • u y) ξ = c • 𝓕 u ξ := by
    simp only [Real.fourier_eq,smul_comm (Real.fourierChar _) c,integral_smul]
  have hweight : lambdaSpectrum (𝓕 (fun y => c • u y)) =
      fun ξ => c • lambdaSpectrum (𝓕 u) ξ := by
    funext ξ
    rw [lambdaSpectrum,hF,lambdaSpectrum,Complex.real_smul,Complex.real_smul]
    ring
  funext x
  rw [unitLambda,hweight,raw_inverse_smul]
  rfl

private theorem cast_boundary_eq_unitLambda {m} {f : Plane m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Plane m) :
    (boundaryLambda f x : ℂ) = (2*π : ℝ) • unitLambda (fun y => (f y:ℂ)) x := by
  rw [boundaryLambda_eq_halfLaplacian hf hc, ←CompactFeedback.halfLaplacian_inverse_real]
  unfold unitLambda
  rw [←raw_inverse_smul]
  apply congrArg (fun w : Plane m → ℂ => 𝓕⁻ w x)
  funext ξ
  simp [lambdaSpectrum,Complex.real_smul,mul_assoc]

/-- The literal Euclidean fourth variation on a straight deformation, obtained by
specializing LVV (6-4) to vanishing quadratic graph displacement. -/
def originalFourth {m} (f : Plane m → ℝ) : ℝ :=
  ∫ x, rawDensity f (boundaryLambda f) (boundaryLambda (fun y => f y * boundaryLambda f y)) x

/-- Identification of the primary physical-space formula with the ordered angular
Fourier multiplier, including the factor 24 and the four conversion factors 2π. -/
theorem originalFourth_eq_fourierFourth {m} {f : Plane m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : originalFourth f = fourierFourth f := by
  let c : ℝ := 2*π
  let u : Plane m → ℂ := fun y => (f y:ℂ)
  let g : SchwartzMap (Plane m) ℂ := (hc.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  have hg : (g : Plane m → ℂ) = u := rfl
  let A := pairField (profileKernel aSymbol (𝓕 (g : Plane m → ℂ)))
  let S := pairField (profileKernel sSymbol (𝓕 (g : Plane m → ℂ)))
  let T := pairField (profileKernel tSymbol (𝓕 (g : Plane m → ℂ)))
  let a := boundaryLambda f
  let p := fun y => f y * a y
  let b := boundaryLambda p
  have ha : ContDiff ℝ ∞ a := by
    change ContDiff ℝ ∞ (boundaryLambda f)
    rw [boundaryLambda_eq_halfLaplacian hf hc]
    exact CompactFeedback.halfLaplacian_smooth hf hc
  have hp : ContDiff ℝ ∞ p := hf.mul ha
  have hpc : HasCompactSupport p := hc.mul_right
  have ha' (x : Plane m) : (a x : ℂ) = c • unitLambda (⇑g) x := cast_boundary_eq_unitLambda hf hc x
  have hb' (x : Plane m) : (b x : ℂ) = c • unitLambda (fun y => (p y:ℂ)) x :=
    cast_boundary_eq_unitLambda hp hpc x
  have hA (x : Plane m) : c^2 • A x = ((a x)^2 : ℝ) := by
    change c^2 • pairField (profileKernel aSymbol _) x = _
    rw [pairField_aSymbol_eq_square,Complex.ofReal_pow,ha']
    simp [unitLambda,Complex.real_smul,mul_pow]
  have hS (x : Plane m) : c^2 • S x = (gradSq f x : ℂ) := by
    have h := sum_fderiv_sq_eq_pairField_sSymbol (EuclideanSpace.basisFun (Fin m) ℝ) g x
    change (c^2 • pairField (profileKernel sSymbol _) x) = _
    rw [←h]
    simp [hg,u,complex_cast_fderiv (hf.differentiable (by simp)),EuclideanSpace.basisFun_apply,
      gradSq,partialD]
  have hprod : (fun y => (p y : ℂ)) = fun y => c • (g y * unitLambda (⇑g) y) := by
    funext y
    simp only [p, Complex.ofReal_mul, ha' y, Complex.real_smul]
    change (f y : ℂ) * (↑c * _) = ↑c * ((f y:ℂ) * _)
    ring
  have hT (x : Plane m) : c^2 • T x = (b x + f x * laplaceX f x : ℝ) := by
    have hl := laplaceX_eq_inverse_multiplier hf g hg x
    change (laplaceX f x : ℂ) = (c^2:ℂ) * 𝓕⁻ (laplaceSpectrum (𝓕 (⇑g))) x at hl
    change c^2 • pairField (profileKernel tSymbol _) x = _
    rw [pairField_tSymbol_eq,Complex.ofReal_add,Complex.ofReal_mul,hb',hprod,unitLambda_smul,hl]
    change c^2 • (unitLambda (fun y => g y * unitLambda (⇑g) y) x +
      g x * 𝓕⁻ (laplaceSpectrum (𝓕 (⇑g))) x) = _
    simp only [Complex.real_smul,Complex.ofReal_pow]
    change _ = _ + (g x) * _
    ring
  let D := PhysicalVariation.reducedDensity A S T
  have heq (x : Plane m) : (WolffQuartic.reducedDensity f a b x : ℂ) = c^4 • D x := by
    rw [←show PhysicalVariation.reducedDensity (fun y => c^2 • A y) (fun y => c^2 • S y)
        (fun y => c^2 • T y) x = c^4 • D x from reducedDensity_scale c A S T x]
    simp only [PhysicalVariation.reducedDensity,hA,hS,hT,WolffQuartic.reducedDensity]
    push_cast
    ring
  have hD : Integrable D := integrable_reducedDensity_schwartz g
  have hD' : Integrable (WolffQuartic.reducedDensity f a b) := by
    have hh := (hD.smul (c^4)).re
    apply hh.congr
    filter_upwards with x
    change (c^4 • D x).re = _
    rw [←heq,Complex.ofReal_re]
  have hInt : (∫ x, WolffQuartic.reducedDensity f a b x) = c^4 * (∫ x, D x).re := by
    have hi := congrArg Complex.re (integral_congr_ae (ae_of_all volume heq))
    simpa only [integral_complex_ofReal,Complex.ofReal_re,integral_smul,Complex.smul_re,smul_eq_mul] using hi
  change (∫ x, rawDensity f a b x) = _
  rw [integrated_variation hf hc ha hD',hInt]
  have hsym : (∫ x, D x) = windowedQuartic quarticSymbol u u u u 1 :=
    reducedDensity_integral_eq_quarticSymbol_schwartz g
  rw [hsym]
  change 24 * (c^4 * _) = 24*c^4*_
  ring

/-- Conjecture 2 of Lewis–Verchota–Vogel is false in each horizontal dimension at least two. -/
theorem secondConjecture_counterexample (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      lvvCubic f = 0 ∧ originalFourth f < 0 := by
  obtain ⟨f,hn,hc,hf,ho,h3,h4⟩ := exists_compact_fourier_counterexample m hm
  exact ⟨f,hn,hc,hf,ho,h3,by rwa [originalFourth_eq_fourierFourth hf hc]⟩

end WolffQuartic
