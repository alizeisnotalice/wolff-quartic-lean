import WolffQuartic.Variation
import Mathlib.Analysis.Distribution.FourierMultiplier

open FourierTransform
open scoped ContDiff Laplacian LineDeriv Real

noncomputable section
namespace WolffQuartic

theorem complex_cast_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  exact congrArg (fun l : E →L[ℝ] ℂ => l v)
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv)

theorem schwartz_laplacian_cast {m} {f : Plane m → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : SchwartzMap (Plane m) ℂ) (hg : (g : Plane m → ℂ) = fun x => (f x : ℂ))
    (x : Plane m) : (Δ g) x = (laplaceX f x : ℂ) := by
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  have hfirst (i : Fin m) : ((∂_{B i} g : SchwartzMap (Plane m) ℂ) : Plane m → ℂ) =
      fun y => (partialD i f y : ℂ) := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,hg,complex_cast_fderiv (hf.differentiable (by simp))]
    simp [B,EuclideanSpace.basisFun_apply,partialD]
  rw [SchwartzMap.laplacian_eq_sum B,sum_apply,laplaceX,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,hfirst,
    complex_cast_fderiv ((partialD_smooth i hf).differentiable (by simp))]
  simp [B,EuclideanSpace.basisFun_apply,partialD]

/-- With cyclic Euclidean Fourier coordinates, the horizontal Laplacian has symbol
`-(2π)²‖ξ‖²`. The right hand side uses the ordinary unbundled inverse Fourier integral. -/
theorem laplaceX_eq_inverse_multiplier {m} {f : Plane m → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : SchwartzMap (Plane m) ℂ) (hg : (g : Plane m → ℂ) = fun x => (f x : ℂ))
    (x : Plane m) :
    (laplaceX f x : ℂ) = ((2 * π : ℝ) ^ 2 : ℂ) *
      (𝓕⁻ (fun ξ : Plane m => -((‖ξ‖ : ℂ)^2) * (𝓕 (g : Plane m → ℂ)) ξ)) x := by
  let H := SchwartzMap.smulLeftCLM ℂ (fun ξ : Plane m => ‖ξ‖ ^ 2) (𝓕 g)
  have hh : ((-H : SchwartzMap (Plane m) ℂ) : Plane m → ℂ) =
      fun ξ => -((‖ξ‖ : ℂ)^2) * (𝓕 (g : Plane m → ℂ)) ξ := by
    funext ξ
    simp [H,SchwartzMap.smulLeftCLM_apply_apply (show (fun ξ : Plane m => ‖ξ‖^2).HasTemperateGrowth by fun_prop),SchwartzMap.fourier_coe,
      Complex.real_smul]
  rw [←schwartz_laplacian_cast hf g hg x,←hh,←SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_neg,SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply]
  simp [H,Complex.real_smul]

end WolffQuartic
