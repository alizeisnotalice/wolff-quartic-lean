import WolffQuartic.Parity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open MeasureTheory
open scoped ContDiff Gradient
noncomputable section
namespace WolffQuartic
/-- Directional derivative in the indicated Euclidean coordinate. -/
def partialD {m} (i : Fin m) (f : Plane m → ℝ) (x : Plane m) :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
theorem partialD_smooth {m} (i : Fin m) {f : Plane m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialD i f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem derivative_mul {m} (i : Fin m) {f g : Plane m → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Plane m) :
    partialD i (fun y => f y * g y) x = f x * partialD i g x + g x * partialD i f x := by
  simp [partialD,fderiv_fun_mul (hf x) (hg x)]

theorem integral_partialD_eq_zero {m} (i : Fin m) {f : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∫ x, partialD i f x = 0 := by
  have hd : Integrable (partialD i f) := (partialD_smooth i hf).continuous.integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  change Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) at hd
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : Plane m => (1:ℝ)) (g:=f) (v:=EuclideanSpace.single i 1)
    (by simp) (by simpa only [one_mul] using hd) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (by intro; intro; exact differentiableAt_const _) (by intro x _; exact hf.differentiable (by simp) x)
  simpa [partialD] using h

def gradSq {m} (f : Plane m → ℝ) (x : Plane m) := ∑ i, partialD i f x ^ 2
theorem gradSq_eq_norm_fderiv_sq {m} (f : Plane m → ℝ) (x : Plane m) :
    gradSq f x = ‖fderiv ℝ f x‖^2 := by
  have hn : ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
    rw [← toDual_gradient]
    exact (InnerProductSpace.toDual ℝ (Plane m)).norm_map _
  rw [hn,EuclideanSpace.norm_sq_eq]
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  rw [partialD,← toDual_gradient,InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_right]
  simp [Real.norm_eq_abs]

def laplaceX {m} (f : Plane m → ℝ) (x : Plane m) := ∑ i, partialD i (partialD i f) x
def gradDotX {m} (f a : Plane m → ℝ) (x : Plane m) := ∑ i, partialD i f x * partialD i a x
def flux {m} (i : Fin m) (f a : Plane m → ℝ) (x : Plane m) := f x * partialD i f x * (a x * a x)

def reducedDensity {m} (f a b : Plane m → ℝ) (x : Plane m) :=
  (b x + f x * laplaceX f x) * (gradSq f x - a x^2)/2 + gradSq f x ^ 2/4 + a x^4/12
/-- LVV (6-4) for θ=0; a=Λf, b=Λ(fΛf). -/
def rawDensity {m} (f a b : Plane m → ℝ) (x : Plane m) :=
  12*f x*gradSq f x*laplaceX f x + 24*f x*a x*gradDotX f a x +
  12*(gradSq f x-a x^2)*b x + 2*a x^4 + 12*gradSq f x*a x^2 + 6*gradSq f x^2

private theorem flux_smooth {m} (i : Fin m) {f a : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (flux i f a) :=
  (hf.mul (partialD_smooth i hf)).mul (ha.mul ha)

theorem flux_identity {m} {f a b : Plane m → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : ContDiff ℝ ∞ a) (x : Plane m) :
    rawDensity f a b x = 24*reducedDensity f a b x + 12*∑ i, partialD i (flux i f a) x := by
  have hd := hf.differentiable (by simp); have ha' := ha.differentiable (by simp)
  have h i : partialD i (flux i f a) x =
      partialD i f x ^ 2 * a x ^ 2 + (f x * a x ^ 2) * partialD i (partialD i f) x
        + (2*f x*a x) * (partialD i f x * partialD i a x) := by
    have hg := (partialD_smooth i hf).differentiable (by simp)
    change partialD i (fun y => (f y * partialD i f y) * (a y*a y)) x = _
    rw [derivative_mul i (f:=fun y => f y*partialD i f y) (g:=fun y => a y*a y) (hd.mul hg) (ha'.mul ha'), derivative_mul i hd hg, derivative_mul i ha' ha']
    ring
  simp only [h, Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  change _ = _ + 12*(gradSq f x * a x^2 + (f x*a x^2)*laplaceX f x +
      (2*f x*a x)*gradDotX f a x)
  unfold rawDensity reducedDensity
  ring

theorem integrated_variation {m} {f a b : Plane m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ha : ContDiff ℝ ∞ a)
    (hi : Integrable (reducedDensity f a b)) :
    (∫ x, rawDensity f a b x) = 24 * ∫ x, reducedDensity f a b x := by
  have hcompact i : HasCompactSupport (flux i f a) := hc.mul_right.mul_right
  have hI (i : Fin m) : Integrable (partialD i (flux i f a)) :=
    (partialD_smooth i (flux_smooth i hf ha)).continuous.integrable_of_hasCompactSupport
      ((hcompact i).fderiv_apply ℝ (EuclideanSpace.single i 1))
  simp_rw [flux_identity hf ha]
  rw [integral_add (hi.const_mul 24) ((integrable_finsetSum _ (fun i _ => hI i)).const_mul 12),
    integral_const_mul,integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  simp [integral_partialD_eq_zero _ (flux_smooth _ hf ha) (hcompact _)]
end WolffQuartic
