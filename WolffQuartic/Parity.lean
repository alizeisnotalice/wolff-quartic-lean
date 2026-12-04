import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace WolffQuartic
abbrev Plane (m : ℕ) := EuclideanSpace ℝ (Fin m)
def poissonKernel (m : ℕ) (t : ℝ) (z : Plane m) : ℝ :=
  Real.Gamma (((m:ℝ)+1)/2) / Real.pi ^ (((m:ℝ)+1)/2) *
    t / (t^2 + ‖z‖^2) ^ (((m:ℝ)+1)/2)
/-- Boundary data at height zero and the half-space Poisson convolution above it. -/
def extension {m} (f : Plane m → ℝ) (t : ℝ) (x : Plane m) : ℝ :=
  if t=0 then f x else ∫ y : Plane m, poissonKernel m t (x-y)*f y
def boundaryLambda {m} (f : Plane m → ℝ) (x : Plane m) : ℝ :=
  -derivWithin (fun t => extension f t x) (Ici 0) 0
def lvvCubic {m} (f : Plane m → ℝ) : ℝ :=
  ∫ x, boundaryLambda f x * (3 * ‖fderiv ℝ f x‖^2 - (boundaryLambda f x)^2)

theorem extension_reflect {m} (f : Plane m → ℝ) (hf : ∀ x, f (-x) = -f x)
    (t : ℝ) (x : Plane m) : extension f t (-x) = -extension f t x := by
  unfold extension
  split_ifs with ht
  · exact hf x
  · rw [← integral_neg_eq_self (fun y : Plane m => poissonKernel m t (-x-y)*f y) volume,
      ← integral_neg]
    congr 1
    funext y
    rw [hf,show -x - -y = -(x-y) by abel]
    simp only [poissonKernel,norm_neg,mul_neg]

theorem boundaryLambda_reflect {m} (f : Plane m → ℝ) (hf : ∀ x, f (-x) = -f x)
    (x : Plane m) : boundaryLambda f (-x) = -boundaryLambda f x := by
  unfold boundaryLambda
  have h : (fun t => extension f t (-x)) = -(fun t => extension f t x) :=
    funext fun t => extension_reflect _ hf t x
  rw [h,derivWithin.neg]

theorem fderiv_even {m} (f : Plane m → ℝ) (hd : Differentiable ℝ f)
    (hf : ∀ x, f (-x) = -f x) (x : Plane m) : fderiv ℝ f (-x) = fderiv ℝ f x := by
  have hg := ((hd (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg).fderiv
  have he : f ∘ (fun y : Plane m => -y) = -f := funext hf
  change fderiv ℝ (f ∘ (fun y : Plane m => -y)) x = _ at hg
  rw [he,fderiv_neg] at hg
  simpa using (congrArg Neg.neg hg).symm

theorem cubic_of_odd {m} (f : Plane m → ℝ) (hd : Differentiable ℝ f)
    (hf : ∀ x, f (-x) = -f x) : lvvCubic f = 0 := by
  let F := fun x => boundaryLambda f x * (3 * ‖fderiv ℝ f x‖^2 - (boundaryLambda f x)^2)
  have h (x : Plane m) : F (-x) = -F x := by
    simp [F,boundaryLambda_reflect _ hf,fderiv_even _ hd hf]
  have hi := integral_neg_eq_self F volume
  simp only [h,integral_neg] at hi
  change (∫ x, F x) = 0
  linarith

def sineRoof (x y : ℝ) : ℝ := Real.sin x + (1+Real.cos (2*x))*Real.sin y/8
theorem sineRoof_odd (x y : ℝ) : sineRoof (-x) (-y) = -sineRoof x y := by
  simp [sineRoof]; ring
theorem cutoff_roof_odd {m} (i j : Fin m) (χ : Plane m → ℝ)
    (he : ∀ x, χ (-x) = χ x) (R : ℝ) (x : Plane m) :
    χ (R⁻¹ • -x) * sineRoof ((-x) i) ((-x) j) =
      -(χ (R⁻¹ • x) * sineRoof (x i) (x j)) := by
  rw [smul_neg, he]
  change _ * sineRoof (-(x i)) (-(x j)) = _
  rw [sineRoof_odd,mul_neg]

/-- A finite smooth compact truncation of the literal odd roof. -/
def cutoffRoof {m} (i j : Fin m) (χ : Plane m → ℝ) (R : ℝ) (x : Plane m) : ℝ :=
  χ (R⁻¹ • x) * sineRoof (x i) (x j)

theorem cutoffRoof_smooth {m} (i j : Fin m) {χ : Plane m → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffRoof i j χ R) := by
  unfold cutoffRoof sineRoof
  fun_prop

theorem cutoffRoof_compact {m} (i j : Fin m) {χ : Plane m → ℝ}
    (hc : HasCompactSupport χ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (cutoffRoof i j χ R) :=
  (hc.comp_smul (inv_ne_zero hR)).mul_right

theorem cutoffRoof_cubic {m} (i j : Fin m) {χ : Plane m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (he : ∀ x, χ (-x) = χ x) (R : ℝ) : lvvCubic (cutoffRoof i j χ R) = 0 :=
  cubic_of_odd _ ((cutoffRoof_smooth i j hχ R).differentiable (by simp))
    (cutoff_roof_odd i j χ he R)
end WolffQuartic
