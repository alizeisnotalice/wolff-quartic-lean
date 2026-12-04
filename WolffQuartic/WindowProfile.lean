import WolffQuartic.Localization
import WolffQuartic.Embedding
import WolffQuartic.Parity

open Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section
namespace WolffQuartic

/-- The literal odd sine roof viewed in unit-period horizontal coordinates. -/
def windowedSineRoof {m : ℕ} (i j : Fin m) (χ : Plane m → ℝ) (R : ℝ) (x : Plane m) : ℝ :=
  χ (R⁻¹ • x) * sineRoof (2 * Real.pi * x i) (2 * Real.pi * x j)

private def phase2 (k : Freq) (a b : ℝ) : ℂ :=
  Complex.exp ((↑((k.1 : ℝ) * a + (k.2 : ℝ) * b) : ℂ) * Complex.I)

private theorem positivePhase_liftFreq {m : ℕ} (i j : Fin m) (k : Freq) (x : Plane m) :
    positivePhase x (liftFreq i j k) = phase2 k (2 * Real.pi * x i) (2 * Real.pi * x j) := by
  unfold positivePhase phase2 liftFreq
  simp only [inner_add_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  congr 3
  ring

private theorem sineModeSum_eq (a b : ℝ) :
    (∑ q ∈ modes.toFinset, sineCoefficient q * phase2 q.1 a b) = (sineRoof a b : ℂ) := by
  classical
  norm_num [modes, sineCoefficient, signedSineWeight, phase2, sineRoof, Finset.sum_insert,
    Finset.mem_insert, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  have ht : (↑a * 2 : ℂ) = ↑(a * 2) := by norm_num
  have hcosRe : (Complex.cos (↑a * 2)).re = Real.cos (a * 2) := by
    rw [ht, Complex.cos_ofReal_re]
  have hcosIm : (Complex.cos (↑a * 2)).im = 0 := by
    rw [ht, Complex.cos_ofReal_im]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
      Complex.sin_ofReal_re, Real.sin_add, Real.cos_add] <;>
    ring_nf <;> simp [hcosRe, hcosIm]

/-- The exact Fourier coefficients synthesize the physical, real sine roof with frequency `2π`.
    The cutoff is applied at scale `R`. -/
theorem finiteWindow_matches_sine {m : ℕ} (i j : Fin m) (χ : Plane m → ℝ) (R : ℝ) :
    finiteWindow (fun x ↦ (χ x : ℂ)) modes.toFinset (fun q ↦ liftFreq i j q.1) sineCoefficient R =
      (fun x ↦ (windowedSineRoof i j χ R x : ℂ)) := by
  funext x
  have heq (q : Freq × ℤ) : sineCoefficient q * modeWindow (fun z ↦ (χ z : ℂ)) R
      (liftFreq i j q.1) x = (χ (R⁻¹ • x) : ℂ) * (sineCoefficient q *
        phase2 q.1 (2 * Real.pi * x i) (2 * Real.pi * x j)) := by
    simp only [modeWindow, positivePhase_liftFreq]
    ring
  simp only [finiteWindow, heq, ← Finset.mul_sum, sineModeSum_eq, windowedSineRoof, Complex.ofReal_mul]

theorem windowedSineRoof_smooth {m : ℕ} (i j : Fin m) {χ : Plane m → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (R : ℝ) : ContDiff ℝ ∞ (windowedSineRoof i j χ R) := by
  unfold windowedSineRoof sineRoof
  fun_prop

theorem windowedSineRoof_compact {m : ℕ} (i j : Fin m) {χ : Plane m → ℝ}
    (hχ : HasCompactSupport χ) {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (windowedSineRoof i j χ R) :=
  (hχ.comp_smul (inv_ne_zero hR)).mul_right

theorem windowedSineRoof_odd {m : ℕ} (i j : Fin m) {χ : Plane m → ℝ} (hχ : Function.Even χ)
    (R : ℝ) : Function.Odd (windowedSineRoof i j χ R) := by
  intro x
  unfold windowedSineRoof
  rw [smul_neg, hχ]
  change χ (R⁻¹ • x) * sineRoof (2 * Real.pi * -(x i)) (2 * Real.pi * -(x j)) = _
  rw [mul_neg, mul_neg, sineRoof_odd, mul_neg]

theorem windowedSineRoof_cubic {m : ℕ} (i j : Fin m) {χ : Plane m → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (he : Function.Even χ) (R : ℝ) :
    lvvCubic (windowedSineRoof i j χ R) = 0 :=
  cubic_of_odd _ ((windowedSineRoof_smooth i j hχ R).differentiable (by simp))
    (windowedSineRoof_odd i j he R)

/-- A common real compact window for the physical even-cutoff argument. -/
theorem exists_sineCutoff (m : ℕ) : ∃ χ : Plane m → ℝ, HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
    Function.Even χ ∧ χ =ᶠ[𝓝 (0 : Plane m)] 1 ∧ 0 < ∫ x, χ x ^ 4 := by
  obtain ⟨χ, hc, hs, he, h₁⟩ := exists_evenCompactWindow (E := Plane m)
  have hzero : χ 0 ≠ 0 := by
    have hval : χ 0 = 1 := h₁.eq_of_nhds
    rw [hval]
    norm_num
  exact ⟨χ, hc, hs, he, h₁, cutoffIntegral_fourth_pos hc hs.continuous hzero⟩

end WolffQuartic
