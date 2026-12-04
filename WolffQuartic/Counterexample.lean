import WolffQuartic.Transfer
import WolffQuartic.WindowProfile
open MeasureTheory Filter Module
open scoped Topology ContDiff FourierTransform
noncomputable section
namespace WolffQuartic

/-- The fourth derivative expressed by the LVV Fourier symbol in Mathlib's 2π convention. -/
def fourierFourth {m} (f : Plane m → ℝ) : ℝ :=
  let fc := fun x => (f x : ℂ)
  24 * (2 * Real.pi)^4 * (windowedQuartic quarticSymbol fc fc fc fc 1).re

theorem fourierFourth_zero {m} : fourierFourth (0 : Plane m → ℝ) = 0 := by
  simp [fourierFourth,windowedQuartic,fourierQuarticIntegrand,Real.fourier_eq']

theorem exists_compact_fourier_counterexample (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : Plane m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
      lvvCubic f = 0 ∧ fourierFourth f < 0 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨χ,hc,hs,he,_,hmass⟩ := exists_sineCutoff m
  have hc' : HasCompactSupport (fun x => (χ x:ℂ)) := hc.comp_left Complex.ofReal_zero
  have hs' : ContDiff ℝ ∞ (fun x => (χ x:ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  have ht := literal_localization hij hc' hs'
  have hmassEq : (∫ x, (χ x:ℂ)^4) = ((∫ x, χ x^4 : ℝ):ℂ) := by
    simp only [← Complex.ofReal_pow,integral_complex_ofReal]
  rw [hmassEq, ← Complex.ofReal_mul] at ht
  have hn : (∫ x, χ x ^ 4 : ℝ)*finiteQuartic < 0 :=
    mul_neg_of_pos_of_neg hmass (strict_negative.trans (by norm_num))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hev := hre.eventually_lt_const (by simpa using hn)
  obtain ⟨R,hR,hneg⟩ := ((eventually_gt_atTop (0:ℝ)).and hev).exists
  let f := windowedSineRoof i j χ R
  let fc := fun x => (f x:ℂ)
  have hw : sineWindow (fun x => (χ x:ℂ)) i j R = fc := finiteWindow_matches_sine i j χ R
  change (windowedQuartic quarticSymbol _ _ _ _ R).re < 0 at hneg
  rw [hw] at hneg
  have hw1 : windowedQuartic quarticSymbol fc fc fc fc 1 =
      (↑(R^finrank ℝ (Plane m)):ℂ) * windowedQuartic quarticSymbol fc fc fc fc R := by
    simp only [windowedQuartic,one_pow,Complex.ofReal_one,inv_one,one_mul]
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero _ hR.ne'),one_mul]
  have hF : fourierFourth f < 0 := by
    change 24*(2*Real.pi)^4 * (windowedQuartic quarticSymbol fc fc fc fc 1).re < 0
    rw [hw1]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hneg)
  refine ⟨f,?_,windowedSineRoof_compact i j hc hR.ne',windowedSineRoof_smooth i j hs R,
    windowedSineRoof_odd i j he R,windowedSineRoof_cubic i j hs he R,hF⟩
  intro h
  rw [h,fourierFourth_zero] at hF
  exact lt_irrefl 0 hF
end WolffQuartic
