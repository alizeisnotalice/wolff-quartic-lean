import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

open Filter MeasureTheory MeasureTheory.Measure Module
open scoped Classical ContDiff FourierTransform RealInnerProductSpace Topology

set_option linter.unusedSectionVars false

noncomputable section
namespace WolffQuartic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev FourierTriple (E : Type*) := E × E × E

def tripleSum (x : FourierTriple E) : E := x.1 + x.2.1 + x.2.2

@[fun_prop] theorem continuous_tripleSum : Continuous (tripleSum : FourierTriple E → E) := by
  unfold tripleSum
  fun_prop

@[simp] theorem tripleSum_add (x y : FourierTriple E) : tripleSum (x + y) = tripleSum x + tripleSum y := by
  simp [tripleSum, Prod.fst_add, Prod.snd_add]
  abel

@[simp] theorem tripleSum_smul (r : ℝ) (x : FourierTriple E) : tripleSum (r • x) = r • tripleSum x := by
  simp [tripleSum, smul_add]

/-- Power growth on the three independent coordinates of the Fourier resonance plane. -/
def PolynomiallyBounded (σ : FourierTriple E → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, ‖σ x‖ ≤ C * (1 + ‖x‖) ^ d

/-- The three factors of the Fourier profile on the independent coordinates. -/
def independentFactors (g : E → ℂ) (x : FourierTriple E) : ℂ :=
  g x.1 * (g x.2.1 * g x.2.2)

private def rescaledModeIntegrand (g : E → ℂ) (σ : FourierTriple E → ℂ)
    (k : FourierTriple E) (k₄ : E) (R : ℝ) (η : FourierTriple E) : ℂ :=
  (σ (k + R⁻¹ • η) * independentFactors g η) * g (-(R • (tripleSum k + k₄)) - tripleSum η)

/-- The integral after setting `ξⱼ = kⱼ + ηⱼ / R` in the three independent coordinates. -/
def rescaledModeIntegral (g : E → ℂ) (σ : FourierTriple E → ℂ)
    (k : FourierTriple E) (k₄ : E) (R : ℝ) : ℂ :=
  ∫ η, rescaledModeIntegrand g σ k k₄ R η

private theorem one_add_norm_triple_le (η : FourierTriple E) :
    1 + ‖η‖ ≤ (1 + ‖η.1‖) * ((1 + ‖η.2.1‖) * (1 + ‖η.2.2‖)) := by
  have h₁ := norm_nonneg η.1
  have h₂ := norm_nonneg η.2.1
  have h₃ := norm_nonneg η.2.2
  have hp : 1 ≤ (1 + ‖η.2.1‖) * (1 + ‖η.2.2‖) := by nlinarith
  rw [Prod.norm_def, Prod.norm_def, add_max, add_max]
  refine max_le ?_ (max_le ?_ ?_)
  · exact le_mul_of_one_le_right (by positivity) hp
  · exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1 + ‖η.2.2‖)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1 + ‖η.1‖))
  · exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1 + ‖η.2.1‖)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1 + ‖η.1‖))

private theorem integrable_weighted_norm (g : SchwartzMap E ℂ) (d : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ d * ‖g x‖) := by
  have hbound : ∀ x : E, (1 + ‖x‖) ^ d ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by
    intro x
    calc
      (1 + ‖x‖) ^ d ≤ (2 * max 1 ‖x‖) ^ d := by
        gcongr
        linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
      _ = 2 ^ d * (max 1 ‖x‖) ^ d := mul_pow ..
      _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by
        gcongr
        rcases le_total 1 ‖x‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]
          linarith [pow_nonneg (norm_nonneg x) d]
  have hi := ((g.integrable (μ := volume)).norm.add (g.integrable_pow_mul volume d)).const_mul (2 ^ d)
  refine hi.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((continuous_const.add continuous_norm).pow d |>.mul g.continuous.norm).aestronglyMeasurable
  · change ‖(1 + ‖x‖) ^ d * ‖g x‖‖ ≤ 2 ^ d * (‖g x‖ + ‖x‖ ^ d * ‖g x‖)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2 ^ d * (1 + ‖x‖ ^ d)) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
      _ = _ := by ring

private theorem tendsto_scaled_triple (k η : FourierTriple E) :
    Tendsto (fun R : ℝ ↦ k + R⁻¹ • η) atTop (𝓝 k) := by
  have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  simpa using (hinv.smul_const η).const_add k

private theorem tendsto_translated_cutoff (g : SchwartzMap E ℂ) (s v : E) (hs : s ≠ 0) :
    Tendsto (fun R : ℝ ↦ g (-(R • s) - v)) atTop (𝓝 0) := by
  apply g.tendsto_cocompact.comp
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hscale : Tendsto (fun R : ℝ ↦ R * ‖s‖) atTop atTop :=
    tendsto_id.atTop_mul_const (norm_pos_iff.mpr hs)
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-‖v‖) hscale)
  simp only [← sub_eq_add_neg]
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  simpa only [norm_neg, norm_smul, Real.norm_of_nonneg hR] using norm_sub_norm_le (-(R • s)) v

private theorem rescaledModeIntegral_tendsto_integrable (g : SchwartzMap E ℂ) {σ : FourierTriple E → ℂ}
    (hσ : Continuous σ) (hgrowth : PolynomiallyBounded σ) (k : FourierTriple E) (k₄ : E) :
    Tendsto (rescaledModeIntegral g σ k k₄) atTop
      (𝓝 (if tripleSum k + k₄ = 0 then
        σ k * (∫ η, independentFactors g η * g (-tripleSum η)) else 0)) ∧
      ∀ᶠ R in atTop, Integrable (rescaledModeIntegrand g σ k k₄ R) := by
  classical
  obtain ⟨C, d, hC, hpoly⟩ := hgrowth
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  have hM : 0 ≤ M := apply_nonneg _ _
  let w : E → ℝ := fun x ↦ (1 + ‖x‖) ^ d * ‖g x‖
  let K : ℝ := C * (1 + ‖k‖) ^ d * M
  have hw : Integrable w := integrable_weighted_norm g d
  let D : FourierTriple E → ℝ := fun η ↦ K * (w η.1 * (w η.2.1 * w η.2.2))
  have hD : Integrable D := (hw.mul_prod (hw.mul_prod hw)).const_mul K
  let L : FourierTriple E → ℂ := fun η ↦ if tripleSum k + k₄ = 0 then
    σ k * (independentFactors g η * g (-tripleSum η)) else 0
  have hmeas (R : ℝ) : AEStronglyMeasurable (rescaledModeIntegrand g σ k k₄ R) volume := by
    apply Continuous.aestronglyMeasurable
    unfold rescaledModeIntegrand independentFactors
    fun_prop
  have hdom : ∀ᶠ (R : ℝ) in atTop, ∀ᵐ η ∂volume, ‖rescaledModeIntegrand g σ k k₄ R η‖ ≤ D η := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    filter_upwards with η
    have hsmall : ‖R⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
      exact inv_le_one_of_one_le₀ hR
    have hgrowth' : 1 + ‖k + R⁻¹ • η‖ ≤ (1 + ‖k‖) *
        ((1 + ‖η.1‖) * ((1 + ‖η.2.1‖) * (1 + ‖η.2.2‖))) := by
      calc
        _ ≤ 1 + (‖k‖ + ‖R⁻¹ • η‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (1 + ‖k‖) * (1 + ‖η‖) := by
          rw [norm_smul]
          nlinarith [mul_le_of_le_one_left (norm_nonneg η) hsmall,
            mul_nonneg (norm_nonneg k) (norm_nonneg η)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_norm_triple_le η) (by positivity)
    have hsymbol := (hpoly (k + R⁻¹ • η)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgrowth' d) hC)
    have hlast := g.norm_le_seminorm (𝕜 := ℝ) (-(R • (tripleSum k + k₄)) - tripleSum η)
    rw [rescaledModeIntegrand, norm_mul, norm_mul]
    calc
      _ ≤ (C * ((1 + ‖k‖) * ((1 + ‖η.1‖) *
            ((1 + ‖η.2.1‖) * (1 + ‖η.2.2‖)))) ^ d *
            ‖independentFactors (⇑g) η‖) * M := by
        gcongr
      _ = _ := by
        simp only [D, K, w, independentFactors, norm_mul, mul_pow]
        ring
  have hlim : Tendsto (rescaledModeIntegral g σ k k₄) atTop (𝓝 (∫ η, L η)) := by
    refine tendsto_integral_filter_of_dominated_convergence D (.of_forall hmeas) hdom hD ?_
    filter_upwards with η
    have hfirst := hσ.continuousAt.tendsto.comp (tendsto_scaled_triple k η)
    have hfirst' := hfirst.mul_const (independentFactors (⇑g) η)
    by_cases h : tripleSum k + k₄ = 0
    · simpa [rescaledModeIntegrand, L, h, mul_assoc, Function.comp_def] using
        hfirst'.mul (tendsto_const_nhds (x := g (-tripleSum η)))
    · simpa [rescaledModeIntegrand, L, h, Function.comp_def] using
        hfirst'.mul (tendsto_translated_cutoff g (tripleSum k + k₄) (tripleSum η) h)
  refine ⟨?_, ?_⟩
  · by_cases h : tripleSum k + k₄ = 0 <;> simpa [L, h, integral_const_mul] using hlim
  · filter_upwards [hdom] with R hR using hD.mono' (hmeas R) hR

/-- Localized Fourier tuples with nonzero total wave vector vanish in the large-scale limit.
    Each resonant tuple tends to its symbol value times the cutoff convolution at frequency zero. -/
theorem rescaledModeIntegral_tendsto (g : SchwartzMap E ℂ) {σ : FourierTriple E → ℂ}
    (hσ : Continuous σ) (hgrowth : PolynomiallyBounded σ) (k : FourierTriple E) (k₄ : E) :
    Tendsto (rescaledModeIntegral g σ k k₄) atTop
      (𝓝 (if tripleSum k + k₄ = 0 then
        σ k * (∫ η, independentFactors g η * g (-tripleSum η)) else 0)) :=
  (rescaledModeIntegral_tendsto_integrable g hσ hgrowth k k₄).1

/-- The forward transform uses the phase `exp(-2πi ⟪x,k⟫)`. -/
def positivePhase (x k : E) : ℂ := Complex.exp ((↑(2 * Real.pi * ⟪x, k⟫) : ℂ) * Complex.I)

@[fun_prop] theorem continuous_positivePhase : Continuous (fun z : E × E ↦ positivePhase z.1 z.2) := by
  unfold positivePhase
  fun_prop

@[simp] theorem norm_positivePhase (x k : E) : ‖positivePhase x k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem positivePhase_add (x k l : E) :
    positivePhase x (k + l) = positivePhase x k * positivePhase x l := by
  simp only [positivePhase, inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem positivePhase_comm (x k : E) : positivePhase x k = positivePhase k x := by
  simp only [positivePhase, real_inner_comm x k]

private theorem integrable_independentFactors {g : E → ℂ} (hg : Integrable g) :
    Integrable (independentFactors g) := by
  change Integrable (fun η : FourierTriple E ↦ g η.1 * (g η.2.1 * g η.2.2)) _
  exact hg.mul_prod (hg.mul_prod hg)

private theorem integral_independentFactors (a : E → ℂ) :
    (∫ η, independentFactors a η) = (∫ x, a x) ^ 3 := by
  let μ : Measure E := volume
  change (∫ η : E × E × E, a η.1 * (a η.2.1 * a η.2.2) ∂μ.prod (μ.prod μ)) =
    (∫ x, a x ∂μ) ^ 3
  rw [integral_prod_mul a (fun y : E × E ↦ a y.1 * a y.2), integral_prod_mul a a]
  ring

set_option maxHeartbeats 800000 in
/-- The contribution at an exactly resonant tuple is the fourth power of the original cutoff,
    integrated in physical space. The use of the standard `2π` phase contributes no constant. -/
theorem resonantCutoff_eq_integral_fourth (χ : SchwartzMap E ℂ) :
    (∫ η, independentFactors (⇑(𝓕 χ : SchwartzMap E ℂ)) η * (𝓕 χ : SchwartzMap E ℂ) (-tripleSum η)) = ∫ x, χ x ^ 4 := by
  let g : SchwartzMap E ℂ := 𝓕 χ
  let F : FourierTriple E → E → ℂ := fun η x ↦
    independentFactors (⇑g) η * (positivePhase x (tripleSum η) * χ x)
  have hi : Integrable (Function.uncurry F)
      ((volume : Measure (FourierTriple E)).prod (volume : Measure E)) := by
    have hg : Integrable (⇑g) (volume : Measure E) := g.integrable
    have hp := integrable_independentFactors hg
    have hχ : Integrable (⇑χ) (volume : Measure E) := χ.integrable
    refine (hp.norm.mul_prod hχ.norm).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F independentFactors
      fun_prop
    · simp only [Function.uncurry, F, norm_mul, norm_positivePhase, one_mul, le_refl]
  have hforward (η : FourierTriple E) :
      (∫ x, positivePhase x (tripleSum η) * χ x) = g (-tripleSum η) := by
    simp only [g, SchwartzMap.fourier_coe, Real.fourier_eq', positivePhase, inner_neg_right, neg_mul,
      mul_neg, neg_neg, smul_eq_mul]
  have hinverse (x : E) : (∫ k, g k * positivePhase x k) = χ x := by
    have hg : Integrable (𝓕 (⇑χ)) := g.integrable
    have heq := congrFun (χ.continuous.fourierInv_fourier_eq χ.integrable hg) x
    rw [← heq, Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with k
    rw [positivePhase_comm x k, mul_comm (g k)]
    rfl
  calc
    _ = ∫ η, ∫ x, F η x := by
      apply integral_congr_ae
      filter_upwards with η
      simp only [F, integral_const_mul, hforward]
      rfl
    _ = ∫ x, ∫ η, F η x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      let a : E → ℂ := fun k ↦ g k * positivePhase x k
      have hproduct (η : FourierTriple E) : F η x = (a η.1 * (a η.2.1 * a η.2.2)) * χ x := by
        simp only [F, a, independentFactors, tripleSum, positivePhase_add]
        ring
      simp only [hproduct, integral_mul_const]
      change (∫ η, independentFactors a η) * χ x = χ x ^ 4
      rw [integral_independentFactors]
      simp only [a, hinverse]
      ring

/-- The windowed plane wave with wave vector `k` in the `2π` Fourier convention. -/
def modeWindow (χ : E → ℂ) (R : ℝ) (k : E) (x : E) : ℂ :=
  χ (R⁻¹ • x) * positivePhase x k

/-- Scaling and modulation of a single wave. -/
theorem fourier_modeWindow (χ : E → ℂ) {R : ℝ} (hR : 0 < R) (k ξ : E) :
    𝓕 (modeWindow χ R k) ξ = (↑(R ^ finrank ℝ E) : ℂ) * (𝓕 χ) (R • (ξ - k)) := by
  let f : E → ℂ := fun x ↦ positivePhase x (-(R • (ξ - k))) * χ x
  have hf (x : E) : f (R⁻¹ • x) =
      Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • modeWindow χ R k x := by
    have hinner : ⟪R⁻¹ • x, -(R • (ξ - k))⟫ = ⟪x, k⟫ - ⟪x, ξ⟫ := by
      rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ hR.ne', one_mul, inner_sub_right]
      ring
    have hexp : (↑(2 * Real.pi * (⟪x, k⟫ - ⟪x, ξ⟫)) : ℂ) * Complex.I =
        (↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I +
          (↑(2 * Real.pi * ⟪x, k⟫) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [f, positivePhase, hinner, hexp, Complex.exp_add, modeWindow, smul_eq_mul]
    ring
  have hf' : (∫ x, f x) = (𝓕 χ) (R • (ξ - k)) := by
    simp only [f, Real.fourier_eq', positivePhase, inner_neg_right, mul_neg, neg_mul, smul_eq_mul]
  rw [Real.fourier_eq', ← hf', ← Complex.real_smul,
    ← Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) f hR.le]
  simp_rw [hf]

/-- Four Fourier profiles paired with a symbol on the resonance plane. -/
def fourierQuarticIntegrand (σ : FourierTriple E → ℂ) (f₁ f₂ f₃ f₄ : E → ℂ)
    (ξ : FourierTriple E) : ℂ :=
  (σ ξ * (f₁ ξ.1 * (f₂ ξ.2.1 * f₃ ξ.2.2))) * f₄ (-tripleSum ξ)

/-- Normalized resonance-plane functional on four physical profiles. -/
def windowedQuartic (σ : FourierTriple E → ℂ) (f₁ f₂ f₃ f₄ : E → ℂ) (R : ℝ) : ℂ :=
  (↑(R ^ finrank ℝ E) : ℂ)⁻¹ * ∫ ξ, fourierQuarticIntegrand σ (𝓕 f₁) (𝓕 f₂) (𝓕 f₃) (𝓕 f₄) ξ

private theorem finrank_fourierTriple : finrank ℝ (FourierTriple E) = 3 * finrank ℝ E := by
  simp only [FourierTriple, Module.finrank_prod]
  omega

private theorem fourierTriple_isAddHaarMeasure : IsAddHaarMeasure (volume : Measure (FourierTriple E)) := by
  let μ : Measure E := volume
  change IsAddHaarMeasure (μ.prod (μ.prod μ))
  have : IsAddHaarMeasure (μ.prod μ) := Measure.prod.instIsAddHaarMeasure μ μ
  exact Measure.prod.instIsAddHaarMeasure μ (μ.prod μ)

private def modeKernel (g : E → ℂ) (σ : FourierTriple E → ℂ) (k : FourierTriple E) (k₄ : E)
    (R : ℝ) : FourierTriple E → ℂ :=
  fourierQuarticIntegrand σ (fun ξ ↦ g (R • (ξ - k.1))) (fun ξ ↦ g (R • (ξ - k.2.1)))
    (fun ξ ↦ g (R • (ξ - k.2.2))) (fun ξ ↦ g (R • (ξ - k₄)))

private theorem modeKernel_rescale (g : E → ℂ) (σ : FourierTriple E → ℂ)
    (k : FourierTriple E) (k₄ : E) {R : ℝ} (hR : 0 < R) (η : FourierTriple E) :
    modeKernel g σ k k₄ R (k + R⁻¹ • η) =
      rescaledModeIntegrand g σ k k₄ R η := by
  have hi (v w : E) : R • (v + R⁻¹ • w - v) = w := by
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hlast : R • (-tripleSum (k + R⁻¹ • η) - k₄) =
      -(R • (tripleSum k + k₄)) - tripleSum η := by
    simp only [sub_eq_add_neg, smul_add, smul_neg, tripleSum_add, tripleSum_smul, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul]
    abel
  simp only [modeKernel, fourierQuarticIntegrand, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, hi, hlast, independentFactors, rescaledModeIntegrand]

/-- The three independent changes of variables contribute the Jacobian `R^(3 dim E)`. -/
theorem windowedQuartic_modeWindow_eq (χ : E → ℂ) (σ : FourierTriple E → ℂ)
    (k : FourierTriple E) (k₄ : E) {R : ℝ} (hR : 0 < R) :
    windowedQuartic σ (modeWindow χ R k.1) (modeWindow χ R k.2.1) (modeWindow χ R k.2.2)
      (modeWindow χ R k₄) R = rescaledModeIntegral (𝓕 χ) σ k k₄ R := by
  let G := modeKernel (𝓕 χ) σ k k₄ R
  let A : ℂ := ↑(R ^ finrank ℝ E)
  have hA : A ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hR.ne')
  have hf (ξ : FourierTriple E) : fourierQuarticIntegrand σ (𝓕 (modeWindow χ R k.1))
      (𝓕 (modeWindow χ R k.2.1)) (𝓕 (modeWindow χ R k.2.2)) (𝓕 (modeWindow χ R k₄)) ξ = A ^ 4 * G ξ := by
    simp only [fourierQuarticIntegrand, fourier_modeWindow χ hR, G, modeKernel, A]
    ring
  have := fourierTriple_isAddHaarMeasure (E := E)
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (FourierTriple E))
    (fun ξ ↦ G (k + ξ)) hR.le
  rw [integral_add_left_eq_self (f := G) k, finrank_fourierTriple] at hscale
  have hrescaled : rescaledModeIntegral (𝓕 χ) σ k k₄ R = ∫ η, G (k + R⁻¹ • η) := by
    apply integral_congr_ae
    filter_upwards with η
    exact (modeKernel_rescale (𝓕 χ) σ k k₄ hR η).symm
  simp only [windowedQuartic, hf, integral_const_mul, hrescaled]
  change A⁻¹ * (A ^ 4 * ∫ ξ, G ξ) = _
  rw [hscale, Complex.real_smul, mul_comm (3 : ℕ), pow_mul, Complex.ofReal_pow]
  change A⁻¹ * (A ^ 4 * ∫ ξ, G ξ) = A ^ 3 * ∫ ξ, G ξ
  calc
    _ = (A⁻¹ * (A * A ^ 3)) * (∫ ξ, G ξ) := by ring
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-- Compact-window localization of one tuple, with no resonant-cutoff identity as a hypothesis. -/
theorem modeTuple_tendsto (χ : SchwartzMap E ℂ) {σ : FourierTriple E → ℂ}
    (hσ : Continuous σ) (hgrowth : PolynomiallyBounded σ) (k : FourierTriple E) (k₄ : E) :
    Tendsto (fun R : ℝ ↦ windowedQuartic σ (modeWindow χ R k.1) (modeWindow χ R k.2.1)
      (modeWindow χ R k.2.2) (modeWindow χ R k₄) R) atTop
      (𝓝 (if tripleSum k + k₄ = 0 then σ k * (∫ x, χ x ^ 4) else 0)) := by
  have h := rescaledModeIntegral_tendsto (𝓕 χ : SchwartzMap E ℂ) hσ hgrowth k k₄
  rw [resonantCutoff_eq_integral_fourth] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (windowedQuartic_modeWindow_eq (⇑χ) σ k k₄ hR).symm

private theorem modeTuple_eventually_integrable (χ : SchwartzMap E ℂ) {σ : FourierTriple E → ℂ}
    (hσ : Continuous σ) (hgrowth : PolynomiallyBounded σ) (k : FourierTriple E) (k₄ : E) :
    ∀ᶠ R : ℝ in atTop, Integrable (fourierQuarticIntegrand σ (𝓕 (modeWindow χ R k.1))
      (𝓕 (modeWindow χ R k.2.1)) (𝓕 (modeWindow χ R k.2.2)) (𝓕 (modeWindow χ R k₄))) := by
  have h := (rescaledModeIntegral_tendsto_integrable (𝓕 χ : SchwartzMap E ℂ) hσ hgrowth k k₄).2
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with R hR hpos
  let G := modeKernel (𝓕 (⇑χ)) σ k k₄ R
  let A : ℂ := ↑(R ^ finrank ℝ E)
  have := fourierTriple_isAddHaarMeasure (E := E)
  have hG₁ : Integrable (fun η : FourierTriple E ↦ G (k + R⁻¹ • η)) := by
    refine hR.congr (ae_of_all _ fun η ↦ ?_)
    exact (modeKernel_rescale (𝓕 (⇑χ)) σ k k₄ hpos η).symm
  have hG₂ := (integrable_comp_smul_iff (volume : Measure (FourierTriple E))
    (fun η ↦ G (k + η)) (inv_ne_zero hpos.ne')).mp hG₁
  have hG : Integrable G := by simpa using hG₂.comp_add_left (-k)
  have hf : fourierQuarticIntegrand σ (𝓕 (modeWindow χ R k.1)) (𝓕 (modeWindow χ R k.2.1))
      (𝓕 (modeWindow χ R k.2.2)) (𝓕 (modeWindow χ R k₄)) = fun ξ ↦ A ^ 4 * G ξ := by
    funext ξ
    simp only [fourierQuarticIntegrand, fourier_modeWindow (⇑χ) hpos, G, modeKernel, A]
    ring
  rw [hf]
  exact hG.const_mul _

/-- The windowed trigonometric polynomial on the real horizontal space. -/
def finiteWindow {ι : Type*} (χ : E → ℂ) (s : Finset ι) (K : ι → E) (c : ι → ℂ)
    (R : ℝ) (x : E) : ℂ := ∑ j ∈ s, c j * modeWindow χ R (K j) x

private theorem fourier_finiteWindow {ι : Type*} (χ : SchwartzMap E ℂ) (s : Finset ι)
    (K : ι → E) (c : ι → ℂ) {R : ℝ} (hR : 0 < R) (ξ : E) :
    𝓕 (finiteWindow χ s K c R) ξ = ∑ j ∈ s, c j * 𝓕 (modeWindow χ R (K j)) ξ := by
  simp only [Real.fourier_eq', smul_eq_mul, finiteWindow, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · intro j _
    have hχ : Integrable (⇑χ) := χ.integrable
    refine ((hχ.comp_smul (inv_ne_zero hR.ne')).norm.const_mul ‖c j‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold modeWindow
      fun_prop
    · filter_upwards with x
      simp only [modeWindow, norm_mul, norm_positivePhase, Complex.norm_exp_ofReal_mul_I,
        one_mul, mul_one, le_refl]

/-- The ordered four-tuples of mode indices, retaining multiplicities of equal wave vectors. -/
def modeQuadruples {ι : Type*} (s : Finset ι) : Finset (ι × ι × ι × ι) :=
  s.product (s.product (s.product s))

/-- The first three wave vectors in an ordered mode tuple. -/
def tupleWaveVectors {ι : Type*} (K : ι → E) (u : ι × ι × ι × ι) : FourierTriple E :=
  (K u.1, K u.2.1, K u.2.2.1)

/-- The product of the four coefficients in an ordered mode tuple. -/
def tupleCoefficient {ι : Type*} (c : ι → ℂ) (u : ι × ι × ι × ι) : ℂ :=
  c u.1 * (c u.2.1 * (c u.2.2.1 * c u.2.2.2))

/-- The periodic symbol contraction obtained by enforcing the Fourier resonance equation. -/
def finiteResonantSum {ι : Type*} (σ : FourierTriple E → ℂ) (s : Finset ι)
    (K : ι → E) (c : ι → ℂ) : ℂ :=
  ∑ u ∈ modeQuadruples s, if tripleSum (tupleWaveVectors K u) + K u.2.2.2 = 0 then
    tupleCoefficient c u * σ (tupleWaveVectors K u) else 0

private def finiteQuarticTerm {ι : Type*} (σ : FourierTriple E → ℂ) (f : ι → E → ℂ)
    (u : ι × ι × ι × ι) : FourierTriple E → ℂ :=
  fourierQuarticIntegrand σ (f u.1) (f u.2.1) (f u.2.2.1) (f u.2.2.2)

private theorem fourierQuarticIntegrand_finsetSum {ι : Type*} (σ : FourierTriple E → ℂ)
    (s : Finset ι) (f : ι → E → ℂ) (c : ι → ℂ) (ξ : FourierTriple E) :
    fourierQuarticIntegrand σ (fun x ↦ ∑ j ∈ s, c j * f j x)
      (fun x ↦ ∑ j ∈ s, c j * f j x) (fun x ↦ ∑ j ∈ s, c j * f j x)
      (fun x ↦ ∑ j ∈ s, c j * f j x) ξ =
      ∑ u ∈ modeQuadruples s, tupleCoefficient c u * finiteQuarticTerm σ f u ξ := by
  let a (j : ι) := c j * f j ξ.1
  let b (j : ι) := c j * f j ξ.2.1
  let d (j : ι) := c j * f j ξ.2.2
  let e (j : ι) := c j * f j (-tripleSum ξ)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, σ ξ * (a i * (b j * d k)) * e l := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by
      simp only [finiteQuarticTerm, modeQuadruples, tupleCoefficient, fourierQuarticIntegrand,
        Finset.product_eq_sprod, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [a, b, d, e]
      ring

/-- Large-scale localization for a finite trigonometric polynomial, applied to a continuous
    power-growth symbol on the four-frequency resonance plane. -/
theorem finiteWindow_tendsto {ι : Type*} (χ : SchwartzMap E ℂ) {σ : FourierTriple E → ℂ}
    (hσ : Continuous σ) (hgrowth : PolynomiallyBounded σ) (s : Finset ι)
    (K : ι → E) (c : ι → ℂ) :
    Tendsto (fun R : ℝ ↦ windowedQuartic σ (finiteWindow χ s K c R) (finiteWindow χ s K c R)
      (finiteWindow χ s K c R) (finiteWindow χ s K c R) R) atTop
      (𝓝 ((∫ x, χ x ^ 4) * finiteResonantSum σ s K c)) := by
  have h := tendsto_finsetSum (modeQuadruples s) (fun u _ ↦
    (modeTuple_tendsto χ hσ hgrowth (tupleWaveVectors K u) (K u.2.2.2)).const_mul (tupleCoefficient c u))
  have hlimit : (∑ u ∈ modeQuadruples s, tupleCoefficient c u *
      (if tripleSum (tupleWaveVectors K u) + K u.2.2.2 = 0 then
        σ (tupleWaveVectors K u) * (∫ x, χ x ^ 4) else 0)) =
        (∫ x, χ x ^ 4) * finiteResonantSum σ s K c := by
    rw [finiteResonantSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  rw [hlimit] at h
  apply h.congr'
  have hint (u : ι × ι × ι × ι) : ∀ᶠ R : ℝ in atTop,
      Integrable (finiteQuarticTerm σ (fun j ↦ 𝓕 (modeWindow χ R (K j))) u) :=
    modeTuple_eventually_integrable χ hσ hgrowth (tupleWaveVectors K u) (K u.2.2.2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), (eventually_all_finset (modeQuadruples s)).mpr
      (fun u _ ↦ hint u)] with R hR hI
  have htransform : 𝓕 (finiteWindow (⇑χ) s K c R) =
      fun x ↦ ∑ j ∈ s, c j * 𝓕 (modeWindow (⇑χ) R (K j)) x :=
    funext (fourier_finiteWindow χ s K c hR)
  simp only [windowedQuartic, tupleWaveVectors, htransform, fourierQuarticIntegrand_finsetSum]
  rw [integral_finsetSum _ (fun u hu ↦ (hI u hu).const_mul (tupleCoefficient c u)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_const_mul]
  unfold finiteQuarticTerm
  ring

/-- A smooth compact cutoff can be used directly as a Schwartz window. -/
theorem compactWindow_tendsto {ι : Type*} {χ : E → ℂ} (hcompact : HasCompactSupport χ)
    (hsmooth : ContDiff ℝ ∞ χ) {σ : FourierTriple E → ℂ} (hσ : Continuous σ)
    (hgrowth : PolynomiallyBounded σ) (s : Finset ι) (K : ι → E) (c : ι → ℂ) :
    Tendsto (fun R : ℝ ↦ windowedQuartic σ (finiteWindow χ s K c R) (finiteWindow χ s K c R)
      (finiteWindow χ s K c R) (finiteWindow χ s K c R) R) atTop
      (𝓝 ((∫ x, χ x ^ 4) * finiteResonantSum σ s K c)) :=
  finiteWindow_tendsto (hcompact.toSchwartzMap hsmooth) hσ hgrowth s K c

/-- The cutoff factor is strictly positive for a real continuous compact window
    that is nonzero at the origin. -/
theorem cutoffIntegral_fourth_pos {χ : E → ℝ} (hcompact : HasCompactSupport χ)
    (hcontinuous : Continuous χ) (hzero : χ 0 ≠ 0) : 0 < ∫ x, χ x ^ 4 := by
  have hcompact' : HasCompactSupport (fun x ↦ χ x ^ 4) := by
    rw [hasCompactSupport_def, Function.support_pow _ (by decide : 4 ≠ 0)]
    exact hcompact
  exact (hcontinuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_ne_zero hcompact'
    (fun x ↦ by
      change 0 ≤ χ x ^ 4
      calc
        0 ≤ (χ x ^ 2) ^ 2 := sq_nonneg _
        _ = χ x ^ 4 := by ring) (pow_ne_zero _ hzero)

/-- A real, even, smooth compact window that equals one in a neighborhood of the origin. -/
theorem exists_evenCompactWindow : ∃ χ : E → ℝ, HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
    Function.Even χ ∧ χ =ᶠ[𝓝 (0 : E)] 1 := by
  let bump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨bump, bump.hasCompactSupport, bump.contDiff, bump.neg, bump.eventuallyEq_one⟩

/-- Continuous and compactly supported windows retain compact support under dilation and multiplication
    by the trigonometric polynomial. -/
theorem finiteWindow_hasCompactSupport {ι : Type*} {χ : E → ℂ} (hcompact : HasCompactSupport χ)
    (s : Finset ι) (K : ι → E) (c : ι → ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (finiteWindow χ s K c R) := by
  have hscaled : HasCompactSupport (fun x ↦ χ (R⁻¹ • x)) :=
    hcompact.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR)))
  have hfactor : finiteWindow χ s K c R =
      (fun x ↦ χ (R⁻¹ • x)) * (fun x ↦ ∑ j ∈ s, c j * positivePhase x (K j)) := by
    funext x
    simp only [finiteWindow, modeWindow, Pi.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor]
  exact hscaled.mul_right

end WolffQuartic
