import WolffQuartic.Localization
import WolffQuartic.Parity
import WolffQuartic.Symbol
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace

open Filter MeasureTheory Module Set
open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace Topology

set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

noncomputable section

namespace WolffQuartic.PhysicalVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Convolution at a fixed total frequency, with a possibly nonseparable symbol. -/
def pairSpectrum (K : E × E → ℂ) (p : E) : ℂ := ∫ i : E, K (i, p - i)

/-- A bilinear Fourier field in physical space. -/
def pairField (K : E × E → ℂ) (x : E) : ℂ :=
  ∫ z : E × E, positivePhase x (z.1 + z.2) * K z

private theorem phase_continuous (x : E) : Continuous (positivePhase x : E → ℂ) := by
  unfold positivePhase
  fun_prop

private theorem integrable_phase_mul {g : E → ℂ} (hg : Integrable g) (x : E) :
    Integrable (fun k => positivePhase x k * g k) := by
  exact hg.norm.mono' ((phase_continuous x).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun k => by simp)

private theorem fourierInv_eq_phase_integral (g : E → ℂ) (x : E) :
    𝓕⁻ g x = ∫ k, positivePhase x k * g k := by
  simp [Real.fourierInv_eq', positivePhase, real_inner_comm x, smul_eq_mul]

private theorem measurePreserving_pairShear : MeasurePreserving
    (fun z : E × E => (z.2, z.1 - z.2)) volume volume := by
  change MeasurePreserving _ ((volume : Measure E).prod volume) ((volume : Measure E).prod volume)
  exact measurePreserving_prod_sub_swap _ _

private def pairShear : E × E ≃ᵐ E × E :=
  { toFun := fun z => (z.2, z.1 - z.2)
    invFun := fun z => (z.2 + z.1, z.1)
    left_inv := fun z => Prod.ext (sub_add_cancel z.1 z.2) rfl
    right_inv := fun z => Prod.ext rfl (add_sub_cancel_right z.2 z.1)
    measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
    measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_fst }

theorem pairSpectrum_integrable {K : E × E → ℂ} (hK : Integrable K) :
    Integrable (pairSpectrum K) := by
  have h := (measurePreserving_pairShear (E := E)).integrable_comp_of_integrable hK
  change Integrable (Function.uncurry (fun p i : E => K (i, p - i)))
    ((volume : Measure E).prod volume) at h
  exact h.integral_prod_left

/-- The physical bilinear field is the inverse transform of its convolution
in the total-frequency variable. -/
theorem pairField_eq_fourierInv_pairSpectrum {K : E × E → ℂ} (hK : Integrable K) :
    pairField K = 𝓕⁻ (pairSpectrum K) := by
  funext x
  rw [fourierInv_eq_phase_integral, pairField]
  let F : E × E → ℂ := fun z => positivePhase x (z.1 + z.2) * K z
  have hF : Integrable F := hK.norm.mono'
    (((phase_continuous x).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
      hK.aestronglyMeasurable) (ae_of_all _ fun z => by simp [F])
  have hshear := (measurePreserving_pairShear (E := E)).integrable_comp_of_integrable hF
  have hpt (z : E × E) : (F ∘ fun w : E × E => (w.2, w.1 - w.2)) z =
      positivePhase x z.1 * K (z.2, z.1 - z.2) := by
    have harg : z.2 + (z.1 - z.2) = z.1 := by abel
    dsimp [F]; rw [harg]
  calc
    _ = ∫ z : E × E, F ((fun w : E × E => (w.2, w.1 - w.2)) z) :=
      ((measurePreserving_pairShear (E := E)).integral_comp
        (pairShear (E := E)).measurableEmbedding F).symm
    _ = _ := by
      change (∫ z, (F ∘ fun w : E × E => (w.2, w.1 - w.2)) z
        ∂(volume : Measure E).prod volume) = _
      rw [integral_prod _ hshear]
      simp only [hpt, integral_const_mul, pairSpectrum]

/-- For a separable kernel, the physical bilinear field is the pointwise
product of the independently reconstructed factors. -/
theorem pairField_separable (g h : E → ℂ) (x : E) :
    pairField (fun z => g z.1 * h z.2) x = 𝓕⁻ g x * 𝓕⁻ h x := by
  simp only [pairField, fourierInv_eq_phase_integral]
  calc
    _ = ∫ z : E × E, (positivePhase x z.1 * g z.1) * (positivePhase x z.2 * h z.2) := by
      congr 1
      funext z
      rw [positivePhase_add]
      ring
    _ = _ := by
      let μ : Measure E := volume
      change (∫ z : E × E, (positivePhase x z.1 * g z.1) * (positivePhase x z.2 * h z.2)
        ∂μ.prod μ) = _
      exact integral_prod_mul (μ := μ) (ν := μ)
        (fun i : E => positivePhase x i * g i) (fun j : E => positivePhase x j * h j)

/-- A multiplier at the sum of the two frequencies acts on the Fourier
transform of the whole quadratic field. -/
theorem pairField_totalMultiplier {K : E × E → ℂ} (q : E → ℂ)
    (h : Integrable (fun z : E × E => q (z.1 + z.2) * K z)) :
    pairField (fun z => q (z.1 + z.2) * K z) =
      𝓕⁻ (fun p => q p * pairSpectrum K p) := by
  rw [pairField_eq_fourierInv_pairSpectrum h]
  congr 1
  funext p
  simp only [pairSpectrum]
  have he (i : E) : i + (p - i) = p := by abel
  simp only [he, integral_const_mul]

theorem continuous_pairSpectrum_separable (g h : E → ℂ) (hg : Integrable g) (hh : Continuous h)
    {C : ℝ} (hC : ∀ z, ‖h z‖ ≤ C) :
    Continuous (pairSpectrum (fun z : E × E => g z.1 * h z.2)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ : E => ‖g ξ‖ * C)
    (Eventually.of_forall fun q => hg.aestronglyMeasurable.mul
      (hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_of_all _ fun i => ?_) (hg.norm.mul_const C) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (q - i)) (norm_nonneg _)
  · filter_upwards with i
    exact (continuous_const.mul (hh.comp (continuous_id.sub continuous_const))).continuousAt

/-- Fourier inversion for a quadratic convolution is valid when both its
frequency kernel and physical product are integrable. -/
theorem fourier_pairField_eq_pairSpectrum {K : E × E → ℂ}
    (hK : Integrable K) (hc : Continuous (pairSpectrum K)) (hp : Integrable (pairField K)) :
    𝓕 (pairField K) = pairSpectrum K := by
  have hEq := pairField_eq_fourierInv_pairSpectrum hK
  have hInv : Integrable (𝓕⁻ (pairSpectrum K)) := by rw [← hEq]; exact hp
  have hFwd : Integrable (𝓕 (pairSpectrum K)) := by
    have hi := (Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable hInv
    have hneg : (𝓕⁻ (pairSpectrum K)) ∘ (fun x : E => -x) = 𝓕 (pairSpectrum K) := by
      funext x
      simp [Real.fourierInv_eq_fourier_neg]
    rwa [hneg] at hi
  rw [hEq]
  exact hc.fourier_fourierInv_eq (pairSpectrum_integrable hK) hFwd

/-- The physical pairing of two quadratic fields is a single-frequency
pairing of their convolution spectra, with the second frequency reflected. -/
theorem integral_pairField_mul {K L : E × E → ℂ}
    (hK : Integrable K) (hL : Integrable L) (hLcont : Continuous (pairSpectrum L))
    (hLphys : Integrable (pairField L)) :
    (∫ x : E, pairField K x * pairField L x) =
      ∫ p : E, pairSpectrum K p * pairSpectrum L (-p) := by
  let G : E → ℂ := pairSpectrum K
  let V : E → ℂ := pairField L
  have hG : Integrable G := pairSpectrum_integrable hK
  have hV : Integrable V := hLphys
  have hforward : 𝓕 V = pairSpectrum L := fourier_pairField_eq_pairSpectrum hL hLcont hLphys
  have hinner : Continuous (fun z : E × E => (-innerₗ E) z.1 z.2) := by
    change Continuous (fun z : E × E => -inner ℝ z.1 z.2)
    exact continuous_inner.neg
  have hpair := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) (f := G) (g := V)
    (L := -innerₗ E) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hinner hG hV
  have hflip (p : E) : VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerₗ E).flip V p = 𝓕 V (-p) := by
    rw [Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with x
    change Real.fourierChar (-(-inner ℝ p x)) • V x = _
    simp [real_inner_comm p x]
  calc
    _ = ∫ x : E, (𝓕⁻ G x) * V x := by rw [pairField_eq_fourierInv_pairSpectrum hK]
    _ = ∫ p : E, G p * (𝓕 V) (-p) := by
      simp only [hflip, ContinuousLinearMap.mul_apply'] at hpair
      exact hpair
    _ = _ := by rw [hforward]

private def tripleShear : FourierTriple E ≃ᵐ FourierTriple E :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((pairShear.prodCongr (MeasurableEquiv.refl E)).trans MeasurableEquiv.prodAssoc)

private theorem measurePreserving_tripleShear :
    MeasurePreserving (tripleShear (E := E)) volume volume := by
  let μ : Measure E := volume
  have hAssoc := measurePreserving_prodAssoc μ μ μ
  have hPair : MeasurePreserving (pairShear (E := E)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_pairShear
  exact hAssoc.comp ((hPair.prod (MeasurePreserving.id μ)).comp
    (hAssoc.symm MeasurableEquiv.prodAssoc))

/-- A convolution pairing, expanded in the three independent variables of the
resonance plane. -/
def resonancePair (K L : E × E → ℂ) (z : FourierTriple E) : ℂ :=
  K (z.1, z.2.1) * L (z.2.2, -tripleSum z)

theorem integral_pairSpectrum_mul {K L : E × E → ℂ} (h : Integrable (resonancePair K L)) :
    (∫ p : E, pairSpectrum K p * pairSpectrum L (-p)) = ∫ z, resonancePair K L z := by
  let G := resonancePair K L ∘ tripleShear
  have hg : Integrable G := measurePreserving_tripleShear.integrable_comp_of_integrable h
  have hpt (p i k : E) : G (p, i, k) = K (i, p - i) * L (k, -p - k) := by
    have harg : -(i + (p - i) + k) = -p - k := by abel
    change K (i, p - i) * L (k, -(i + (p - i) + k)) = _
    rw [harg]
  calc
    _ = ∫ p : E, ∫ w : E × E, G (p, w) := by
      refine integral_congr_ae ?_
      filter_upwards [hg.prod_right_ae] with p hp
      change _ = ∫ w : E × E, G (p,w) ∂(volume : Measure E).prod volume
      rw [integral_prod _ hp]
      simp only [hpt, integral_const_mul, ← integral_mul_const, pairSpectrum]
    _ = ∫ z : FourierTriple E, G z := (integral_prod G hg).symm
    _ = _ := measurePreserving_tripleShear.integral_comp' (resonancePair K L)

/-- Analytic Fourier identity for the physical product of two bilinear fields.
The hypothesis on the second field ensures absolute convergence of the physical
pairing. The left first field needs only an integrable frequency kernel. -/
theorem integral_pairField_mul_eq_resonance {K L : E × E → ℂ}
    (hK : Integrable K) (hL : Integrable L) (hLcont : Continuous (pairSpectrum L))
    (hLphys : Integrable (pairField L)) (hKL : Integrable (resonancePair K L)) :
    (∫ x : E, pairField K x * pairField L x) = ∫ z, resonancePair K L z :=
  (integral_pairField_mul hK hL hLcont hLphys).trans (integral_pairSpectrum_mul hKL)

private theorem continuous_inverseFourier {g : E → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  simp only [funext (fourierInv_eq_phase_integral g)]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun k : E => ‖g k‖)
    (Eventually.of_forall fun y => (integrable_phase_mul hg y).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun k => by simp)
    hg.norm ?_
  filter_upwards with k
  have hc : Continuous (fun y : E => positivePhase y k * g k) := by
    simp only [positivePhase_comm (k := k)]
    exact (phase_continuous k).mul continuous_const
  exact hc.continuousAt

private theorem integral_inverseFourier_mul_comm {g u : E → ℂ}
    (hg : Integrable g) (hu : Integrable u) :
    (∫ x : E, 𝓕⁻ g x * u x) = ∫ y : E, g y * 𝓕⁻ u y := by
  have hinner : Continuous (fun z : E × E => (-innerₗ E) z.1 z.2) := by
    change Continuous (fun z : E × E => -inner ℝ z.1 z.2)
    exact continuous_inner.neg
  have hpair := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) (f := g) (g := u)
    (L := -innerₗ E) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hinner hg hu
  have hflip (p : E) : VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerₗ E).flip u p = 𝓕⁻ u p := by
    rw [Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards with x
    change Real.fourierChar (-(-inner ℝ p x)) • u x = _
    simp [real_inner_comm p x]
  simp only [hflip, ContinuousLinearMap.mul_apply'] at hpair
  exact hpair

/-- The classical inverse Fourier integral of an `L¹ ∩ L²` input belongs to
`L²`, including when the input has a nondifferentiable multiplier at zero. -/
theorem memLp_two_inverseFourier {g : E → ℂ} (hg : Integrable g)
    (hg₂ : MemLp g 2 volume) : MemLp (𝓕⁻ g) 2 volume := by
  let q : Lp ℂ 2 (volume : Measure E) := hg₂.toLp g
  let Q : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ q
  have hQ : MemLp (⇑Q) 2 volume := Lp.memLp Q
  have hEq : (𝓕⁻ g) =ᵐ[volume] ⇑Q := by
    refine ae_eq_of_integral_contDiff_smul_eq (continuous_inverseFourier hg).locallyIntegrable
      (hQ.locallyIntegrable (by norm_num)) ?_
    intro v hv hb
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ v) := hb.comp_left rfl
    have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ v) := by fun_prop
    let φ : SchwartzMap E ℂ := hc.toSchwartzMap hd
    have hφ (x : E) : φ x = (v x : ℂ) := rfl
    have hdist := congrArg (fun k : TemperedDistribution E ℂ => k φ)
      (Lp.fourierInv_toTemperedDistribution_eq q)
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hdist
    have hp : (∫ y : E, g y * (𝓕⁻ (⇑φ)) y) = ∫ y : E, (𝓕⁻ φ) y • q y := by
      apply integral_congr_ae
      filter_upwards [hg₂.coeFn_toLp] with y hy
      rw [SchwartzMap.fourierInv_coe, hy, smul_eq_mul, mul_comm]
    have hr (x : E) : v x • (𝓕⁻ g x) = 𝓕⁻ g x * φ x := by
      simp [hφ, Complex.real_smul, mul_comm]
    have hs (x : E) : v x • Q x = φ x • Q x := by simp [hφ, Complex.real_smul]
    simp_rw [hr, hs]
    exact (integral_inverseFourier_mul_comm hg φ.integrable).trans (hp.trans hdist)
  exact (memLp_congr_ae hEq).2 hQ

private theorem continuous_pairField {K : E × E → ℂ} (hK : Integrable K) :
    Continuous (pairField K) := by
  rw [pairField_eq_fourierInv_pairSpectrum hK]
  exact continuous_inverseFourier (pairSpectrum_integrable hK)

private theorem norm_pairField_le (K : E × E → ℂ) (x : E) :
    ‖pairField K x‖ ≤ ∫ z, ‖K z‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

private theorem integrable_pairField_mul {K L : E × E → ℂ}
    (hK : Integrable K) (hL : Integrable (pairField L)) :
    Integrable (fun x => pairField K x * pairField L x) :=
  hL.bdd_mul (continuous_pairField hK).aestronglyMeasurable
    (ae_of_all _ (norm_pairField_le K))

/-- Quadratic symbol evaluated on the two independent frequencies of a pair. -/
def profileKernel (s : E → E → ℝ) (F : E → ℂ) (z : E × E) : ℂ :=
  (s z.1 z.2 : ℂ) * (F z.1 * F z.2)

private def weight (x : E) : ℝ := 1 + ‖x‖ + ‖x‖^2

private theorem weight_nonneg (x : E) : 0 ≤ weight x := by unfold weight; positivity

private theorem aSymbol_weight (i j : E) : |aSymbol i j| ≤ 3 * weight i * weight j := by
  rw [aSymbol, abs_of_nonneg (by positivity)]
  unfold weight
  nlinarith [norm_nonneg i, norm_nonneg j]

private theorem sSymbol_weight (i j : E) : |sSymbol i j| ≤ 3 * weight i * weight j := by
  rw [sSymbol, abs_neg]
  refine (abs_real_inner_le_norm i j).trans ?_
  unfold weight
  nlinarith [norm_nonneg i, norm_nonneg j]

private theorem tSymbol_weight (i j : E) : |tSymbol i j| ≤ 3 * weight i * weight j := by
  have h := mul_le_mul_of_nonneg_right (norm_add_le i j) (norm_nonneg j)
  refine (abs_sub (‖i+j‖*‖j‖) (‖j‖^2)).trans ?_
  rw [abs_of_nonneg (show 0 ≤ ‖i+j‖*‖j‖ by positivity), abs_of_nonneg (sq_nonneg ‖j‖)]
  unfold weight
  nlinarith [norm_nonneg i, norm_nonneg j]

private theorem weight_integrable (F : SchwartzMap E ℂ) :
    Integrable (fun x => weight x * ‖F x‖) := by
  have he : (fun x => weight x * ‖F x‖) =
      ((fun x : E => ‖F x‖) + (fun x => ‖x‖ ^ 1 * ‖F x‖)) + (fun x => ‖x‖ ^ 2 * ‖F x‖) := by
    funext x
    simp [weight, add_mul]
  rw [he]
  exact (F.integrable.norm.add (F.integrable_pow_mul volume 1)).add
    (F.integrable_pow_mul volume 2)

private theorem weight_bounded (F : SchwartzMap E ℂ) (x : E) :
    weight x * ‖F x‖ ≤ SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 1 0 F +
      SchwartzMap.seminorm ℝ 2 0 F := by
  simp only [weight, add_mul, one_mul]
  exact add_le_add (add_le_add (F.norm_le_seminorm ℝ x)
    (by simpa only [pow_one] using F.norm_pow_mul_le_seminorm ℝ 1 x))
    (F.norm_pow_mul_le_seminorm ℝ 2 x)

private theorem profileKernel_bound {s : E → E → ℝ}
    (hs : ∀ i j, |s i j| ≤ 3 * weight i * weight j) (F : E → ℂ) (z : E × E) :
    ‖profileKernel s F z‖ ≤ 3 * ((weight z.1 * ‖F z.1‖) * (weight z.2 * ‖F z.2‖)) := by
  rw [profileKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
  refine (mul_le_mul_of_nonneg_right (hs z.1 z.2) (by positivity)).trans_eq ?_
  ring

private theorem integrable_profileKernel {s : E → E → ℝ}
    (hs : ∀ i j, |s i j| ≤ 3 * weight i * weight j)
    (hsc : Continuous (fun z : E × E => s z.1 z.2)) (F : SchwartzMap E ℂ) :
    Integrable (profileKernel s (⇑F)) := by
  have hW := weight_integrable F
  refine ((hW.mul_prod hW).const_mul 3).mono' ?_ (ae_of_all _ (profileKernel_bound hs (⇑F)))
  exact ((Complex.continuous_ofReal.comp hsc).mul
    ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))).aestronglyMeasurable

private theorem integrable_resonancePair_profileKernel {s t : E → E → ℝ}
    (hs : ∀ i j, |s i j| ≤ 3 * weight i * weight j)
    (ht : ∀ i j, |t i j| ≤ 3 * weight i * weight j)
    (hsc : Continuous (fun z : E × E => s z.1 z.2))
    (htc : Continuous (fun z : E × E => t z.1 z.2)) (F : SchwartzMap E ℂ) :
    Integrable (resonancePair (profileKernel s (⇑F)) (profileKernel t (⇑F))) := by
  let C := SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 1 0 F +
    SchwartzMap.seminorm ℝ 2 0 F
  let W (x : E) := weight x * ‖F x‖
  have hW := weight_integrable F
  refine ((hW.mul_prod (hW.mul_prod hW)).const_mul (9 * C)).mono' ?_ (ae_of_all _ fun z => ?_)
  · have hp (u : E → E → ℝ) (hc : Continuous (fun z : E × E => u z.1 z.2)) :
        Continuous (profileKernel u (⇑F)) :=
      (Complex.continuous_ofReal.comp hc).mul
        ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
    unfold resonancePair
    fun_prop
  · change _ ≤ (9 * C) * (W z.1 * (W z.2.1 * W z.2.2))
    rw [resonancePair, norm_mul]
    calc
      _ ≤ (3 * (W z.1 * W z.2.1)) * (3 * (W z.2.2 * W (-tripleSum z))) := by
        exact mul_le_mul (profileKernel_bound hs (⇑F) _) (profileKernel_bound ht (⇑F) _)
          (norm_nonneg _) (by dsimp [W]; unfold weight; positivity)
      _ ≤ (3 * (W z.1 * W z.2.1)) * (3 * (W z.2.2 * C)) := by
        have h₀ (x : E) : 0 ≤ W x := mul_nonneg (weight_nonneg x) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weight_bounded F _) (h₀ _)) (by norm_num))
          (mul_nonneg (by norm_num) (mul_nonneg (h₀ _) (h₀ _)))
      _ = _ := by ring

private theorem continuous_pairSpectrum_profileKernel {s : E → E → ℝ}
    (hs : ∀ i j, |s i j| ≤ 3 * weight i * weight j)
    (hsc : Continuous (fun z : E × E => s z.1 z.2)) (F : SchwartzMap E ℂ) :
    Continuous (pairSpectrum (profileKernel s (⇑F))) := by
  let C := SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 1 0 F +
    SchwartzMap.seminorm ℝ 2 0 F
  let W (x : E) := weight x * ‖F x‖
  have hc : Continuous (profileKernel s (⇑F)) :=
    (Complex.continuous_ofReal.comp hsc).mul
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
  let K (p i : E) := profileKernel s (⇑F) (i, p - i)
  have hb (q i : E) : ‖K q i‖ ≤ (3 * C) * W i := by
    calc
      ‖K q i‖ ≤ 3 * (W i * W (q - i)) := profileKernel_bound hs (⇑F) (i, q - i)
      _ ≤ 3 * (W i * C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_bounded F (q-i)) (mul_nonneg (weight_nonneg i) (norm_nonneg _)))
        (by norm_num)
      _ = _ := by ring
  have hmeas (q : E) : AEStronglyMeasurable (K q) (volume : Measure E) := by
    exact (hc.comp (show Continuous (fun i : E => (i, q - i)) from by fun_prop)).aestronglyMeasurable
  have hcontinuous (i : E) : Continuous (fun q => K q i) :=
    hc.comp (show Continuous (fun q : E => (i, q - i)) from by fun_prop)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  change Tendsto (fun q => ∫ i, K q i) (𝓝 p) (𝓝 (∫ i, K p i))
  exact tendsto_integral_filter_of_dominated_convergence (fun ξ : E => (3 * C) * W ξ)
    (Eventually.of_forall hmeas) (Eventually.of_forall fun q => ae_of_all _ (hb q))
    ((weight_integrable F).const_mul (3 * C)) (ae_of_all _ fun i => (hcontinuous i).continuousAt)

/-- Reduced physical quartic density from LVV (6–4), divided by `4!`. -/
def reducedDensity (A S T : E → ℂ) (x : E) : ℂ :=
  T x * (S x - A x) / 2 + S x ^ 2 / 4 + A x ^ 2 / 12

set_option maxHeartbeats 800000 in
/-- The actual integral of the products of the quadratic fields equals the
quartic Fourier resonance integral. No evaluation at nonzero frequencies is
required for either individual or paired variables. -/
theorem reducedDensity_integral_eq_quarticSymbol (F : E → ℂ)
    (hA : Integrable (profileKernel aSymbol F))
    (hS : Integrable (profileKernel sSymbol F))
    (hT : Integrable (profileKernel tSymbol F))
    (hcA : Continuous (pairSpectrum (profileKernel aSymbol F)))
    (hcS : Continuous (pairSpectrum (profileKernel sSymbol F)))
    (hpA : Integrable (pairField (profileKernel aSymbol F)))
    (hpS : Integrable (pairField (profileKernel sSymbol F)))
    (hTS : Integrable (resonancePair (profileKernel tSymbol F) (profileKernel sSymbol F)))
    (hTA : Integrable (resonancePair (profileKernel tSymbol F) (profileKernel aSymbol F)))
    (hSS : Integrable (resonancePair (profileKernel sSymbol F) (profileKernel sSymbol F)))
    (hAA : Integrable (resonancePair (profileKernel aSymbol F) (profileKernel aSymbol F))) :
    (∫ x, reducedDensity (pairField (profileKernel aSymbol F))
      (pairField (profileKernel sSymbol F)) (pairField (profileKernel tSymbol F)) x) =
    ∫ z, fourierQuarticIntegrand quarticSymbol F F F F z := by
  let Kₐ := profileKernel aSymbol F
  let Kₛ := profileKernel sSymbol F
  let Kₜ := profileKernel tSymbol F
  let TS : E → ℂ := fun x => pairField Kₜ x * pairField Kₛ x
  let TA : E → ℂ := fun x => pairField Kₜ x * pairField Kₐ x
  let SS : E → ℂ := fun x => pairField Kₛ x * pairField Kₛ x
  let AA : E → ℂ := fun x => pairField Kₐ x * pairField Kₐ x
  have h1 : Integrable TS := integrable_pairField_mul hT hpS
  have h2 : Integrable TA := integrable_pairField_mul hT hpA
  have h3 : Integrable SS := integrable_pairField_mul hS hpS
  have h4 : Integrable AA := integrable_pairField_mul hA hpA
  have hdiff : Integrable (fun x => (TS x - TA x) / 2) := (h1.sub h2).div_const 2
  have hquad : Integrable (fun x => SS x / 4) := h3.div_const 4
  have haquad : Integrable (fun x => AA x / 12) := h4.div_const 12
  have splitPhysical : (fun x => reducedDensity (pairField Kₐ) (pairField Kₛ) (pairField Kₜ) x) =
      fun x => (TS x - TA x) / 2 + SS x / 4 + AA x / 12 := by
    funext x
    simp only [reducedDensity, TS, TA, SS, AA]
    ring
  have splitFourier : fourierQuarticIntegrand quarticSymbol F F F F =
      fun z => (resonancePair Kₜ Kₛ z - resonancePair Kₜ Kₐ z) / 2 +
        resonancePair Kₛ Kₛ z / 4 + resonancePair Kₐ Kₐ z / 12 := by
    funext z
    simp only [fourierQuarticIntegrand, quarticSymbol, tripleSum, resonancePair,
      Kₜ, Kₛ, Kₐ, profileKernel, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  change (∫ x, reducedDensity (pairField Kₐ) (pairField Kₛ) (pairField Kₜ) x) = _
  have hphysicalSplit := integral_add (hdiff.add hquad) haquad
  have hfrequencySplit := integral_add
    (((hTS.sub hTA).div_const 2).add (hSS.div_const 4)) (hAA.div_const 12)
  have hfrequencySplit' := integral_add ((hTS.sub hTA).div_const 2) (hSS.div_const 4)
  simp only [Pi.add_apply, Pi.sub_apply] at hphysicalSplit hfrequencySplit hfrequencySplit'
  rw [splitPhysical, splitFourier, hphysicalSplit, integral_add hdiff hquad,
    hfrequencySplit, hfrequencySplit']
  simp only [integral_div, integral_sub h1 h2, integral_sub hTS hTA]
  change ((∫ x, TS x) - (∫ x, TA x)) / 2 + (∫ x, SS x) / 4 + (∫ x, AA x) / 12 = _
  rw [show (∫ x, TS x) = _ from integral_pairField_mul_eq_resonance hT hS hcS hpS hTS,
    show (∫ x, TA x) = _ from integral_pairField_mul_eq_resonance hT hA hcA hpA hTA,
    show (∫ x, SS x) = _ from integral_pairField_mul_eq_resonance hS hS hcS hpS hSS,
    show (∫ x, AA x) = _ from integral_pairField_mul_eq_resonance hA hA hcA hpA hAA]

/-- The first-order multiplier without the factor `2π` from the Fourier convention. -/
def lambdaSpectrum (F : E → ℂ) (ξ : E) : ℂ := (‖ξ‖ : ℂ) * F ξ

private theorem integrable_lambdaSpectrum (F : SchwartzMap E ℂ) :
    Integrable (lambdaSpectrum (⇑F)) := by
  refine (F.integrable_pow_mul volume 1).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (show Continuous (lambdaSpectrum (⇑F)) from by unfold lambdaSpectrum; fun_prop).aestronglyMeasurable
  · simp [lambdaSpectrum]

private theorem integrable_square_inverseFourier {g : E → ℂ} (hg : Integrable g)
    {C : ℝ} (hC : ∀ ξ, ‖g ξ‖ ≤ C) : Integrable (fun x => (𝓕⁻ g x)^2) := by
  have hnorm : Integrable (fun ξ => ‖g ξ‖ ^ 2) := by
    simpa only [pow_two] using hg.norm.bdd_mul (c := C) hg.norm.aestronglyMeasurable
      (ae_of_all _ fun ξ => by simpa using hC ξ)
  have h₂ : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hnorm
  have hp := memLp_two_inverseFourier hg h₂
  exact (hp.integrable_norm_pow (p := 2) (by decide)).mono'
    ((continuous_inverseFourier hg).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by simp [norm_pow])

theorem pairField_aSymbol_eq_square (F : E → ℂ) (x : E) :
    pairField (profileKernel aSymbol F) x = (𝓕⁻ (lambdaSpectrum F) x)^2 := by
  have h : profileKernel aSymbol F =
      fun z : E × E => lambdaSpectrum F z.1 * lambdaSpectrum F z.2 := by
    funext z
    simp only [profileKernel, aSymbol, lambdaSpectrum, Complex.ofReal_mul]
    ring
  rw [h, pairField_separable, pow_two]

theorem integrable_pairField_aSymbol (F : SchwartzMap E ℂ) :
    Integrable (pairField (profileKernel aSymbol (⇑F))) := by
  simp_rw [funext (pairField_aSymbol_eq_square (⇑F))]
  refine integrable_square_inverseFourier (integrable_lambdaSpectrum F)
    (C := SchwartzMap.seminorm ℝ 1 0 F) fun ξ => ?_
  simpa [lambdaSpectrum] using F.norm_pow_mul_le_seminorm ℝ 1 ξ

/-- The horizontal Laplacian symbol without the factor `(2π)^2`. -/
def laplaceSpectrum (F : E → ℂ) (ξ : E) : ℂ := -((‖ξ‖ : ℂ)^2) * F ξ

private theorem integrable_laplaceSpectrum (F : SchwartzMap E ℂ) :
    Integrable (laplaceSpectrum (⇑F)) := by
  refine (F.integrable_pow_mul volume 2).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (show Continuous (laplaceSpectrum (⇑F)) from by unfold laplaceSpectrum; fun_prop).aestronglyMeasurable
  · simp [laplaceSpectrum, norm_pow]

private theorem pairField_add {K L : E × E → ℂ} (hK : Integrable K) (hL : Integrable L)
    (x : E) : pairField (fun z => K z + L z) x = pairField K x + pairField L x := by
  have hh (M : E × E → ℂ) (hM : Integrable M) :
      Integrable (fun z : E × E => positivePhase x (z.1 + z.2) * M z) := by
    refine hM.norm.mono' ?_ (ae_of_all _ fun z => by simp)
    exact ((phase_continuous x).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul
      hM.aestronglyMeasurable
  simp only [pairField, mul_add, integral_add (hh K hK) (hh L hL)]

private theorem integrable_weighted_lambdaSpectrum (F : SchwartzMap E ℂ) :
    Integrable (fun z : E × E => (‖z.1 + z.2‖ : ℂ) * (F z.1 * lambdaSpectrum (⇑F) z.2)) := by
  let w (n : ℕ) (y : E) := ‖y‖ ^ n * ‖F y‖
  have hw (n : ℕ) : Integrable (w n) := F.integrable_pow_mul volume n
  have h1 := (hw 1).mul_prod (hw 1)
  have h2 := (hw 0).mul_prod (hw 2)
  refine (h1.add h2).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (show Continuous (fun z : E × E =>
        (‖z.1 + z.2‖ : ℂ) * (F z.1 * lambdaSpectrum (⇑F) z.2)) from by
        unfold lambdaSpectrum; fun_prop).aestronglyMeasurable
  · change _ ≤ w 1 z.1 * w 1 z.2 + w 0 z.1 * w 2 z.2
    simp only [lambdaSpectrum, norm_mul, Complex.norm_real, norm_norm]
    calc
      _ ≤ (‖z.1‖ + ‖z.2‖) * (‖F z.1‖ * (‖z.2‖ * ‖F z.2‖)) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ = _ := by dsimp [w]; ring

/-- The `T` field is the normalized first-order multiplier applied to the
pointwise product `f Λf`, together with `f Δf`. -/
theorem pairField_tSymbol_eq (f : SchwartzMap E ℂ) (x : E) :
    pairField (profileKernel tSymbol (𝓕 (⇑f))) x =
      (𝓕⁻ (lambdaSpectrum (𝓕 (fun y => f y * (𝓕⁻ (lambdaSpectrum (𝓕 (⇑f)))) y)))) x +
        f x * (𝓕⁻ (laplaceSpectrum (𝓕 (⇑f)))) x := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let g : E → ℂ := lambdaSpectrum (⇑F)
  let q : E → ℂ := fun p => (‖p‖ : ℂ)
  let K : E × E → ℂ := fun z => F z.1 * g z.2
  let H : E × E → ℂ := fun z => F z.1 * laplaceSpectrum (⇑F) z.2
  have hg : Integrable g := integrable_lambdaSpectrum F
  have hK : Integrable K := F.integrable.mul_prod hg
  have hH : Integrable H := F.integrable.mul_prod (integrable_laplaceSpectrum F)
  have hF : 𝓕⁻ (⇑F) = ⇑f := by
    rw [← SchwartzMap.fourierInv_coe, show 𝓕⁻ F = f from FourierTransform.fourierInv_fourier_eq f]
  have hc : Continuous (pairSpectrum K) := by
    refine continuous_pairSpectrum_separable (⇑F) g F.integrable ?_ (C := SchwartzMap.seminorm ℝ 1 0 F) ?_
    · unfold g lambdaSpectrum; fun_prop
    · intro y
      simpa [g, lambdaSpectrum, norm_mul, Real.norm_eq_abs] using F.norm_pow_mul_le_seminorm ℝ 1 y
  have hPair : pairField K = fun y => f y * (𝓕⁻ g) y := by
    funext y
    change pairField (fun z : E × E => F z.1 * g z.2) y = _
    rw [pairField_separable, hF]
  have hphys : Integrable (pairField K) := by
    rw [hPair]
    have hb (y : E) : ‖𝓕⁻ g y‖ ≤ ∫ z, ‖g z‖ := by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
    exact f.integrable.mul_bdd (continuous_inverseFourier hg).aestronglyMeasurable (ae_of_all _ hb)
  have hFreq := fourier_pairField_eq_pairSpectrum hK hc hphys
  rw [hPair] at hFreq
  have hsplit : profileKernel tSymbol (𝓕 (⇑f)) = fun z => q (z.1 + z.2) * K z + H z := by
    funext z
    simp only [profileKernel, tSymbol, K, H, g, q, lambdaSpectrum, laplaceSpectrum,
      F, SchwartzMap.fourier_coe, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hw' : Integrable (fun z : E × E => q (z.1 + z.2) * K z) := integrable_weighted_lambdaSpectrum F
  rw [hsplit, pairField_add hw' hH, pairField_totalMultiplier q hw', ← hFreq]
  change _ + pairField (fun z => F z.1 * laplaceSpectrum (⇑F) z.2) x = _
  rw [pairField_separable, hF]
  rfl

/-- The directional derivative symbol with the factor `2π` removed. -/
def directionalSpectrum (F : E → ℂ) (v ξ : E) : ℂ :=
  Complex.I * (inner ℝ ξ v : ℂ) * F ξ

theorem fderiv_eq_inverse_directionalSpectrum (f : SchwartzMap E ℂ) (v x : E) :
    fderiv ℝ (⇑f) x v = (2 * Real.pi : ℝ) •
      𝓕⁻ (directionalSpectrum (𝓕 (⇑f)) v) x := by
  let g : SchwartzMap E ℂ := 𝓕 f
  have ht : (fun ξ : E => inner ℝ ξ v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have h := congrArg (fun q : SchwartzMap E ℂ => q x) (SchwartzMap.lineDerivOp_fourierInv_eq g v)
  rw [show 𝓕⁻ g = f from FourierTransform.fourierInv_fourier_eq f,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  have hfreq : ⇑((2 * Real.pi * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun ξ : E => inner ℝ ξ v) g) =
      (2 * Real.pi : ℝ) • directionalSpectrum (𝓕 (⇑f)) v := by
    funext ξ
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, g, SchwartzMap.fourier_coe, directionalSpectrum,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [SchwartzMap.fourierInv_coe, hfreq] at h
  rw [h]
  simp only [fourierInv_eq_phase_integral, Pi.smul_apply, Complex.real_smul, ← integral_const_mul]
  congr 1
  funext ξ
  ring

private theorem integrable_directionalSpectrum (F : SchwartzMap E ℂ) (v : E) :
    Integrable (directionalSpectrum (⇑F) v) := by
  refine ((F.integrable_pow_mul volume 1).mul_const ‖v‖).mono'
    (show Continuous (directionalSpectrum (⇑F) v) from by
      unfold directionalSpectrum; fun_prop).aestronglyMeasurable ?_
  filter_upwards with ξ
  simpa [directionalSpectrum, norm_mul, Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm]
    using mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ v) (norm_nonneg (F ξ))

/-- The gradient square is reconstructed from the symbol `-⟪ξ,η⟫`
    by resolving the actual directional derivatives in an orthonormal basis. -/
theorem sum_fderiv_sq_eq_pairField_sSymbol {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : SchwartzMap E ℂ) (x : E) :
    (∑ j, (fderiv ℝ (⇑f) x (b j))^2) =
      ((2 * Real.pi : ℝ)^2 : ℝ) • pairField (profileKernel sSymbol (𝓕 (⇑f))) x := by
  let G : SchwartzMap E ℂ := 𝓕 f
  let D (j : ι) : E → ℂ := directionalSpectrum (⇑G) (b j)
  have hD (j : ι) : Integrable (D j) := integrable_directionalSpectrum G (b j)
  have hK : profileKernel sSymbol (𝓕 (⇑f)) =
      fun z : E × E => ∑ j, D j z.1 * D j z.2 := by
    funext z
    have hinner := b.sum_inner_mul_inner z.1 z.2
    have hc : ∑ j, (inner ℝ z.1 (b j) : ℂ) * (inner ℝ z.2 (b j) : ℂ) =
        (inner ℝ z.1 z.2 : ℂ) := by
      exact_mod_cast (by simpa [real_inner_comm (b _) z.2] using hinner)
    simp only [D, G, directionalSpectrum, SchwartzMap.fourier_coe, profileKernel, sSymbol,
      Complex.ofReal_neg]
    rw [← hc, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination -(inner ℝ z.1 (b j) : ℂ) * (inner ℝ z.2 (b j) : ℂ) *
      (𝓕 (⇑f)) z.1 * (𝓕 (⇑f)) z.2 * Complex.I_mul_I
  have hField : pairField (profileKernel sSymbol (𝓕 (⇑f))) x =
      ∑ j, 𝓕⁻ (D j) x * 𝓕⁻ (D j) x := by
    rw [hK, pairField]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact pairField_separable (D j) (D j) x
    · intro j _
      have hi := (hD j).mul_prod (hD j)
      refine hi.norm.mono' ?_ (ae_of_all _ fun z => by simp)
      have hPhase : Continuous (fun z : E × E => positivePhase x (z.1 + z.2)) :=
        (phase_continuous x).comp (continuous_fst.add continuous_snd)
      exact hPhase.aestronglyMeasurable.mul hi.aestronglyMeasurable
  rw [hField, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_eq_inverse_directionalSpectrum]
  simp only [D, G, SchwartzMap.fourier_coe, Complex.real_smul, Complex.ofReal_pow]
  ring

private theorem integrable_pairField_sSymbol (f : SchwartzMap E ℂ) :
    Integrable (pairField (profileKernel sSymbol (𝓕 (⇑f)))) := by
  let b := stdOrthonormalBasis ℝ E
  let c := (2 * Real.pi)^2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hd (j : Fin (finrank ℝ E)) : Integrable (fun x => (fderiv ℝ (⇑f) x (b j))^2) := by
    let D := SchwartzMap.evalCLM ℝ E ℂ (b j) (SchwartzMap.fderivCLM ℝ E ℂ f)
    have hp (x : E) : D x = fderiv ℝ (⇑f) x (b j) := by
      simp [D, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
    simp_rw [← hp, pow_two]
    exact D.integrable.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 D) D.continuous.aestronglyMeasurable
      (ae_of_all _ (D.norm_le_seminorm ℝ))
  have hsum := integrable_finsetSum Finset.univ fun j _ => hd j
  have he : pairField (profileKernel sSymbol (𝓕 (⇑f))) =
      fun x => c⁻¹ • ∑ j, (fderiv ℝ (⇑f) x (b j))^2 := by
    funext x
    rw [sum_fderiv_sq_eq_pairField_sSymbol b f, ← show c = (2 * Real.pi)^2 from rfl,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [he]
  exact hsum.smul c⁻¹

/-- For a Schwartz profile all Fourier resonance integrals and their physical
quadratic pairings converge. This identity includes frequencies equal to zero. -/
theorem reducedDensity_integral_eq_quarticSymbol_schwartz (f : SchwartzMap E ℂ) :
    (∫ x, reducedDensity (pairField (profileKernel aSymbol (𝓕 (⇑f))))
      (pairField (profileKernel sSymbol (𝓕 (⇑f)))) (pairField (profileKernel tSymbol (𝓕 (⇑f)))) x) =
    windowedQuartic quarticSymbol (⇑f) (⇑f) (⇑f) (⇑f) 1 := by
  let F : SchwartzMap E ℂ := 𝓕 f
  have hA : Continuous (fun z : E × E => aSymbol z.1 z.2) := by unfold aSymbol; fun_prop
  have hS : Continuous (fun z : E × E => sSymbol z.1 z.2) := by unfold sSymbol; fun_prop
  have hT : Continuous (fun z : E × E => tSymbol z.1 z.2) := by unfold tSymbol; fun_prop
  simp only [windowedQuartic, one_pow, Complex.ofReal_one, inv_one, one_mul]
  exact reducedDensity_integral_eq_quarticSymbol (⇑F)
    (integrable_profileKernel aSymbol_weight hA F)
    (integrable_profileKernel sSymbol_weight hS F)
    (integrable_profileKernel tSymbol_weight hT F)
    (continuous_pairSpectrum_profileKernel aSymbol_weight hA F)
    (continuous_pairSpectrum_profileKernel sSymbol_weight hS F)
    (integrable_pairField_aSymbol F) (integrable_pairField_sSymbol f)
    (integrable_resonancePair_profileKernel tSymbol_weight sSymbol_weight hT hS F)
    (integrable_resonancePair_profileKernel tSymbol_weight aSymbol_weight hT hA F)
    (integrable_resonancePair_profileKernel sSymbol_weight sSymbol_weight hS hS F)
    (integrable_resonancePair_profileKernel aSymbol_weight aSymbol_weight hA hA F)

theorem integrable_reducedDensity_schwartz (f : SchwartzMap E ℂ) :
    Integrable (reducedDensity (pairField (profileKernel aSymbol (𝓕 (⇑f))))
      (pairField (profileKernel sSymbol (𝓕 (⇑f)))) (pairField (profileKernel tSymbol (𝓕 (⇑f))))) := by
  let F : SchwartzMap E ℂ := 𝓕 f
  have hA := integrable_pairField_aSymbol F
  have hS := integrable_pairField_sSymbol f
  have hAK := integrable_profileKernel aSymbol_weight (by unfold aSymbol; fun_prop) F
  have hSK := integrable_profileKernel sSymbol_weight (by unfold sSymbol; fun_prop) F
  have hTK := integrable_profileKernel tSymbol_weight (by unfold tSymbol; fun_prop) F
  have hts := integrable_pairField_mul hTK hS
  have hta := integrable_pairField_mul hTK hA
  have hss := integrable_pairField_mul hSK hS
  have haa := integrable_pairField_mul hAK hA
  have hi := (((hts.sub hta).div_const 2).add (hss.div_const 4)).add (haa.div_const 12)
  convert hi using 1
  funext x
  simp only [reducedDensity, Pi.add_apply, Pi.sub_apply, F, SchwartzMap.fourier_coe]
  ring

theorem reducedDensity_scale (c : ℝ) (A S T : E → ℂ) (x : E) :
    reducedDensity (fun y => c^2 • A y) (fun y => c^2 • S y) (fun y => c^2 • T y) x =
      c^4 • reducedDensity A S T x := by
  simp only [reducedDensity, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- Literal LVV reduced quartic on real boundary data. The `lap` parameter is
the horizontal Laplacian of the profile. -/
def lvvReducedQuartic {m : ℕ} (f lap : Plane m → ℝ) : ℝ :=
  ∫ x : Plane m,
    let a := boundaryLambda f x
    let S := ‖fderiv ℝ f x‖ ^ 2
    let T := boundaryLambda (fun y => f y * boundaryLambda f y) x + f x * lap x
    T * (S - a^2) / 2 + S^2 / 4 + a^4 / 12

theorem lvvReducedQuartic_eq_re_of_fields {m : ℕ} (f lap : Plane m → ℝ)
    (A S T : Plane m → ℂ)
    (hA : ∀ x, A x = ((boundaryLambda f x)^2 : ℝ))
    (hS : ∀ x, S x = (‖fderiv ℝ f x‖^2 : ℝ))
    (hT : ∀ x, T x = (boundaryLambda (fun y => f y * boundaryLambda f y) x + f x * lap x : ℝ)) :
    lvvReducedQuartic f lap = (∫ x, reducedDensity A S T x).re := by
  have h x : reducedDensity A S T x =
      ((boundaryLambda (fun y => f y * boundaryLambda f y) x + f x * lap x) *
        (‖fderiv ℝ f x‖ ^ 2 - (boundaryLambda f x)^2) / 2 +
        (‖fderiv ℝ f x‖ ^ 2)^2 / 4 + (boundaryLambda f x)^4 / 12 : ℝ) := by
    rw [reducedDensity, hA, hS, hT]
    push_cast
    ring
  simp only [lvvReducedQuartic, h, integral_complex_ofReal, Complex.ofReal_re]

section BoundaryTrace

/-- The real spectral Poisson extension in the convention with `2π` in the
Fourier phase. -/
def spectralPoisson (F : E → ℂ) (t : ℝ) (x : E) : ℝ :=
  ∫ ξ, Real.exp (-t * (2 * Real.pi * ‖ξ‖)) * (positivePhase x ξ * F ξ).re

/-- Differentiation of the spectral Poisson integral at the boundary from above.
The first spectral moment is an integrable majorant for the difference quotient. -/
theorem spectralPoisson_hasDerivWithinAt (F : E → ℂ) (hF : Integrable F)
    (hMoment : Integrable (fun ξ => (2 * Real.pi * ‖ξ‖) * ‖F ξ‖)) (x : E) :
    HasDerivWithinAt (fun t => spectralPoisson F t x)
      (∫ ξ, -(2 * Real.pi * ‖ξ‖) * (positivePhase x ξ * F ξ).re) (Ici 0) 0 := by
  let a (ξ : E) : ℝ := 2 * Real.pi * ‖ξ‖
  let b (ξ : E) : ℝ := (positivePhase x ξ * F ξ).re
  let G (t : ℝ) (ξ : E) : ℝ := (Real.exp (-t * a ξ) - 1) / t * b ξ
  have hA (ξ : E) : 0 ≤ a ξ := by dsimp [a]; positivity
  have hb_meas : AEStronglyMeasurable b volume := by
    exact Complex.continuous_re.comp_aestronglyMeasurable (integrable_phase_mul hF x).aestronglyMeasurable
  have hb_norm (ξ : E) : ‖b ξ‖ ≤ ‖F ξ‖ := by
    calc
      ‖b ξ‖ ≤ ‖positivePhase x ξ * F ξ‖ := RCLike.norm_re_le_norm (positivePhase x ξ * F ξ)
      _ = ‖F ξ‖ := by simp
  have hB : Integrable b := hF.norm.mono' hb_meas (ae_of_all _ hb_norm)
  have hExp (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ξ => Real.exp (-t * a ξ) * b ξ) := by
    refine hB.bdd_mul (c := 1) (by unfold a; fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hA ξ)
  have hI : Ici (0 : ℝ) \ {(0 : ℝ)} = Ioi 0 := by
    ext t
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hI]
  have hdom (t : ℝ) (ht : 0 < t) (ξ : E) : ‖G t ξ‖ ≤ a ξ * ‖F ξ‖ := by
    have hnonpos : -t * a ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.le) (hA ξ)
    have hquot : |(Real.exp (-t * a ξ) - 1) / t| ≤ a ξ := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Real.exp_le_one_iff.2 hnonpos)) ht.le), ← neg_div, div_le_iff₀ ht]
      linarith [Real.add_one_le_exp (-t * a ξ)]
    dsimp only [G]
    rw [norm_mul, Real.norm_eq_abs ((Real.exp (-t * a ξ) - 1) / t)]
    exact mul_le_mul hquot (hb_norm ξ) (norm_nonneg _) (hA ξ)
  have hlim : Tendsto (fun t => ∫ ξ, G t ξ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ, -a ξ * b ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => a ξ * ‖F ξ‖)
      (Eventually.of_forall ?_) ?_ hMoment ?_
    · intro t
      exact (show Continuous (fun ξ : E => (Real.exp (-t * a ξ) - 1) / t) by
        unfold a; fun_prop).aestronglyMeasurable.mul hb_meas
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ae_of_all _ (hdom t ht)
    · filter_upwards with ξ
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * a ξ)) (-a ξ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (a ξ)).exp)
      have htend := ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1
        hd.hasDerivWithinAt).mul_const (b ξ)
      simpa [G, slope, div_eq_inv_mul, mul_comm] using htend
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  unfold slope spectralPoisson
  simp only [sub_zero, smul_eq_mul, zero_mul, neg_zero, Real.exp_zero, one_mul, vsub_eq_sub]
  change (∫ ξ, G t ξ) = t⁻¹ * ((∫ ξ, Real.exp (-t * a ξ) * b ξ) - ∫ ξ, b ξ)
  rw [← integral_sub (hExp t ht'.le) hB, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [G, div_eq_inv_mul]
  ring

/-- Conditional identification of the literal Poisson trace with the inverse
multiplier, once the Fourier transform law for its kernel is available. -/
theorem boundaryLambda_eq_of_spectralPoisson {m : ℕ} (f : Plane m → ℝ) (x : Plane m)
    (F : Plane m → ℂ) (hF : Integrable F)
    (hMoment : Integrable (fun ξ => (2 * Real.pi * ‖ξ‖) * ‖F ξ‖))
    (hPoisson : ∀ t ∈ Ici 0, extension f t x = spectralPoisson F t x) :
    boundaryLambda f x = ∫ ξ, (2 * Real.pi * ‖ξ‖) * (positivePhase x ξ * F ξ).re := by
  have h := (spectralPoisson_hasDerivWithinAt F hF hMoment x).congr_of_mem hPoisson (by simp)
  rw [boundaryLambda, h.derivWithin (uniqueDiffWithinAt_Ici 0), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

end BoundaryTrace

end WolffQuartic.PhysicalVariation
