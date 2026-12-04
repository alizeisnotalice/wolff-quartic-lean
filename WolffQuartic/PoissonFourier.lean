import WolffQuartic.Parity

/-!
# Fourier transform of the half-space Poisson kernel

The proof represents the Poisson kernel as a positive mixture of Gaussians. The
remaining one-dimensional integral is evaluated by the changes of variables
`s ↦ b / (t * s)` and `s ↦ t * s - b / s`.
-/

open MeasureTheory Set Filter
open scoped FourierTransform RealInnerProductSpace Topology

noncomputable section

namespace WolffQuartic

private def subordinateIntegrand (t b s : ℝ) : ℝ :=
  Real.exp (-(t * s)^2 - (b / s)^2)

private lemma integrableOn_subordinateIntegrand {t : ℝ} (ht : 0 < t) (b : ℝ) :
    IntegrableOn (subordinateIntegrand t b) (Ioi 0) := by
  have hg := (integrable_exp_neg_mul_sq (b := t^2) (by positivity)).integrableOn
    (s := Ioi (0 : ℝ))
  apply hg.mono' (by unfold subordinateIntegrand; fun_prop)
  filter_upwards with s
  rw [Real.norm_eq_abs, subordinateIntegrand, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  rw [mul_pow]
  linarith [sq_nonneg (b / s)]

private lemma inversionImage {d : ℝ} (hd : 0 < d) :
    (fun s : ℝ => d / s) '' Ioi 0 = Ioi (0 : ℝ) := by
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact div_pos hd hr
  · intro hs
    refine ⟨d / s, div_pos hd hs, ?_⟩
    exact div_div_cancel₀ (ne_of_gt hd)

private lemma squareShiftImage {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    (fun s : ℝ => t * s - b / s) '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro y
  let z := Real.sqrt (y^2 + 4*t*b)
  have hzpos : 0 ≤ y^2 + 4*t*b := by positivity
  have hz : z^2 = y^2 + 4*t*b := Real.sq_sqrt hzpos
  have habs : |y| < z := by
    exact (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith [mul_pos ht hb])
  let s := (y + z) / (2 * t)
  have hs : 0 < s := div_pos (by linarith [neg_abs_le y]) (by positivity)
  refine ⟨s, hs, ?_⟩
  have hquad : t*s^2 - y*s - b = 0 := by
    dsimp [s]
    field_simp
    linarith only [hz]
  apply sub_eq_zero.mp
  change (t * s - b / s) - y = 0
  field_simp
  linarith [hquad]

/-- The real integral in the Gaussian subordination formula. -/
theorem integral_gaussian_subordination {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    (∫ s in Ioi 0, Real.exp (-(t*s)^2 - (b/s)^2)) =
      Real.sqrt Real.pi / (2*t) * Real.exp (-2*t*b) := by
  obtain rfl | hb := hb.eq_or_lt
  · have h := integral_gaussian_Ioi (t^2)
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_zero, Real.exp_zero, mul_one]
    simp only [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq ht.le] at h
    rw [show (fun s : ℝ => Real.exp (-(t*s)^2)) =
        (fun s => Real.exp (-(t^2) * s^2)) from by funext s; rw [mul_pow, neg_mul]]
    rw [h]
    ring
  let d : ℝ := b/t
  have hd : 0 < d := div_pos hb ht
  let F := subordinateIntegrand t b
  have hF : IntegrableOn F (Ioi 0) := integrableOn_subordinateIntegrand ht b
  have hinv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun s => d / s) (-d / x^2) (Ioi 0) x := by
    have hx' : x ≠ 0 := ne_of_gt hx
    convert ((hasDerivAt_const x d).div (hasDerivAt_id x) hx').hasDerivWithinAt using 1 <;>
      first | rfl | simp [id]
  have hinj : InjOn (fun s : ℝ => d / s) (Ioi 0) := by
    intro x hx y hy h
    exact (mul_left_cancel₀ hd.ne' ((div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)).mp h)).symm
  have habsinv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : |-d / x^2| = d / x^2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos hd (sq_pos_of_pos hx))]
  have hFinv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : F (d/x) = F x := by
    have hx' : x ≠ 0 := ne_of_gt hx
    unfold F subordinateIntegrand d
    congr 1
    field_simp
    ring
  have h_inv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      |-d / x^2| • F (d/x) = (d/x^2) * F x := by rw [habsinv x hx, hFinv x hx, smul_eq_mul]
  have h_symm := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hinv hinj F
  rw [inversionImage hd] at h_symm
  have h_symm_eq : (∫ s in Ioi 0, (d/s^2) * F s) = ∫ s in Ioi 0, F s := by
    rw [h_symm]
    exact setIntegral_congr_fun measurableSet_Ioi h_inv |>.symm
  have h_weight : IntegrableOn (fun s => (d/s^2) * F s) (Ioi 0) := by
    have h0 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hinv hinj F).mp (by rw [inversionImage hd]; exact hF)
    exact h0.congr_fun h_inv measurableSet_Ioi
  let S (s : ℝ) := t*s - b/s
  let G (s : ℝ) := Real.exp (-(s^2))
  have hderiv (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt S (t + b/s^2) (Ioi 0) s := by
    convert (((hasDerivAt_id s).const_mul t).sub
      ((hasDerivAt_const s b).div (hasDerivAt_id s) (ne_of_gt hs))).hasDerivWithinAt using 1 <;>
      first | rfl | simp [id, sub_eq_add_neg, neg_div]
  have hinjS : InjOn S (Ioi 0) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    have h1 := mul_lt_mul_of_pos_left hxy ht
    have h2 := (div_lt_div_iff_of_pos_left hb hy hx).2 hxy
    change t*x - b/x < t*y - b/y
    linarith
  have hS := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinjS G
  have himage : S '' Ioi 0 = univ := squareShiftImage ht hb
  rw [himage, setIntegral_univ] at hS
  have hfull : (∫ x : ℝ, G x) = Real.sqrt Real.pi := by simpa [G] using integral_gaussian 1
  have hsum : (∫ x in Ioi 0, (t + b/x^2) * F x) =
      Real.exp (-2*t*b) * Real.sqrt Real.pi := by
    calc
      _ = ∫ x in Ioi 0, Real.exp (-2*t*b) * (|t + b/x^2| • G (S x)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change (t + b/s^2) * F s = Real.exp (-2*t*b) * (|t + b/s^2| * G (S s))
        rw [abs_of_pos (add_pos_of_pos_of_nonneg ht (div_nonneg hb.le (sq_nonneg _)))]
        unfold F subordinateIntegrand G S
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        have hs' : s ≠ 0 := ne_of_gt hs
        field_simp
        ring
      _ = _ := by rw [integral_const_mul, ← hS, hfull]
  have hsplit : (∫ x in Ioi 0, (t + b/x^2) * F x) = (2*t) * ∫ x in Ioi 0, F x := by
    calc
      _ = ∫ x in Ioi 0, t * F x + t * ((d/x^2) * F x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        have hs' : s ≠ 0 := ne_of_gt hs
        unfold d
        field_simp
      _ = _ := by
        rw [integral_add (hF.const_mul _) (h_weight.const_mul _), integral_const_mul,
          integral_const_mul, h_symm_eq]
        ring
  rw [hsplit] at hsum
  change (∫ s in Ioi 0, F s) = _
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity : 2*t ≠ 0)).2
  linarith [hsum]

private def poissonExponent (m : ℕ) : ℝ := ((m : ℝ) + 1) / 2

private def subordinationConstant (m : ℕ) (t : ℝ) : ℝ :=
  2 * t / Real.pi ^ poissonExponent m

private def poissonMixture {m : ℕ} (t s : ℝ) (z : Plane m) : ℝ :=
  s^m * Real.exp (-(t*s)^2) * Real.exp (-s^2 * ‖z‖^2)

/-- Pointwise Gaussian subordination of the actual half-space Poisson kernel. -/
theorem poissonKernel_eq_gaussian_mixture (m : ℕ) {t : ℝ} (ht : 0 < t) (z : Plane m) :
    poissonKernel m t z =
      subordinationConstant m t * ∫ s in Ioi 0, poissonMixture t s z := by
  let A : ℝ := t^2 + ‖z‖^2
  let q : ℝ := poissonExponent m
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q, poissonExponent]; positivity
  let g (u : ℝ) := u ^ (q - 1) * Real.exp (-(A*u))
  have hsubst := integral_comp_rpow_Ioi_of_pos (g := g) (show (0 : ℝ) < 2 by norm_num)
  have heq : (∫ s in Ioi 0, 2 * poissonMixture t s z) =
      ∫ s in Ioi 0, (2 * s ^ ((2 : ℝ) - 1)) • g (s ^ (2 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs' : 0 < s := hs
    have hn : 1 + 2 * (q-1) = (m : ℝ) := by dsimp [q, poissonExponent]; ring
    simp only [g, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, poissonMixture]
    rw [mul_assoc (s^m), ← Real.exp_add]
    have hpow : s * (s^2)^ (q-1) = s^m := by
      calc
        s * (s^2)^(q-1) = s^(1 : ℝ) * s^(2*(q-1)) := by
          rw [Real.rpow_one, Real.rpow_mul hs'.le, Real.rpow_two]
        _ = s^m := by rw [← Real.rpow_add hs', hn, Real.rpow_natCast]
    have hexp : -(t*s)^2 + -(s^2) * ‖z‖^2 = -(A * s^2) := by dsimp [A]; ring
    rw [hexp, mul_assoc (2 : ℝ) s, ← mul_assoc s, hpow]
  rw [hsubst, Real.integral_rpow_mul_exp_neg_mul_Ioi hq hA] at heq
  rw [integral_const_mul, Real.div_rpow zero_le_one hA.le, Real.one_rpow] at heq
  have hei : (∫ s in Ioi 0, poissonMixture t s z) = Real.Gamma q / (2 * A^q) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * A^q ≠ 0)).2
    have h' := heq
    field_simp at h' ⊢
    linarith [h']
  change Real.Gamma q / Real.pi^q * t / A^q =
    2 * t / Real.pi^q * ∫ s in Ioi 0, poissonMixture t s z
  rw [hei]
  ring

private lemma gaussian_prefactor (m : ℕ) {s : ℝ} (hs : 0 < s) :
    s^m * (Real.pi / s^2)^((m : ℝ)/2) = Real.pi^((m : ℝ)/2) := by
  rw [Real.div_rpow Real.pi_pos.le (sq_nonneg s)]
  have hpow : (s^2)^((m : ℝ)/2) = s^m := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs.le, show 2 * ((m : ℝ)/2) = m by ring,
      Real.rpow_natCast]
  rw [hpow]
  field_simp

private lemma integrable_gaussian_space {m : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : Plane m => Real.exp (-s^2 * ‖z‖^2)) := by
  have hB : 0 < (↑(s^2) : ℂ).re := by rw [Complex.ofReal_re]; exact sq_pos_of_pos hs
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane m) hB 0 0
  have hC : Integrable (fun z : Plane m => (Real.exp (-s^2 * ‖z‖^2) : ℂ)) := by
    simpa using h
  refine hC.norm.congr (ae_of_all _ fun z => ?_)
  change ‖((Real.exp (-s^2 * ‖z‖^2)) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integral_gaussian_space {m : ℕ} {s : ℝ} (hs : 0 < s) :
    (∫ z : Plane m, Real.exp (-s^2 * ‖z‖^2)) = (Real.pi / s^2)^((m : ℝ)/2) := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane m) (b := s^2) (by positivity)

private lemma poissonMixture_integrable (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (Function.uncurry (poissonMixture (m := m) t))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Continuous (Function.uncurry (poissonMixture (m := m) t)) := by
    unfold Function.uncurry poissonMixture
    fun_prop
  apply (integrable_prod_iff (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := (volume : Measure (Plane m))) hm.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change Integrable (fun z : Plane m =>
      (s^m * Real.exp (-(t*s)^2)) * Real.exp (-s^2 * ‖z‖^2))
    exact (integrable_gaussian_space (m := m) (show 0 < s from hs)).const_mul _
  · have hg := (integrable_exp_neg_mul_sq (b := t^2) (by positivity)).integrableOn
        (s := Ioi (0 : ℝ))
    refine (hg.const_mul (Real.pi^((m : ℝ)/2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    change Real.pi^((m : ℝ)/2) * Real.exp (-(t^2) * s^2) =
      ∫ z : Plane m, ‖poissonMixture t s z‖
    have hpos (z : Plane m) : 0 ≤ s^m * Real.exp (-(t*s)^2) * Real.exp (-s^2 * ‖z‖^2) :=
      mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (Real.exp_pos _).le) (Real.exp_pos _).le
    simp_rw [poissonMixture, Real.norm_eq_abs, fun z : Plane m => abs_of_nonneg (hpos z)]
    rw [integral_const_mul, integral_gaussian_space hs', mul_right_comm, gaussian_prefactor m hs',
      mul_pow, neg_mul]

/-- The classical half-space Poisson kernel at positive height is integrable. -/
theorem integrable_poissonKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (poissonKernel m t) := by
  have h := (poissonMixture_integrable m ht).integral_prod_right
  have h' : Integrable (fun z : Plane m =>
      subordinationConstant m t * ∫ s in Ioi 0, poissonMixture t s z) := h.const_mul _
  exact h'.congr (ae_of_all _ fun z => (poissonKernel_eq_gaussian_mixture m ht z).symm)

private def negativePhase {m : ℕ} (ξ z : Plane m) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I)

private lemma negativePhase_continuous {m : ℕ} (ξ : Plane m) : Continuous (negativePhase ξ) := by
  unfold negativePhase
  fun_prop

private lemma integral_phase_gaussian {m : ℕ} (ξ : Plane m) {s : ℝ} (hs : 0 < s) :
    (∫ z : Plane m, negativePhase ξ z * (Real.exp (-s^2 * ‖z‖^2) : ℂ)) =
      ((Real.pi / s^2)^((m : ℝ)/2) * Real.exp (-(Real.pi * ‖ξ‖ / s)^2) : ℝ) := by
  have hre : 0 < (↑(s^2) : ℂ).re := by rw [Complex.ofReal_re]; exact sq_pos_of_pos hs
  have h := fourier_gaussian_innerProductSpace (b := (↑(s^2) : ℂ)) hre ξ
  rw [Real.fourier_eq'] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with z
    simp [negativePhase, smul_eq_mul, real_inner_comm]
  · rw [Complex.ofReal_mul, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le (sq_nonneg s)), Complex.ofReal_div,
      Complex.ofReal_exp]
    simp only [finrank_euclideanSpace_fin, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
    congr 2
    simp only [div_pow, mul_pow]
    ring

/-- Mathlib's Fourier transform of the classical half-space Poisson kernel. -/
theorem fourier_poissonKernel (m : ℕ) {t : ℝ} (ht : 0 < t) (ξ : Plane m) :
    𝓕 (fun z : Plane m => (poissonKernel m t z : ℂ)) ξ =
      (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K (s : ℝ) (z : Plane m) : ℂ := negativePhase ξ z * (poissonMixture t s z : ℂ)
  have hKcont : Continuous (Function.uncurry K) := by
    unfold K Function.uncurry poissonMixture
    apply ((negativePhase_continuous ξ).comp continuous_snd).mul
    fun_prop
  have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
    apply (poissonMixture_integrable m ht).norm.mono' hKcont.aestronglyMeasurable
    exact ae_of_all _ fun p => by simp [K, Function.uncurry, negativePhase, Complex.norm_exp]
  have hspec (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : (∫ z : Plane m, K s z) =
      ((Real.pi^((m : ℝ)/2) : ℝ) : ℂ) * (subordinateIntegrand t (Real.pi * ‖ξ‖) s : ℂ) := by
    have hs' : 0 < s := hs
    have hf : K s = fun z =>
        (s^m * Real.exp (-(t*s)^2) : ℝ) *
          (negativePhase ξ z * (Real.exp (-s^2 * ‖z‖^2) : ℂ)) := by
      funext z
      simp only [K, poissonMixture, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [hf, integral_const_mul, integral_phase_gaussian ξ hs', ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [subordinateIntegrand, sub_eq_add_neg, Real.exp_add]
    calc
      _ = (s^m * (Real.pi / s^2)^((m : ℝ)/2)) *
        (Real.exp (-(t*s)^2) * Real.exp (-(Real.pi * ‖ξ‖ / s)^2)) := by ring
      _ = _ := by rw [gaussian_prefactor m hs']
  rw [Real.fourier_eq']
  calc
    _ = (subordinationConstant m t : ℂ) * ∫ z : Plane m, ∫ s in Ioi 0, K s z := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [poissonKernel_eq_gaussian_mixture m ht, Complex.ofReal_mul, integral_const_mul,
        integral_complex_ofReal]
      simp [negativePhase, smul_eq_mul]
      ring
    _ = (subordinationConstant m t : ℂ) * ∫ s in Ioi 0, ∫ z : Plane m, K s z := by
      rw [integral_integral_swap hK]
    _ = _ := by
      rw [setIntegral_congr_fun measurableSet_Ioi hspec, integral_const_mul, integral_complex_ofReal]
      simp only [subordinateIntegrand]
      rw [integral_gaussian_subordination ht (by positivity)]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hπ : Real.pi^(poissonExponent m) =
          Real.pi^((m : ℝ)/2) * Real.sqrt Real.pi := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
        congr 1
        unfold poissonExponent
        ring
      rw [subordinationConstant, hπ]
      field_simp

end WolffQuartic
