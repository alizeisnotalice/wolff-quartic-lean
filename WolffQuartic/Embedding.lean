import WolffQuartic.Symbol
import WolffQuartic.Density
import WolffQuartic.Parity
noncomputable section
namespace WolffQuartic

def liftFreq {m} (i j : Fin m) (k : Freq) : Plane m :=
  EuclideanSpace.single i (k.1:ℝ) + EuclideanSpace.single j (k.2:ℝ)
theorem liftFreq_add {m} (i j : Fin m) (k l : Freq) :
    liftFreq i j (k+l) = liftFreq i j k + liftFreq i j l := by
  ext r
  simp [liftFreq,PiLp.single_apply]
  split_ifs <;> ring
@[simp] theorem liftFreq_zero {m} (i j : Fin m) : liftFreq i j 0 = 0 := by
  ext r
  simp [liftFreq,PiLp.single_apply]
theorem liftFreq_inj {m} {i j : Fin m} (hij : i ≠ j) : Function.Injective (liftFreq i j) := by
  intro k l h
  have hi := congrArg (fun x : Plane m => x i) h
  have hj := congrArg (fun x : Plane m => x j) h
  simp [liftFreq,hij,hij.symm] at hi hj
  exact Prod.ext hi hj
theorem inner_liftFreq {m} {i j : Fin m} (hij : i ≠ j) (k l : Freq) :
    inner ℝ (liftFreq i j k) (liftFreq i j l) = (dotFreq k l : ℝ) := by
  simp [liftFreq,inner_add_left,inner_add_right,EuclideanSpace.inner_single_left,
    hij,hij.symm,dotFreq]

theorem norm_liftFreq {m} {i j : Fin m} (hij : i ≠ j) (k : Freq) :
    ‖liftFreq i j k‖ = Real.sqrt (sqLen k) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,inner_liftFreq hij]
  congr 2
  simp [dotFreq,sqLen,pow_two]

/-- The imaginary amplitude of the literal sine roof in units of i/32. -/
def signedSineWeight (k : Freq × ℤ) : ℤ :=
  if k.1.2 > 0 then -k.2.natAbs else if k.1.2 < 0 then k.2.natAbs
  else if k.1.1 > 0 then -k.2.natAbs else k.2.natAbs
def sineCoefficient (k : Freq × ℤ) : ℂ := (signedSineWeight k:ℂ)*Complex.I/32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem resonant_sine_weights : ∀ u ∈ pairs, ∀ v ∈ pairs,
    pairFreq u + pairFreq v = 0 →
    signedSineWeight u.1 * signedSineWeight u.2 * signedSineWeight v.1 * signedSineWeight v.2
    = u.1.2 * u.2.2 * v.1.2 * v.2.2 := by decide

theorem lifted_symbol_contract {m} {i j : Fin m} (hij : i ≠ j)
    (u v : ModePair) (hu : u ∈ pairs) (hv : v ∈ pairs) (hres : pairFreq u + pairFreq v = 0) :
    sineCoefficient u.1 * sineCoefficient u.2 * sineCoefficient v.1 * sineCoefficient v.2 *
      quarticSymbol (liftFreq i j u.1.1,liftFreq i j u.2.1,liftFreq i j v.1.1) =
    ((contract (pairBlock u) (pairBlock v)).eval : ℂ) / (12 * 32^4) := by
  have hs := resonant_sine_weights u hu v hv hres
  have hw : -(liftFreq i j u.1.1 + liftFreq i j u.2.1 + liftFreq i j v.1.1) =
      liftFreq i j v.2.1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← liftFreq_add,← liftFreq_add,← liftFreq_add]
    rw [show u.1.1+u.2.1+v.1.1+v.2.1=0 from by simpa [pairFreq,add_assoc] using hres,liftFreq_zero]
  obtain ⟨hua,hus,hut⟩ := block_multipliers _ hu
  obtain ⟨hva,hvs,hvt⟩ := block_multipliers _ hv
  have hi : Complex.I^4 = 1 := by norm_num
  have hsc : (signedSineWeight u.1 : ℂ)*signedSineWeight u.2*signedSineWeight v.1*signedSineWeight v.2
       = (u.1.2:ℂ)*u.2.2*v.1.2*v.2.2 := by exact_mod_cast hs
  have hsq : Real.sqrt (sqLen u.2.1) ^ 2 = (sqLen u.2.1 : ℝ) := by
    apply Real.sq_sqrt
    dsimp [sqLen]
    positivity
  have amp : sineCoefficient u.1*sineCoefficient u.2*sineCoefficient v.1*sineCoefficient v.2 =
      (u.1.2:ℂ)*u.2.2*v.1.2*v.2.2/32^4 := by
    calc
      _ = ((signedSineWeight u.1 : ℂ)*signedSineWeight u.2*signedSineWeight v.1*signedSineWeight v.2) *
          Complex.I^4/32^4 := by unfold sineCoefficient; ring
      _ = _ := by rw [hi,hsc]; ring
  rw [amp]
  simp only [quarticSymbol,hw]
  simp only [tSymbol,aSymbol,sSymbol,← liftFreq_add,
    norm_liftFreq hij,inner_liftFreq hij,contract,Radical.eval_add,Radical.eval_scale,
    Radical.eval_mul,hua,hus,hut,hva,hvs,hsq]
  push_cast
  ring
end WolffQuartic
