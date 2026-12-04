import WolffQuartic.Parity
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace WolffQuartic

def poissonPower (m : ℕ) : ℝ := ((m:ℝ)+1)/2
def poissonConstant (m : ℕ) : ℝ :=
  Real.Gamma (poissonPower m) / Real.pi^(poissonPower m)

set_option maxHeartbeats 1000000 in
/-- The boundary normal derivative of the actual Poisson kernel, at any point
separated by a positive distance from the nonzero set of the datum. -/
theorem boundaryLambda_offSupport {m} {f : Plane m → ℝ} (hf : Integrable f)
    {x : Plane m} {δ : ℝ} (hδ : 0 < δ) (sep : ∀ y, f y ≠ 0 → δ ≤ ‖x-y‖) :
    boundaryLambda f x = -(∫ y, poissonConstant m * f y / (‖x-y‖^2)^(poissonPower m)) := by
  let q := poissonPower m
  let c := poissonConstant m
  let F := fun (t : ℝ) (y : Plane m) => c * f y / (t^2+‖x-y‖^2)^q
  have hq : 0 ≤ q := by dsimp [q,poissonPower]; positivity
  have hc : 0 < (δ^2)^q := Real.rpow_pos_of_pos (sq_pos_of_pos hδ) _
  have hfx : f x = 0 := by
    by_contra hh
    have := sep x hh
    simp at this
    linarith
  have hlim : Tendsto (fun t => ∫ y, F t y) (𝓝 0) (𝓝 (∫ y, F 0 y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F 0) (fun y => (|c|/(δ^2)^q)*‖f y‖)
    · filter_upwards with t
      change AEStronglyMeasurable (fun y => c * f y / (t^2+‖x-y‖^2)^q) volume
      have hg : Measurable (fun y : Plane m => t^2 + ‖x-y‖^2) := measurable_const.add ((measurable_const.sub measurable_id).norm.pow_const 2)
      exact (((aemeasurable_const (b:=c)).mul hf.aemeasurable).div (hg.pow_const q).aemeasurable).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with y
      by_cases hy : f y = 0
      · simp [F,hy]
      · have hdist := sep y hy
        have hden : (δ^2)^q ≤ (t^2+‖x-y‖^2)^q :=
          Real.rpow_le_rpow (sq_nonneg δ) (by linarith [sq_nonneg t, (sq_le_sq₀ hδ.le (norm_nonneg (x-y))).mpr hdist]) hq
        simp only [F,Real.norm_eq_abs,abs_div,abs_mul,
          abs_of_pos (hc.trans_le hden)]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc hden
    · exact hf.norm.const_mul _
    · filter_upwards with y
      by_cases hy : f y = 0
      · simp [F,hy]
      · have hd : 0 < ‖x-y‖ := hδ.trans_le (sep _ hy)
        have hp : (0:ℝ)^2+‖x-y‖^2 ≠ 0 := by positivity
        have hcF : ContinuousAt (fun t : ℝ => c*f y / (t^2+‖x-y‖^2)^q) 0 := by
          exact continuousAt_const.div ((continuousAt_id.pow 2 |>.add continuousAt_const).rpow_const
            (Or.inl hp)) (Real.rpow_pos_of_pos (by positivity) _).ne'
        exact hcF
  have hd : HasDerivWithinAt (fun t => extension f t x) (∫ y, F 0 y) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := fun h => ht.2 (by simpa [h])
    have he : extension f t x = t * ∫ y, F t y := by
      rw [extension,if_neg hne,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [poissonKernel,F,c,q,poissonPower,poissonConstant]
      ring
    rw [slope_def_field,he]
    simp [extension,hfx,hne]
  rw [boundaryLambda,hd.derivWithin (uniqueDiffWithinAt_Ici 0)]
  simp [F,q,c]
/-- Outside twice the support radius the singular kernel is an ordinary integral. -/
theorem boundaryLambda_farField {m} {f : Plane m → ℝ} (hf : Integrable f) {r : ℝ} (hr : 1 ≤ r)
    (hsupp : ∀ y, r < ‖y‖ → f y = 0) {x : Plane m} (hx : 2*r ≤ ‖x‖) :
    boundaryLambda f x = (-poissonConstant m) * ∫ y, f y / ‖x-y‖^(m+1) := by
  have sep (y : Plane m) (hy : f y ≠ 0) : r ≤ ‖x-y‖ := by
    have hy' : ‖y‖ ≤ r := le_of_not_gt (fun h => hy (hsupp _ h))
    linarith [norm_sub_norm_le x y]
  rw [boundaryLambda_offSupport hf (by linarith : 0 < r) sep,neg_mul,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have he : (‖x-y‖^2)^(poissonPower m) = ‖x-y‖^(m+1) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2,← Real.rpow_natCast _ (m+1)]
    congr 1
    unfold poissonPower
    push_cast
    ring
  rw [he]
  ring
end WolffQuartic
