import WolffQuartic.Embedding
import WolffQuartic.Localization
open Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace WolffQuartic

def modeSet := modes.toFinset
def rowScore (u v : ModePair) : ℂ :=
  if pairFreq u + pairFreq v = 0 then ((contract (pairBlock u) (pairBlock v)).eval : ℂ) else 0

private theorem cartSum {α β γ} (xs : List α) (ys : List β) (f : α → β → γ) (g : γ → ℂ) :
    ((xs.flatMap fun i => ys.map (f i)).map g).sum =
      linSum xs (fun i => linSum ys (fun j => g (f i j))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,ih]
    rfl
private theorem pairsSum (f : ModePair → ℂ) :
    linSum pairs f = ∑ i ∈ modeSet, ∑ j ∈ modeSet, f (i,j) := by
  have hnodup : modes.Nodup := by decide
  simp only [modeSet,List.sum_toFinset _ hnodup,linSum,pairs]
  exact cartSum modes modes Prod.mk f

theorem normalized_resonant_rows :
    (linSum pairs (fun u => linSum pairs (rowScore u)))/(12*32^4) = (finiteQuartic : ℂ) := by
  have h := periodic_integral_eq
  simp only [periodicDensity,integral_div,synth_integral,fullSpectrum,cartSum] at h
  exact h

private theorem lifted_resonance {m} {i j : Fin m} (hij : i ≠ j)
    (a b c d : Freq × ℤ) :
    tripleSum (liftFreq i j a.1,liftFreq i j b.1,liftFreq i j c.1) + liftFreq i j d.1 = 0
      ↔ pairFreq (a,b) + pairFreq (c,d) = 0 := by
  simp only [tripleSum,← liftFreq_add,pairFreq,add_assoc]
  constructor
  · intro h
    apply liftFreq_inj hij
    simpa only [liftFreq_zero] using h
  · intro h
    rw [h,liftFreq_zero]

theorem lifted_resonant_sum {m} {i j : Fin m} (hij : i ≠ j) :
    finiteResonantSum quarticSymbol modeSet (fun k => liftFreq i j k.1) sineCoefficient
      = (finiteQuartic : ℂ) := by
  rw [← normalized_resonant_rows,pairsSum]
  simp_rw [pairsSum]
  simp only [finiteResonantSum,modeQuadruples,Finset.product_eq_sprod,Finset.sum_product]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  have hpair {p q : Freq × ℤ} (hp : p ∈ modeSet) (hq : q ∈ modeSet) : (p,q) ∈ pairs := by
    exact List.mem_flatMap.mpr ⟨p,List.mem_toFinset.mp hp,List.mem_map.mpr ⟨q,List.mem_toFinset.mp hq,rfl⟩⟩
  simp only [tupleWaveVectors,tupleCoefficient,lifted_resonance hij,rowScore]
  split_ifs with h
  · simpa only [mul_assoc] using lifted_symbol_contract hij (a,b) (c,d) (hpair ha hb) (hpair hc hd) h
  · simp

def sineWindow {m} (χ : Plane m → ℂ) (i j : Fin m) :=
  finiteWindow χ modeSet (fun k => liftFreq i j k.1) sineCoefficient

theorem literal_localization {m} {i j : Fin m} (hij : i ≠ j) {χ : Plane m → ℂ}
    (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    Tendsto (fun R : ℝ => let f := sineWindow χ i j R
      windowedQuartic quarticSymbol f f f f R) atTop
      (𝓝 ((∫ x, χ x ^ 4) * (finiteQuartic : ℂ))) := by
  have h := compactWindow_tendsto hc hs quarticSymbol_continuous quarticSymbol_growth
    modeSet (fun k => liftFreq i j k.1) sineCoefficient
  rw [lifted_resonant_sum hij] at h
  exact h
end WolffQuartic
