import WolffQuartic.Exact
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory
noncomputable section
namespace WolffQuartic
abbrev Period := AddCircle (2 * Real.pi)
abbrev Torus := Period × Period
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
def circleMeasure : Measure Period := AddCircle.haarAddCircle
def haar : Measure Torus := circleMeasure.prod circleMeasure
instance : IsProbabilityMeasure circleMeasure := by unfold circleMeasure; infer_instance
instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def character (k : Freq) (x : Torus) : ℂ :=
  fourier k.1 x.1 * fourier k.2 x.2
theorem character_add (k l : Freq) (x : Torus) :
    character (k+l) x = character k x * character l x := by
  simp only [character,Prod.fst_add,Prod.snd_add,fourier_add]; ring
theorem continuous_character (k : Freq) : Continuous (character k) :=
  ((fourier k.1).continuous.comp continuous_fst).mul
    ((fourier k.2).continuous.comp continuous_snd)
theorem circle_mean (k : ℤ) :
    (∫ x : Period, fourier k x ∂circleMeasure) = if k = 0 then 1 else 0 := by
  by_cases hk : k=0
  · subst k; simp
  · simp only [hk, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hk (by positivity : 0 < 2*Real.pi))
theorem character_mean (k : Freq) :
    (∫ x : Torus, character k x ∂haar) = if k = 0 then 1 else 0 := by
  change (∫ x : Torus, fourier k.1 x.1 * fourier k.2 x.2 ∂circleMeasure.prod circleMeasure) = _
  rw [integral_prod_mul, circle_mean,circle_mean]
  rcases k with ⟨k,l⟩
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk,hl,Prod.ext_iff]

/-- A trigonometric polynomial with every occurrence of a mode retained. -/
abbrev FourierList := List (Freq × ℂ)
def synth (F : FourierList) (x : Torus) : ℂ :=
  (F.map fun kc => kc.2 * character kc.1 x).sum
theorem synth_continuous (F : FourierList) : Continuous (synth F) := by
  induction F with
  | nil => exact (continuous_const : Continuous (fun _ : Torus => (0:ℂ)))
  | cons kc xs ih => exact (continuous_const.mul (continuous_character kc.1)).add ih
theorem synth_integral (F : FourierList) :
    (∫ x, synth F x ∂haar) = (F.map fun kc => if kc.1 = 0 then kc.2 else 0).sum := by
  induction F with
  | nil => simp [synth]
  | cons kc xs ih =>
    change (∫ x, kc.2 * character kc.1 x + synth xs x ∂haar) = _
    have hk : Integrable (fun x => kc.2 * character kc.1 x) haar :=
      (continuous_const.mul (continuous_character _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hk
      ((synth_continuous xs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, character_mean, ih]
    by_cases h : kc.1 = 0 <;> simp [h]

def spectrum (u v : ModePair) : Freq × ℂ :=
  (pairFreq u + pairFreq v, ((contract (pairBlock u) (pairBlock v)).eval : ℂ))
def fullSpectrum : FourierList := pairs.flatMap fun u => pairs.map (spectrum u)
def periodicDensity (x : Torus) : ℂ := synth fullSpectrum x / (12 * 32^4)

private theorem filter_sum {α : Type*} (xs : List α) (p : α → Prop) [DecidablePred p] (f : α → ℂ) :
    (xs.map fun x => if p x then f x else 0).sum = ((xs.filter (fun x => decide (p x))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : p a <;> simp [h,ih]

private theorem sum_complex_cast (xs : List Radical) :
    ((Radical.sum xs).eval : ℂ) = (xs.map fun x => (x.eval : ℂ)).sum := by
  induction xs with
  | nil => simp [Radical.sum]
  | cons x xs ih => simp only [Radical.sum,Radical.eval_add,Complex.ofReal_add,List.map_cons,
      List.sum_cons,ih]

private theorem zero_contraction (xs : List ModePair) :
    ((xs.flatMap fun u => pairs.map (spectrum u)).map
      (fun kc => if kc.1 = 0 then kc.2 else 0)).sum =
    ((Radical.sum (xs.map fun u =>
      Radical.sum ((resonances u).map fun v => contract (pairBlock u) (pairBlock v)))).eval : ℂ) := by
  induction xs with
  | nil => simp [Radical.sum]
  | cons u xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,Radical.sum,
      Radical.eval_add,Complex.ofReal_add]
    congr 1
    rw [sum_complex_cast,List.map_map,List.map_map]
    change (pairs.map (fun v => if pairFreq u + pairFreq v = 0 then ((contract (pairBlock u) (pairBlock v)).eval : ℂ) else 0)).sum = _
    simpa only [resonances,Function.comp_def] using
      (filter_sum pairs (fun v => pairFreq u + pairFreq v = 0)
        (fun v => ((contract (pairBlock u) (pairBlock v)).eval : ℂ)))

theorem periodic_integral_eq :
    (∫ x, periodicDensity x ∂haar) = (finiteQuartic : ℂ) := by
  unfold periodicDensity
  rw [integral_div,synth_integral]
  unfold fullSpectrum
  rw [zero_contraction]
  simp [finiteQuartic,numerator]

theorem periodic_integral_negative :
    (∫ x, periodicDensity x ∂haar).re < -(1:ℝ)/4096 := by
  rw [periodic_integral_eq]
  exact strict_negative
end WolffQuartic
