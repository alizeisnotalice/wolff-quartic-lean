import WolffQuartic.Periodic
noncomputable section
namespace WolffQuartic
/-- List-indexed linear combinations allow repeated equal frequencies. -/
def linSum {α} (xs : List α) (f : α → ℂ) := (xs.map f).sum
private theorem sum_add {α} (xs : List α) (f g : α → ℂ) :
    linSum xs (fun i => f i + g i) = linSum xs f + linSum xs g := by
  unfold linSum; exact List.sum_map_add ..
private theorem sum_sub {α} (xs : List α) (f g : α → ℂ) :
    linSum xs (fun i => f i - g i) = linSum xs f - linSum xs g := by
  induction xs with
  | nil => simp [linSum]
  | cons a xs ih => change _ + linSum xs _ = (_ + linSum xs _) - (_ + linSum xs _); rw [ih]; ring
private theorem sum_left {α} (xs : List α) (z : ℂ) (f : α → ℂ) :
    linSum xs (fun i => z * f i) = z * linSum xs f := by
  unfold linSum; exact List.sum_map_mul_left ..
private theorem sum_right {α} (xs : List α) (z : ℂ) (f : α → ℂ) :
    linSum xs (fun i => f i * z) = linSum xs f * z := by
  unfold linSum; exact List.sum_map_mul_right ..

def component (b : Block → Radical) (u : ModePair) (x : Torus) : ℂ :=
  ((b (pairBlock u)).eval : ℂ) * character (pairFreq u) x
def fieldOf (b : Block → Radical) (x : Torus) : ℂ :=
  linSum pairs (fun u => component b u x) / 32^2

theorem block_multipliers (u : ModePair) (hu : u ∈ pairs) :
    let k := u.1.1
    let l := u.2.1
    let w : ℝ := (u.1.2 : ℝ)*u.2.2
    let len (p : Freq) := Real.sqrt (sqLen p)
    (pairBlock u).a.eval = w * (len k * len l) ∧
    (pairBlock u).s.eval = -w * (dotFreq k l : ℤ) ∧
    (pairBlock u).t.eval = w * (len (k+l)*len l - (sqLen l:ℝ)) := by
  rcases u with ⟨k,l⟩
  obtain ⟨i,hi,qi⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj,qj⟩ := List.mem_map.mp qi
  cases qj
  simp [pairBlock,lengthTable_correct _ (mode_shells _ hi),
    lengthTable_correct _ (mode_shells _ hj),
    show (lengthTable (k.1+l.1)).eval = _ from lengthTable_correct _ (pair_shells _ hu),sub_eq_add_neg]

private theorem oneTerm (u v : ModePair) (x : Torus) :
    (spectrum u v).2 * character (spectrum u v).1 x =
     (6*component Block.t u x)*(component Block.s v x-component Block.a v x)
      + (3*component Block.s u x)*component Block.s v x
      + component Block.a u x * component Block.a v x := by
  simp [spectrum,contract,component,character_add]
  ring

private theorem rows (us vs : List ModePair) (x : Torus) :
    synth (us.flatMap fun u => vs.map (spectrum u)) x =
    linSum us (fun u => linSum vs (fun v =>
       (6*component Block.t u x)*(component Block.s v x-component Block.a v x)
       + (3*component Block.s u x)*component Block.s v x
       + component Block.a u x * component Block.a v x)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,synth,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,oneTerm]
    exact congrArg (_ + ·) ih

/-- The continuous integrand is exactly the compact quartic expression evaluated
on its three quadratic Fourier fields, before taking the Haar mean. -/
theorem density_fields (x : Torus) :
    periodicDensity x =
      fieldOf Block.t x * (fieldOf Block.s x - fieldOf Block.a x)/2 +
      (fieldOf Block.s x)^2/4 + (fieldOf Block.a x)^2/12 := by
  unfold periodicDensity fullSpectrum
  rw [rows]
  simp only [sum_add,sum_left,sum_right,sum_sub,fieldOf]
  ring
end WolffQuartic
