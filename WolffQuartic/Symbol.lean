import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
open scoped RealInnerProductSpace
namespace WolffQuartic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def aSymbol (i j : E) : ℝ := ‖i‖*‖j‖
def sSymbol (i j : E) : ℝ := -inner ℝ i j
def tSymbol (i j : E) : ℝ := ‖i+j‖*‖j‖-‖j‖^2

def quarticSymbol (z : E × E × E) : ℂ :=
  let i := z.1
  let j := z.2.1
  let k := z.2.2
  let l := -(i+j+k)
  ((tSymbol i j * (sSymbol k l-aSymbol k l)/2 +
   sSymbol i j * sSymbol k l/4 + aSymbol i j * aSymbol k l/12 : ℝ) : ℂ)

theorem quarticSymbol_continuous : Continuous (quarticSymbol (E:=E)) := by
  unfold quarticSymbol tSymbol sSymbol aSymbol
  fun_prop

private theorem boundA {x y : E} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |aSymbol x y| ≤ B^2 := by
  rw [aSymbol, abs_of_nonneg (by positivity),pow_two]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem boundS {x y : E} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |sSymbol x y| ≤ B^2 := by
  rw [sSymbol, abs_neg, pow_two]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem boundT {x y : E} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |tSymbol x y| ≤ 3*B^2 := by
  have hxy : ‖x+y‖ ≤ B+B := (norm_add_le ..).trans (add_le_add hx hy)
  have hB := (norm_nonneg _).trans hy
  have h1 := mul_le_mul hxy hy (norm_nonneg y) (add_nonneg hB hB)
  have h2 := mul_le_mul hy hy (norm_nonneg y) hB
  have hh := abs_sub (‖x+y‖*‖y‖) (‖y‖^2)
  simp only [abs_of_nonneg (by positivity : 0 ≤ ‖x+y‖*‖y‖),abs_of_nonneg (sq_nonneg ‖y‖)] at hh
  dsimp [tSymbol]
  nlinarith

set_option maxHeartbeats 800000 in
theorem quarticSymbol_growth :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ z : E × E × E,
    ‖quarticSymbol z‖ ≤ C*(1+‖z‖)^d := by
  refine ⟨324,4,by norm_num,?_⟩
  rintro z
  let i := z.1; let j := z.2.1; let k := z.2.2; let l := -(i+j+k)
  let B := 3 * (1+‖z‖)
  have hi : ‖i‖ ≤ ‖z‖ := norm_fst_le z
  have hj : ‖j‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have hk : ‖k‖ ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
  have hB : ‖z‖ ≤ B := by dsimp [B]; linarith [norm_nonneg z]
  have hl : ‖l‖ ≤ B := by
    rw [show l = -(i+j+k) from rfl,norm_neg]
    calc ‖i+j+k‖ ≤ (‖i‖+‖j‖)+‖k‖ := (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
         _ ≤ B := by dsimp [B]; linarith
  have ha := boundA (hi.trans hB) (hj.trans hB)
  have hs := boundS (hi.trans hB) (hj.trans hB)
  have ht := boundT (hi.trans hB) (hj.trans hB)
  have ha' := boundA (hk.trans hB) hl
  have hs' := boundS (hk.trans hB) hl
  have hv := (abs_sub (sSymbol k l) (aSymbol k l)).trans (add_le_add hs' ha')
  have h1 := mul_le_mul ht hv (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hs hs' (abs_nonneg _) (sq_nonneg B)
  have h3 := mul_le_mul ha ha' (abs_nonneg _) (sq_nonneg B)
  let U := tSymbol i j * (sSymbol k l-aSymbol k l)/2
  let V := sSymbol i j * sSymbol k l/4
  let W := aSymbol i j * aSymbol k l/12
  change ‖((U+V+W:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  calc |U+V+W| ≤ |U|+|V|+|W| := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
       _ ≤ 4*B^4 := by
         dsimp [U,V,W]
         rw [abs_div,abs_div,abs_div,abs_mul,abs_mul,abs_mul]
         norm_num
         nlinarith only [h1,h2,h3,sq_nonneg (B^2)]
       _ = _ := by unfold B; ring
end WolffQuartic
