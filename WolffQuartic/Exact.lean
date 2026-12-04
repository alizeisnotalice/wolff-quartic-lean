import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact finite Fourier arithmetic for the translated Wolff profile. -/
namespace WolffQuartic

/-- Coordinates in the basis 1, √2, √5, √2√5. -/
structure Radical where
  one : ℤ
  two : ℤ
  five : ℤ
  ten : ℤ
  deriving DecidableEq, Repr

namespace Radical
def int (n : ℤ) : Radical := ⟨n,0,0,0⟩
def add (a b : Radical) : Radical :=
  ⟨a.one+b.one, a.two+b.two, a.five+b.five, a.ten+b.ten⟩
def scale (n : ℤ) (a : Radical) : Radical :=
  ⟨n*a.one,n*a.two,n*a.five,n*a.ten⟩
def mul (a b : Radical) : Radical :=
  ⟨a.one*b.one + 2*a.two*b.two + 5*a.five*b.five + 10*a.ten*b.ten,
   a.one*b.two + a.two*b.one + 5*(a.five*b.ten+a.ten*b.five),
   a.one*b.five + a.five*b.one + 2*(a.two*b.ten+a.ten*b.two),
   a.one*b.ten + a.ten*b.one + a.two*b.five + a.five*b.two⟩
noncomputable def eval (a : Radical) : ℝ :=
  a.one + a.two * Real.sqrt 2 + a.five * Real.sqrt 5 + a.ten * Real.sqrt 2 * Real.sqrt 5

@[simp] theorem eval_int (n : ℤ) : (int n).eval = n := by simp [eval,int]
@[simp] theorem eval_add (a b : Radical) : (add a b).eval = a.eval + b.eval := by
  simp only [eval,add,Int.cast_add]; ring
@[simp] theorem eval_scale (n : ℤ) (a : Radical) : (scale n a).eval = n * a.eval := by
  simp only [eval,scale,Int.cast_mul]; ring
@[simp] theorem eval_mul (a b : Radical) : (mul a b).eval = a.eval*b.eval := by
  simp only [eval,mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring
def sum : List Radical → Radical
  | [] => int 0
  | x :: xs => add x (sum xs)
@[simp] theorem eval_sum (xs : List Radical) :
    (sum xs).eval = (xs.map eval).sum := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih]
end Radical

abbrev Freq := ℤ × ℤ
def sqLen (p : Freq) : ℤ := p.1^2+p.2^2
def dotFreq (k l : Freq) : ℤ := k.1*l.1+k.2*l.2

/-- Exact lookup on the input and pair-sum shells. The domain check is proved below. -/
def lengthTable (p : Freq) : Radical := match sqLen p with
  | 0 => .int 0
  | 1 => .int 1
  | 2 => ⟨0,1,0,0⟩
  | 4 => .int 2
  | 5 => ⟨0,0,1,0⟩
  | 8 => ⟨0,2,0,0⟩
  | 9 => .int 3
  | 10 => ⟨0,0,0,1⟩
  | 16 => .int 4
  | 20 => ⟨0,0,2,0⟩
  | _ => .int 0

def modes : List (Freq × ℤ) :=
  [((1,0),16), ((-1,0),16), ((0,1),2), ((0,-1),2),
   ((2,1),-1), ((-2,-1),-1), ((2,-1),-1), ((-2,1),-1)]
def pairs := modes.flatMap fun k => modes.map fun l => (k,l)
abbrev ModePair := (Freq × ℤ) × (Freq × ℤ)
def pairFreq (u : ModePair) : Freq := u.1.1 + u.2.1
def shells : List ℤ := [0,1,2,4,5,8,9,10,16,20]
theorem mode_shells : ∀ k ∈ modes, sqLen k.1 ∈ shells := by decide
theorem pair_shells : ∀ u ∈ pairs, sqLen (pairFreq u) ∈ shells := by decide

theorem lengthTable_correct (p : Freq) (h : sqLen p ∈ shells) :
    (lengthTable p).eval = Real.sqrt (sqLen p) := by
  simp only [shells,List.mem_cons,List.not_mem_nil,or_false] at h
  have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rcases h with h|h|h|h|h|h|h|h|h|h <;>
    simp [lengthTable,h,Radical.eval,Radical.int,h10] <;>
    norm_num [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20),
      Real.sqrt_nonneg 2,Real.sqrt_nonneg 5,Real.sqrt_nonneg 8,Real.sqrt_nonneg 20]

structure Block where
  a : Radical  -- (Λf)²
  s : Radical  -- |∇f|²
  t : Radical  -- Λ(f Λf) + f Δf
  deriving DecidableEq, Repr

/-- Unnormalized ordered pair contribution; the Fourier coefficients are k.2/32. -/
def pairBlock (u : ModePair) : Block := Id.run do
  let k := u.1.1
  let l := u.2.1
  let w := u.1.2*u.2.2
  return ⟨.scale w (.mul (lengthTable k) (lengthTable l)), .int (-w * dotFreq k l),
    .scale w (.add (.mul (lengthTable (k+l)) (lengthTable l)) (.int (-sqLen l)))⟩

/-- Twelve times the quartic polarization at the two quadratic blocks. -/
def contract (x y : Block) : Radical :=
  .add (.scale 6 (.mul x.t (.add y.s (.scale (-1) y.a))))
    (.add (.scale 3 (.mul x.s y.s)) (.mul x.a y.a))

def resonances (u : ModePair) := pairs.filter fun v => decide (pairFreq u + pairFreq v = 0)
def numerator : Radical := .sum (pairs.map fun u =>
  .sum ((resonances u).map fun v => contract (pairBlock u) (pairBlock v)))
noncomputable def finiteQuartic : ℝ := numerator.eval / (12 * 32^4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem numerator_exact : numerator = ⟨224448,-395520,148800,-768⟩ := by decide

theorem quartic_closed_form : finiteQuartic =
    (1169 + 775 * Real.sqrt 5 - 2060 * Real.sqrt 2 - 4 * Real.sqrt 10) / 65536 := by
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [finiteQuartic,numerator_exact,h10]
  norm_num [Radical.eval]
  ring

theorem strict_negative : finiteQuartic < -(1:ℝ)/4096 := by
  rw [quartic_closed_form]
  have h2 : (1414:ℝ)/1000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5 : Real.sqrt 5 < (2237:ℝ)/1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h10 : (3162:ℝ)/1000 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- No three input modes add to zero (the sum of their coordinate parities is odd). -/
theorem no_cubic_resonance : ∀ k ∈ modes, ∀ u ∈ pairs, k.1 + pairFreq u ≠ 0 := by decide
end WolffQuartic
