import WolffQuartic.Exact

/-!
A separate check of the printed table after (6). Each radical is recorded
in the basis 1, sqrt 2, sqrt 5, sqrt 10. All sums use the ordered Fourier
pairs in WolffQuartic.Exact, before division by the appropriate power of 32.
Run with lake env lean checks/Table.lean after lake build.
-/
namespace WolffQuartic.PaperTable

structure Row where
  p : Freq
  d : ℕ
  value : Block

def rows : List Row :=
  [⟨(0,0), 1, ⟨.int 540, .int 540, .int (-540)⟩⟩,
   ⟨(0,2), 2, ⟨.int 14, .int 2, ⟨-6,0,4,0⟩⟩⟩,
   ⟨(1,1), 4, ⟨⟨64,0,-32,0⟩, .int (-64), ⟨32,48,0,-16⟩⟩⟩,
   ⟨(2,0), 2, ⟨⟨256,0,-8,0⟩, .int (-264), ⟨272,0,-8,0⟩⟩⟩,
   ⟨(2,2), 4, ⟨⟨0,0,-4,0⟩, .int 4, ⟨12,-4,0,-4⟩⟩⟩,
   ⟨(3,1), 4, ⟨⟨0,0,-32,0⟩, .int 64, ⟨96,-80,0,-16⟩⟩⟩,
   ⟨(4,0), 2, ⟨.int 10, .int (-6), ⟨-10,0,8,0⟩⟩⟩,
   ⟨(4,2), 4, ⟨.int 5, .int (-5), .int 5⟩⟩]

def orbit (p : Freq) : List Freq :=
  [p, (-p.1,p.2), (p.1,-p.2), (-p.1,-p.2)].eraseDups

def atFrequency (p : Freq) : Block :=
  let terms := (pairs.filter fun u => decide (pairFreq u = p)).map pairBlock
  ⟨.sum (terms.map Block.a), .sum (terms.map Block.s), .sum (terms.map Block.t)⟩

def listed : List Freq := rows.flatMap fun r => orbit r.p

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The eight orbits partition the exact set of pair sums. -/
theorem cover_exact :
    rows.length = 8 ∧ listed.Nodup ∧
    (∀ u ∈ pairs, pairFreq u ∈ listed) ∧ (∀ p ∈ listed, p ∈ pairs.map pairFreq) := by
  decide

/-- Every printed multiplicity and all three coefficients at each signed frequency. -/
theorem table_exact :
    ∀ r ∈ rows, (orbit r.p).length = r.d ∧ ∀ p ∈ orbit r.p, atFrequency p = r.value := by
  decide

def rowTotal (r : Row) : Radical :=
  .scale (r.d : ℤ) (contract r.value r.value)

/-- The weighted sum from the printed table agrees with direct enumeration. -/
theorem table_total : Radical.sum (rows.map rowTotal) = numerator := by
  rw [numerator_exact]
  decide

/-- In the units of the numerator of (7), the three nonzero contributions
to the sqrt 2 coefficient are -1088, -12 and -960. The common factor in
this unnormalized integer calculation is 12 * 32^4 / 65536 = 192. -/
theorem sqrt_two_by_row :
    (rows.map fun r => (rowTotal r).two) =
      ([0,0,-1088,0,-12,-960,0,0] : List ℤ).map (fun c => 192 * c) := by
  decide

/-- Replacing the four weights -1 by -s multiplies a resonant term by s
once per occurrence of a mode with first coordinate of absolute value 2. -/
def marked (k : Freq) : ℕ := if k.1.natAbs = 2 then 1 else 0
def count (u : ModePair) := marked u.1.1 + marked u.2.1
def linearNumerator : Radical := .sum (pairs.map fun u =>
  .sum (((resonances u).filter fun v => decide (count u + count v = 1)).map
    fun v => contract (pairBlock u) (pairBlock v)))

theorem linear_exact : linearNumerator = ⟨-147456,-73728,0,73728⟩ := by decide

theorem linear_value :
    linearNumerator.eval / (12 * 32^4) =
      3 / 512 * (Real.sqrt 10 - Real.sqrt 2 - 2) := by
  have h : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [linear_exact]
  norm_num [Radical.eval]
  rw [← h]
  ring

theorem linear_negative : linearNumerator.eval / (12 * 32^4) < 0 := by
  rw [linear_value]
  have h2 : (1414:ℝ)/1000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h10 : Real.sqrt 10 < (3163:ℝ)/1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

#print axioms cover_exact
#print axioms table_exact
#print axioms table_total
#print axioms sqrt_two_by_row
#print axioms linear_exact
#print axioms linear_value
#print axioms linear_negative
#print axioms WolffQuartic.quartic_closed_form
#print axioms WolffQuartic.strict_negative

end WolffQuartic.PaperTable
