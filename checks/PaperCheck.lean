import LeanTheoremAudit
import WolffQuartic

open MeasureTheory Filter WolffQuartic
open scoped RealInnerProductSpace Gradient ContDiff Topology
noncomputable section
abbrev H (m : ℕ) := EuclideanSpace ℝ (Fin m)
def U {m} (f : H m → ℝ) (x : H m) :=
  derivWithin (fun t : ℝ => extension f t x) (Set.Ici 0) 0
def L {m} (f g : H m → ℝ) :=
  ∫ x, 12 * U g x * (‖∇ f x‖^2 - U f x^2) + 24 * ⟪∇ f x, ∇ g x⟫ * U f x
def C {m} (f : H m → ℝ) :=
  ∫ x, U f x ^ 3 - 3 * ‖∇ f x‖ ^ 2 * U f x
def V {m} (f : H m → ℝ) :=
  ∫ x, 12 * f x * ‖∇ f x‖^2 * laplaceX f x +
    24 * f x * U f x * ⟪∇ f x, ∇ (U f) x⟫ +
    6 * (‖∇ f x‖^2 - U f x ^ 2) * (2 * U (fun y => f y * U f y) x) +
    2 * U f x ^ 4 + 12 * ‖∇ f x‖^2 * U f x ^ 2 + 6 * (‖∇ f x‖^2)^2

def positiveTest : Prop := ∀ {m : ℕ}, 2 ≤ m → ∀ {f : H m → ℝ},
  ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 →
  ∃ g : H m → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ 0 < L f g
def testLimit : Prop := ∀ {m : ℕ}, 0 < m → ∀ {f : H m → ℝ},
  ContDiff ℝ ∞ f → HasCompactSupport f →
  Tendsto (fun R : ℝ => L f (CompactFeedback.quadraticTest R)) atTop
    (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * (-U f x)))
def negativeProfile : Prop := ∀ {m : ℕ}, 2 ≤ m →
  ∃ f : H m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
    Function.Odd f ∧ C f = 0 ∧ V f < 0
def margin : Prop := finiteQuartic < -(1:ℝ) / 4096
def bothQuestions : Prop := ∀ {m : ℕ}, 2 ≤ m →
  (∀ f : H m → ℝ, f ≠ 0 → HasCompactSupport f → ContDiff ℝ ∞ f → C f = 0 →
    ∃ g : H m → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ L f g ≠ 0) ∧
  (∃ f : H m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
    Function.Odd f ∧ C f = 0 ∧ V f < 0)
#check @WolffQuartic.lvv_conjectures
#audit_theorem WolffQuartic.exists_positive_originalFeedback against positiveTest
#audit_theorem WolffQuartic.tendsto_originalFeedback_quadratic against testLimit
#audit_theorem WolffQuartic.lvv_secondConjecture against negativeProfile
#audit_theorem WolffQuartic.strict_negative against margin
#audit_theorem WolffQuartic.lvv_conjectures against bothQuestions

def fullLimit : Prop := ∀ {m : ℕ}, 2 ≤ m → ∀ {f φ : H m → ℝ},
  ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  (∀ x y, ‖x‖ = ‖y‖ → φ x = φ y) →
  (∀ x, ‖x‖ ≤ 1 → φ x = ‖x‖^2 / 2) →
  Tendsto (fun R : ℝ => L f (fun x => R^2 * φ (R⁻¹ • x))) atTop
       (𝓝 (12 * ((m : ℝ) - 1) * ∫ x, f x * (-U f x))) ∧
  0 < 12 * ((m : ℝ) - 1) * ∫ x, f x * (-U f x)
def rightDerivative : Prop := ∀ {m : ℕ} {f : H m → ℝ},
  ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x : H m,
    HasDerivWithinAt (fun t => extension f t x) (U f x) (Set.Ici 0) 0
def cubicIntegrable : Prop := ∀ {m : ℕ} {f : H m → ℝ},
  ContDiff ℝ ∞ f → HasCompactSupport f →
  Integrable (fun x => U f x ^ 3 - 3 * ‖∇ f x‖ ^ 2 * U f x)
def negativeProfileFull : Prop := ∀ {m : ℕ}, 2 ≤ m →
  ∃ f : H m → ℝ, f ≠ 0 ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Function.Odd f ∧
    (∀ x, HasDerivWithinAt (fun t => extension f t x) (U f x) (Set.Ici 0) 0) ∧
    Integrable (fun x => U f x ^ 3 - 3 * ‖∇ f x‖ ^ 2 * U f x) ∧ C f = 0 ∧ V f < 0
#audit_theorem WolffQuartic.radialFeedback_limit_pos against fullLimit
#audit_theorem WolffQuartic.hasDerivWithinAt_upwardTrace against rightDerivative
#audit_theorem WolffQuartic.primaryCubic_integrable against cubicIntegrable
#audit_theorem WolffQuartic.lvv_secondConjecture_integrable against negativeProfileFull
