import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.BudgetedSplit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Recursion

/-! # Uniform control of radius and separation through all split levels -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Fixed integer parameters shared by every node of the real-root recursion. -/
structure NeffRecursionBudget where
  /-- Degree of the initial squarefree polynomial. -/
  initialDegree : ℕ
  /-- Fixed power-of-two cap. -/
  radiusBits : ℕ
  /-- Fixed clearance exponent for the rational splitting points. -/
  clearanceBits : ℕ
  /-- Per-node perturbation exponent. -/
  matchingBits : ℕ

/-- The arithmetic parameters at a node use its own degree. -/
def NeffRecursionBudget.atDegree (b : NeffRecursionBudget) (degree : ℕ) : NeffPanelBudget :=
  ⟨degree, b.clearanceBits, b.radiusBits, b.matchingBits⟩

/-- A fixed approximation error at each level. -/
noncomputable def NeffRecursionBudget.error (b : NeffRecursionBudget) : ℝ :=
  (1 / 2 : ℝ) ^ b.matchingBits

/-- Bound radius drift by the amount of degree lost from the root. -/
noncomputable def NeffRecursionBudget.nodeRadius (b : NeffRecursionBudget)
    (initial : ℝ) (degree : ℕ) : ℝ :=
  initial + (↑(b.initialDegree - degree) : ℝ) * b.error

/-- Bound separation loss by twice the radius drift. -/
noncomputable def NeffRecursionBudget.nodeSeparation (b : NeffRecursionBudget)
    (initial : ℝ) (degree : ℕ) : ℝ :=
  initial - 2 * (↑(b.initialDegree - degree) : ℝ) * b.error

/-- The bounds that the rational splitting recursion preserves. -/
structure NeffRecursionBudget.Valid (b : NeffRecursionBudget) (radius separation : ℝ)
    (p : ℚ[X]) : Prop where
  /-- The node's degree fits the index bank. -/
  degree_le : p.natDegree ≤ b.initialDegree
  /-- The leading coefficient is exactly one. -/
  monic : p.Monic
  /-- Roots are simple in the complexification. -/
  separable : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable
  /-- Every root fits the radius envelope for the node's degree. -/
  bounded : ∀ z, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).IsRoot z →
    ‖z‖ ≤ b.nodeRadius radius p.natDegree
  /-- Distinct roots retain a common positive distance. -/
  separated : ∀ z w, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).IsRoot z →
    ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).IsRoot w → z ≠ w →
      b.nodeSeparation separation p.natDegree ≤ ‖z - w‖

/-- Split using the common parameters and the current polynomial degree. -/
noncomputable def NeffRecursionBudget.split (b : NeffRecursionBudget) (p : ℚ[X]) : ℚ[X] × ℚ[X] :=
  (b.atDegree p.natDegree).split p

/-- The radius envelope increases by at least one perturbation at every
strict degree drop. -/
theorem NeffRecursionBudget.radius_step (b : NeffRecursionBudget) (radius : ℝ)
    {child degree : ℕ} (hdeg : degree ≤ b.initialDegree) (hchild : child < degree) :
    b.nodeRadius radius degree + b.error ≤ b.nodeRadius radius child := by
  have h : ((b.initialDegree - degree : ℕ) : ℝ) + 1 ≤ (↑(b.initialDegree - child) : ℝ) := by
    exact_mod_cast (show b.initialDegree - degree + 1 ≤ b.initialDegree - child by omega)
  have he : 0 ≤ b.error := by unfold NeffRecursionBudget.error; positivity
  unfold NeffRecursionBudget.nodeRadius
  nlinarith [mul_le_mul_of_nonneg_right h he]

/-- The separation envelope decreases by at least twice the perturbation. -/
theorem NeffRecursionBudget.separation_step (b : NeffRecursionBudget) (separation : ℝ)
    {child degree : ℕ} (hdeg : degree ≤ b.initialDegree) (hchild : child < degree) :
    b.nodeSeparation separation child ≤ b.nodeSeparation separation degree - 2 * b.error := by
  have h : ((b.initialDegree - degree : ℕ) : ℝ) + 1 ≤ (↑(b.initialDegree - child) : ℝ) := by
    exact_mod_cast (show b.initialDegree - degree + 1 ≤ b.initialDegree - child by omega)
  have he : 0 ≤ b.error := by unfold NeffRecursionBudget.error; positivity
  unfold NeffRecursionBudget.nodeSeparation
  nlinarith [mul_le_mul_of_nonneg_right h he]

/-- One uniform logarithmic depth suffices for the 23/24 degree reduction. -/
theorem neffRecursionDepth_budget (n : ℕ) :
    (23 / 24 : ℝ) ^ (24 * (n.log2 + 1)) * n < 2 := by
  let q := n.log2 + 1
  have h₀ : (n : ℝ) < (2 : ℝ) ^ q := by exact_mod_cast Nat.lt_log2_self (n := n)
  have h₁ : (23 / 24 : ℝ) ^ (24 : ℕ) ≤ 1 / 2 := by norm_num
  rw [pow_mul]
  calc
    _ ≤ (1 / 2 : ℝ) ^ q * n := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
    _ < (1 / 2 : ℝ) ^ q * 2 ^ q := mul_lt_mul_of_pos_left h₀ (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
    _ < 2 := by norm_num

end PolynomialSystems
