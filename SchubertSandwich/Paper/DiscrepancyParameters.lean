import SchubertSandwich.Paper.Parameters
import Mathlib.Tactic.Positivity

/-! # The least mesh exponent for discrepancy descriptions

The dyadic mesh bounds and the half-exponent saving are monotone integer conditions.
Their least simultaneous solution is a maximum of the mesh bound and twice the saving budget.
-/

namespace Sandwich

/-- The source exponent is bounded by precisely the mesh and description conditions. -/
theorem sourcePrecision_le_iff (n s p : ℕ) :
    sourcePrecision n s ≤ p ↔
      5 ≤ p ∧ Nat.clog 2 (100 * n) ≤ p ∧
        1000 * coordinateDimension n * (coverBound n + 1) ≤ 2 ^ p ∧
          s + descriptionOverhead n +
            coordinateDimension n * (Nat.clog 2 (100 * n) - 1) ≤ p / 2 := by
  have hlog : Nat.clog 2 (1000 * coordinateDimension n * (coverBound n + 1)) ≤ p ↔
      1000 * coordinateDimension n * (coverBound n + 1) ≤ 2 ^ p :=
    Nat.clog_le_iff_le_pow (by decide)
  unfold sourcePrecision meshBasePrecision
  rw [max_le_iff, max_le_iff, max_le_iff, hlog]
  omega

/-- The chosen exponent meets every source-mesh and description-saving restriction. -/
theorem sourcePrecision_admissible (n s : ℕ) :
    5 ≤ sourcePrecision n s ∧
      Nat.clog 2 (100 * n) ≤ sourcePrecision n s ∧
        1000 * coordinateDimension n * (coverBound n + 1) ≤ 2 ^ sourcePrecision n s ∧
          s + descriptionOverhead n +
            coordinateDimension n * (Nat.clog 2 (100 * n) - 1) ≤ sourcePrecision n s / 2 :=
  (sourcePrecision_le_iff n s _).mp le_rfl

/-- The source mesh has at least five binary fractional digits. -/
theorem sourcePrecision_ge_five (n s : ℕ) : 5 ≤ sourcePrecision n s :=
  (sourcePrecision_admissible n s).1

/-- At positive rank the offset guard uses at least one bit. -/
theorem compressionOverhead_pos {n : ℕ} (hn : 0 < n) : 0 < compressionOverhead n := by
  have hd : 0 < coordinateDimension n := by unfold coordinateDimension; positivity
  have hf : 0 < slabWidthFactor n := by unfold slabWidthFactor; positivity
  exact Nat.clog_pos (by decide) (by omega)

/-- The description overhead contains a guard bit for each coordinate and a sign. -/
theorem descriptionOverhead_ge_dimension {n : ℕ} (hn : 0 < n) :
    coordinateDimension n + 1 ≤ descriptionOverhead n := by
  have h := Nat.le_mul_of_pos_right (coordinateDimension n) (compressionOverhead_pos hn)
  unfold descriptionOverhead
  omega

end Sandwich
