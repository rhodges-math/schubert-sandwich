import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! # Grid indices and clipped interval offsets

For a rational interval and a positive grid spacing, the first permitted index is
the nonnegative ceiling of the scaled lower endpoint. Subtracting this index gives
an offset bounded by the interval width divided by the spacing.
-/

namespace Sandwich

/-- The first nonnegative index whose grid point is at least the lower endpoint. -/
def firstGridIndex (base step lower : ℚ) : ℕ := ⌈(lower - base) / step⌉₊

/-- Grid point using the first center as the base. -/
def indexedGridPoint (base step : ℚ) (index : ℕ) : ℚ := base + index * step

/-- Comparison with the first index is equivalent to the corresponding lower bound. -/
theorem firstGridIndex_le_iff {base step lower : ℚ} (hstep : 0 < step) (index : ℕ) :
    firstGridIndex base step lower ≤ index ↔ lower ≤ indexedGridPoint base step index := by
  rw [firstGridIndex, Nat.ceil_le, div_le_iff₀ hstep, indexedGridPoint]
  constructor <;> intro h <;> linarith

/-- The offset from the first nonnegative grid index above the lower endpoint. -/
def gridOffset (base step lower : ℚ) (index : ℕ) : ℕ :=
  index - firstGridIndex base step lower

/-- The lower-endpoint index plus the offset recovers any covered grid index. -/
theorem add_gridOffset {base step lower : ℚ} (hstep : 0 < step) {index : ℕ}
    (hlo : lower ≤ indexedGridPoint base step index) :
    firstGridIndex base step lower + gridOffset base step lower index = index :=
  Nat.add_sub_of_le ((firstGridIndex_le_iff hstep index).mpr hlo)

/-- The spacing multiplied by an offset is bounded by the interval width. -/
theorem gridOffset_mul_le {base step lower upper : ℚ} (hstep : 0 < step) {index : ℕ}
    (hlo : lower ≤ indexedGridPoint base step index)
    (hhi : indexedGridPoint base step index ≤ upper) :
    (gridOffset base step lower index : ℚ) * step ≤ upper - lower := by
  have hi := (firstGridIndex_le_iff hstep index).mpr hlo
  have hfirst := (firstGridIndex_le_iff (base := base) (lower := lower) hstep
    (firstGridIndex base step lower)).mp le_rfl
  rw [gridOffset, Nat.cast_sub hi]
  unfold indexedGridPoint at hfirst hhi
  nlinarith

/-- A strict width bound gives the required number of bits for a grid offset. -/
theorem gridOffset_lt_pow {base step lower upper : ℚ} (hstep : 0 < step) {index bits : ℕ}
    (hlo : lower ≤ indexedGridPoint base step index)
    (hhi : indexedGridPoint base step index ≤ upper)
    (hwidth : upper - lower < ((2 ^ bits : ℕ) : ℚ) * step) :
    gridOffset base step lower index < 2 ^ bits := by
  have hoffset := (gridOffset_mul_le hstep hlo hhi).trans_lt hwidth
  by_contra! hrev
  have hcast : ((2 ^ bits : ℕ) : ℚ) ≤ gridOffset base step lower index := by
    exact_mod_cast hrev
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hcast hstep.le)) hoffset

/-- A rational ceiling clipped at zero uses an unsigned quotient of the positive numerator. -/
theorem natCeil_int_div {a : ℤ} {b : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / (b : ℚ)⌉₊ = (a.toNat + b - 1) / b := by
  rw [← Nat.ceilDiv_eq_add_pred_div]
  apply eq_of_forall_ge_iff
  intro k
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [Nat.ceil_le, ceilDiv_le_iff_le_mul hb, div_le_iff₀ hbq, mul_comm (k : ℚ),
    ← Nat.cast_mul, Int.toNat_le]
  norm_cast

end Sandwich
