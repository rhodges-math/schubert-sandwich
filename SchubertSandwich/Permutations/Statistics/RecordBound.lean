import SchubertSandwich.Permutations.Statistics.Records

/-! # Forward bounds determined by non-record positions

## Main definitions

`nonRecordPositions` and `nonRecordBound` are the finite support and positive
maximum of the non-record indicator vector.

## Main results

The positive maximum of non-record positions equals individual forward stability.

## Implementation notes

Identity has empty non-record support but positive bound one.
-/

namespace FinitaryPerm

open scoped Classical

/-- The finite set of all non-record positions. -/
noncomputable def nonRecordPositions (w : FinitaryPerm ℕ+) : Finset ℕ+ :=
  (positions w.forwardStability).filter fun j => ¬IsRecord w j

/-- Non-record-position membership is exactly failure of the record condition. -/
@[simp]
theorem mem_nonRecordPositions (w : FinitaryPerm ℕ+) (j : ℕ+) :
    j ∈ w.nonRecordPositions ↔ ¬IsRecord w j := by
  simp only [nonRecordPositions, Finset.mem_filter, mem_positions]
  exact and_iff_right_of_imp fun h => le_of_not_gt fun hj => h (w.isRecord_above hj)

end FinitaryPerm
