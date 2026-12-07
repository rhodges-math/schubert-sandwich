import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order

/-! # Restricting sign tables to their nonzero columns

The discarded atoms have zero mass. Extending a vector by zero shows
that the restricted table has the same query answers and full column
rank whenever the original one did.
-/

namespace PolynomialSystems

open Finset Matrix

variable {I J : Type*} [Fintype J] {keep : J → Prop} [DecidablePred keep]

/-- Extend a vector on the selected columns by zero on discarded columns. -/
def extendQueryColumns (v : { j // keep j } → ℚ) (j : J) : ℚ :=
  if h : keep j then v ⟨j, h⟩ else 0

omit [Fintype J] in
/-- Extending a vector by zero outside the retained columns is injective. -/
theorem extendQueryColumns_injective :
    Function.Injective (extendQueryColumns (keep := keep)) := by
  intro v w h
  funext j
  simpa [extendQueryColumns, j.property] using congrFun h j.val

/-- Zero columns contribute no term to a product with the vector. -/
theorem mulVec_extendQueryColumns (A : Matrix I J ℚ) (v : { j // keep j } → ℚ) :
    A.mulVec (extendQueryColumns v) = (A.submatrix id Subtype.val).mulVec v := by
  classical
  funext i
  change (∑ j : J, A i j * extendQueryColumns v j) = ∑ j : { j // keep j }, A i j * v j
  let S := Finset.univ.filter keep
  calc
    _ = ∑ j ∈ S, A i j * extendQueryColumns v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : ¬keep j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [extendQueryColumns, dite_eq_right h, mul_zero]
    _ = ∑ j : {j // keep j}, A i j.val * extendQueryColumns v j.val :=
      Finset.sum_subtype S (fun j => by simp [S]) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [extendQueryColumns, dite_eq_left j.property]

/-- Dropping columns preserves full column rank. -/
theorem restrictQueryColumns_mulVec_injective (A : Matrix I J ℚ)
    (hA : Function.Injective A.mulVec) :
    Function.Injective (A.submatrix id (fun j : { j // keep j } => j.val)).mulVec := by
  intro v w h
  apply extendQueryColumns_injective
  apply hA
  simpa only [mulVec_extendQueryColumns] using h

end PolynomialSystems
