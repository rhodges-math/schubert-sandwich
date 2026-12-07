import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Logic.Equiv.Set

/-!
# Permanent minors with different column enumerations

Two injective enumerations of the same columns differ by a finite permutation. Their square
submatrices therefore have the same permanent, independently of the order used to delete columns.
-/

noncomputable section

namespace Permanents

/-- Independent equivalences of the row and column types preserve a permanent. -/
theorem permanent_reindex {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : Matrix κ κ R)
    (rows cols : ι ≃ κ) : Matrix.permanent (A.submatrix rows cols) = Matrix.permanent A := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.equivCongr cols rows)
  intro permutation
  apply Fintype.prod_equiv cols
  intro index
  simp only [Matrix.submatrix, Matrix.of_apply, Equiv.equivCongr_apply_apply,
    Equiv.symm_apply_apply]

/-- Injective column enumerations of the same range give the same square permanent. -/
theorem permanent_cols_same_range {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι κ R) (first second : ι → κ)
    (hfirst : Function.Injective first) (hsecond : Function.Injective second)
    (hrange : Set.range first = Set.range second) :
    Matrix.permanent (fun i j => A i (first j)) =
      Matrix.permanent (fun i j => A i (second j)) := by
  let rangeEquiv : Set.range second ≃ Set.range first :=
    { toFun := fun value => ⟨value.val, by rw [hrange]; exact value.property⟩
      invFun := fun value => ⟨value.val, by rw [← hrange]; exact value.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let order : Equiv.Perm ι := ((Equiv.ofInjective second hsecond).trans rangeEquiv).trans
    (Equiv.ofInjective first hfirst).symm
  have horder (j : ι) : first (order j) = second j :=
    Equiv.apply_ofInjective_symm hfirst _
  have hmatrix : (fun i j => A i (second j)) =
      Matrix.submatrix (fun i j => A i (first j)) id order := by
    funext i j
    exact congrArg (A i) (horder j).symm
  rw [hmatrix]
  exact (Matrix.permanent_permute_rows order (fun i j => A i (first j))).symm

end Permanents
