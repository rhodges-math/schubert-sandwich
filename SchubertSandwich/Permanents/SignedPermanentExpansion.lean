import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permanent expansion at the first column

Decomposing a permutation by the image of its first element gives a permanent expansion.
The remaining row indices are obtained by swapping the selected row with the first row.
-/

namespace Permanents

open Equiv Finset

/-- Expanding the first column leaves the other rows in the swap-induced order. -/
theorem permanent_expand_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix.permanent A = ∑ p : Fin (n + 1), A p 0 * Matrix.permanent
      (A.submatrix (fun i : Fin n => Equiv.swap 0 p i.succ) Fin.succ) := by
  calc
    Matrix.permanent A = ∑ p : Fin (n + 1) × Equiv.Perm (Fin n),
        ∏ i, A (Equiv.Perm.decomposeFin.symm p i) i := by
      exact (Equiv.Perm.decomposeFin.symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.permanent, Finset.mul_sum]
      rfl

end Permanents
