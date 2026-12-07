import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Forcing an edge by its row or column

A matching containing a specified edge uses both its source column and target row. Replacing either
that row or that column by the corresponding unit vector therefore gives the same permanent.
-/

namespace Permanents

open Finset

/-- Forcing one edge of a permanent can be expressed by its row or its column. A permutation
contributes on either side exactly when it uses that edge. -/
theorem permanent_forceRow_eq_forceCol {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target source : ι) :
    Matrix.permanent (A.updateRow target (fun j => if j = source then 1 else 0)) =
      Matrix.permanent (A.updateCol source (fun i => if i = target then 1 else 0)) := by
  unfold Matrix.permanent
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ source = target
  · apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = source
    · subst j
      simp only [h, Matrix.updateRow_self, Matrix.updateCol_self]
    · have hr : σ j ≠ target := fun he => hj (σ.injective (he.trans h.symm))
      rw [Matrix.updateRow_ne hr, Matrix.updateCol_ne hj]
  · have hpre : σ.symm target ≠ source := by
      intro he
      exact h (by rw [← he, Equiv.apply_symm_apply])
    let B := A.updateRow target (fun j => if j = source then 1 else 0)
    let C := A.updateCol source (fun i => if i = target then 1 else 0)
    have hb : B (σ (σ.symm target)) (σ.symm target) = 0 := by
      simp only [B, Equiv.apply_symm_apply, Matrix.updateRow_self, ite_eq_right hpre]
    have hc : C (σ source) source = 0 := by
      simp only [C, Matrix.updateCol_self, ite_eq_right h]
    change (∏ j, B (σ j) j) = ∏ j, C (σ j) j
    exact (Finset.prod_eq_zero (f := fun j => B (σ j) j) (Finset.mem_univ _) hb).trans
      (Finset.prod_eq_zero (f := fun j => C (σ j) j) (Finset.mem_univ _) hc).symm

end Permanents
