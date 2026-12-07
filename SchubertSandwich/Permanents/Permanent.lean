import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

/-! # Permanents and zero-one perfect matchings

The permanent is the sum of the weights of all permutation matchings. For a zero-one
matrix, it counts the permutations supported on its true entries.
-/

open Matrix
open scoped BigOperators

namespace Permanents

/-- The permanent of a finite square matrix over a commutative semiring. -/
abbrev permanent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) : R := Matrix.permanent A

/-- The row-indexed permutation formula for the permanent. -/
theorem permanent_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) :
    permanent A = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  simpa only [Matrix.permanent, Matrix.transpose_apply] using
    (Matrix.permanent_transpose A).symm

/-- The permanent of a zero-one matrix, with Boolean true interpreted as one. -/
def permanent01 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Bool) : ℕ :=
  permanent (fun i j => if A i j then 1 else 0 : Matrix ι ι ℕ)

/-- A perfect matching is a permutation all of whose selected entries are true. -/
abbrev PerfectMatching {ι : Type*} (A : Matrix ι ι Bool) :=
  {σ : Equiv.Perm ι // ∀ i, A i (σ i) = true}

/-- A zero-one permanent is the cardinality of its finite perfect-matching type. -/
theorem permanent01_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Bool) : permanent01 A = Fintype.card (PerfectMatching A) := by
  classical
  change permanent (fun i j : ι => if A i j then (1 : ℕ) else 0) = _
  rw [permanent_eq_sum (fun i j : ι => if A i j then (1 : ℕ) else 0)]
  simp only [Fintype.prod_boole]
  rw [Fintype.card_subtype]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]

/-- An all-zero row prevents every perfect matching. -/
theorem permanent01_eq_zero_of_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Bool) (i : ι) (hi : ∀ j, A i j = false) : permanent01 A = 0 := by
  rw [permanent01_eq_card, Fintype.card_eq_zero_iff]
  exact ⟨fun σ => Bool.false_ne_true ((hi (σ.val i)).symm.trans (σ.property i))⟩

end Permanents
