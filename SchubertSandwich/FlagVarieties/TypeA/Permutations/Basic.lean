import Mathlib.GroupTheory.Perm.Fin

/-! # Finite permutations and descents -/

namespace Schubert

/-- Permutations of `Fin n`. -/
abbrev FinPermutation (n : ℕ) := Equiv.Perm (Fin n)

namespace FinPermutation

variable {n : ℕ}

/-- A descent at position `i`; the existential position is its successor.
The final position consequently cannot be a descent. -/
def HasDescent (w : FinPermutation n) (i : Fin n) : Prop :=
  ∃ j : Fin n, j.1 = i.1 + 1 ∧ w j < w i


/-- Inversions, represented by ordered pairs of positions. -/
def inversionSet (w : FinPermutation n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w p.2 < w p.1

/-- Coxeter length in type `A`, defined as the number of inversions. -/
def length (w : FinPermutation n) : ℕ :=
  w.inversionSet.card

/-- An increasing pair of positions is an inversion precisely when its values occur in
decreasing order. -/
@[simp]
theorem mem_inversionSet_iff (w : FinPermutation n) (i j : Fin n) :
    (i, j) ∈ w.inversionSet ↔ i < j ∧ w j < w i := by
  simp [inversionSet]

end FinPermutation

end Schubert
