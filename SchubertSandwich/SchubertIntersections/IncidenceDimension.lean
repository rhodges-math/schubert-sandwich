import SchubertSandwich.SchubertIntersections.UpperCoordinates
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BalancedWordLengths

/-!
# Dimensions of the cell incidence coordinates

Upper triangular entries consist of a longest-permutation inversion set and
a diagonal. Thus a balanced triple of cell dimensions, together with the two
Borel factors, has exactly the dimension of the pair of matrix parameters.
-/

noncomputable section

namespace SchubertIntersections

open Schubert

/-- Separate the strict upper entries from the diagonal entries. -/
def upperIndexEquiv (n : ℕ) :
    UpperIndex n ≃ CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) ⊕ Fin n where
  toFun p := if h : p.val.1 < p.val.2 then
    Sum.inl ⟨p.val, by
      rw [FinPermutation.inversionSet_revPerm]
      simpa only [FinPermutation.increasingPairs, Finset.mem_filter,
        Finset.mem_univ, true_and] using h⟩ else Sum.inr p.val.1
  invFun p := match p with
    | Sum.inl q => ⟨q.val, ((FinPermutation.mem_inversionSet_iff _ _ _).mp q.prop).1.le⟩
    | Sum.inr i => ⟨(i, i), le_rfl⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases hlt : i < j
    · simp only [hlt, dite_true]
    · have heq : i = j := le_antisymm hij (not_lt.mp hlt)
      subst j
      simp only [lt_self_iff_false, dite_false]
  right_inv p := by
    cases p with
    | inl q =>
      have hlt := ((FinPermutation.mem_inversionSet_iff _ _ _).mp q.prop).1
      simp only [hlt, dite_true]
    | inr i => simp only [lt_self_iff_false, dite_false]

/-- The number of upper triangular coordinates is longest length plus diagonal size. -/
theorem card_upperIndex (n : ℕ) :
    Fintype.card (UpperIndex n) =
      FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) + n := by
  rw [Fintype.card_congr (upperIndexEquiv n), Fintype.card_sum,
    card_cellIndex, Fintype.card_fin]

/-- All affine scalar coordinates of a three-cell incidence. -/
abbrev CellIncidenceIndex {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  CellIndex u ⊕ CellIndex v ⊕ CellIndex w ⊕ UpperIndex n ⊕ UpperIndex n

/-- Exact coordinate count before imposing a balanced dimension condition. -/
theorem card_cellIncidenceIndex {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Fintype.card (CellIncidenceIndex u v w) =
      FinPermutation.length u + FinPermutation.length v + FinPermutation.length w +
        2 * (FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) + n) := by
  simp only [CellIncidenceIndex, Fintype.card_sum, card_cellIndex, card_upperIndex]
  omega

/-- A balanced open incidence has the complex dimension of two unrestricted matrices. -/
theorem card_cellIncidenceIndex_of_balanced {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Fintype.card (CellIncidenceIndex u v w) = 2 * (n * n) := by
  rw [card_cellIncidenceIndex, hbalanced]
  have hlongest := FinPermutation.two_mul_length_revPerm n
  have hmul : n * (n - 1) + n = n * n := by
    cases n <;> simp
    ring
  omega

/-- A strictly lower sum of cell dimensions gives a smaller-dimensional incidence source. -/
theorem card_cellIncidenceIndex_lt_of_length_sum {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hlt : FinPermutation.length u + FinPermutation.length v + FinPermutation.length w <
      2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Fintype.card (CellIncidenceIndex u v w) < 2 * (n * n) := by
  rw [card_cellIncidenceIndex]
  have hlongest := FinPermutation.two_mul_length_revPerm n
  have hmul : n * (n - 1) + n = n * n := by
    cases n <;> simp
    ring
  omega

end SchubertIntersections
