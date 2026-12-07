import SchubertSandwich.SchubertIntersections.Coefficient
import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers

/-! # Degrees in the cut convolution -/

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped BigOperators

/-- Outside the one-dimensional degree condition, neither side of the cut convolution
has a nonzero term. -/
theorem cutConvolution_zero_of_degree {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w ≠ length u + length v + 1) :
    (∑ y : Equiv.Perm (Fin n), if MonkCover cut v y then schubertCoefficient u y w else 0) = 0 ∧
      (∑ z : Equiv.Perm (Fin n),
        if MonkCover cut z w then schubertCoefficient u v z else 0) = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro y _
    by_cases h : MonkCover cut v y
    · rw [ite_eq_left h]
      apply schubertCoefficient_of_not_balanced
      intro hb
      have hlen := h.length
      exact hdegree (by omega)
    · rw [ite_eq_right h]
  · apply Finset.sum_eq_zero
    intro z _
    by_cases h : MonkCover cut z w
    · rw [ite_eq_left h]
      apply schubertCoefficient_of_not_balanced
      intro hb
      have hlen := h.length
      exact hdegree (by omega)
    · rw [ite_eq_right h]

end SchubertIntersections
