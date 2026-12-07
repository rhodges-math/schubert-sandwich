import SchubertSandwich.SchubertPolynomials.Products.Pieri
import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnSequences

/-! # Products of column multiplication matrices

Iterating the two-box column rule counts sequences of intermediate
permutations. The count applies to every cut list; separation is needed
only to identify its product with a single Schubert polynomial.
-/

namespace SchubertPolynomial

open FinitaryPerm Schubert.FinPermutation
open scoped Classical BigOperators

/-- The quadratic column class expands over its distinct two-cover endpoints. -/
theorem coinvariantColumn_mul_basis {n : ℕ} (cut : Fin (n - 1))
    (u : Equiv.Perm (Fin n)) :
    coinvariantColumn ℤ cut * coinvariantSchubertBasis ℤ n u =
      ∑ y : Equiv.Perm (Fin n), if ColumnPieriStep cut u y then
        coinvariantSchubertBasis ℤ n y else 0 := by
  apply (coinvariantSchubertBasis ℤ n).ext_elem
  intro w
  rw [coinvariantColumn_mul_basis_coordinates, basis_sum_ite_coordinates]

/-- Coordinates of a column-class product count the intermediate endpoint sequences. -/
theorem coinvariantColumn_product_coordinates {n : ℕ} (cuts : List (Fin (n - 1)))
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr
        ((cuts.map (coinvariantColumn ℤ)).prod * coinvariantSchubertBasis ℤ n u) w =
      (Fintype.card (ColumnPieriSequence cuts u w) : ℤ) := by
  induction cuts generalizing u with
  | nil =>
      rw [List.map_nil, List.prod_nil, one_mul, Module.Basis.repr_self,
        Finsupp.single_apply, columnPieriSequence_card_nil]
      split_ifs with h
      · rfl
      · rfl
  | cons cut cuts ih =>
      rw [List.map_cons, List.prod_cons]
      rw [mul_assoc, mul_left_comm, coinvariantColumn_mul_basis, Finset.mul_sum,
        map_sum, Finsupp.finsetSum_apply, columnPieriSequence_card_cons, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : ColumnPieriStep cut u y
      · simp only [ite_eq_left_iff.mpr (fun h => (h hy).elim)]
        exact ih y
      · simp only [ite_eq_right hy, mul_zero, map_zero, Finsupp.zero_apply, Nat.cast_zero]

end SchubertPolynomial
