import SchubertSandwich.SchubertPolynomials.Products.SpacedCuts
import SchubertSandwich.SchubertPolynomials.Products.PieriSequences

/-! # Coefficients of separated column factors

Macdonald's formula identifies the product class. The iterated column
rule counts each allowed sequence of intermediate permutations once.
-/

namespace SchubertPolynomial

open FinitaryPerm Schubert.FinPermutation
open scoped Classical

private theorem coinvariantBasis_separated_columns {n : ℕ} (cuts : List (Fin (n - 1)))
    (hpos : ∀ k ∈ cuts, 0 < k.val)
    (hsep : cuts.Pairwise (fun a b => a.val + 3 ≤ b.val)) :
    coinvariantSchubertBasis ℤ n (cuts.map columnPieriFactor).prod =
      (cuts.map (coinvariantColumn ℤ)).prod := by
  have he := spacedCutProduct (r := 2) (Or.inr rfl) cuts
    (fun k hk => by have := hpos k hk; omega) hsep
  simp only [show (cutFactor 2 : Fin (n - 1) → _) = columnPieriFactor from rfl] at he
  rw [he]
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  exact (coinvariantColumn_eq_basis k (hpos k hk)).symm

/-- Separated two-box column coefficients count their sequences of intermediate endpoints. -/
theorem structureConst_separated_columns {n : ℕ} (cuts : List (Fin (n - 1)))
    (hpos : ∀ k ∈ cuts, 0 < k.val)
    (hsep : cuts.Pairwise (fun a b => a.val + 3 ≤ b.val))
    (u w : Equiv.Perm (Fin n)) :
    structureConst (ofFinite n u) (ofFinite n (cuts.map columnPieriFactor).prod)
        (ofFinite n w) = (Fintype.card (ColumnPieriSequence cuts u w) : ℤ) := by
  change structureCoefficients ℤ _ _ _ = _
  rw [← coinvariantSchubertBasis_repr_mul, coinvariantBasis_separated_columns cuts hpos hsep,
    mul_comm]
  exact coinvariantColumn_product_coordinates cuts u w

end SchubertPolynomial
