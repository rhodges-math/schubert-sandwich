import SchubertSandwich.SchubertPolynomials.Products.PieriQuadratic
import SchubertSandwich.Permutations.Statistics.ColumnIdentity

/-! # The two-box column Pieri rule

The rank-two cancellation identity evaluates the elementary quadratic
multiplication matrix. Its identity column identifies the quadratic class
with the Schubert basis vector of the two-box column permutation.
-/

namespace SchubertPolynomial

open FinitaryPerm Schubert.FinPermutation
open scoped Classical BigOperators

/-- The elementary quadratic class is the Schubert class of the two-box column factor. -/
theorem coinvariantColumn_eq_basis {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val) :
    coinvariantColumn ℤ cut = coinvariantSchubertBasis ℤ n (columnPieriFactor cut) := by
  apply (coinvariantSchubertBasis ℤ n).ext_elem
  intro w
  have h := coinvariantColumn_mul_basis_coordinates cut (1 : Equiv.Perm (Fin n)) w
  rw [coinvariantSchubertBasis_one, mul_one] at h
  rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  exact ite_congr (propext ((columnPieriStep_one_iff cut hcut w).trans eq_comm))
    (fun _ => rfl) (fun _ => rfl)

/-- Multiplication by a two-box column counts each crossing-cover endpoint once. -/
theorem structureConst_column {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (u w : Equiv.Perm (Fin n)) :
    structureConst (ofFinite n u) (ofFinite n (columnPieriFactor cut)) (ofFinite n w) =
      if ColumnPieriStep cut u w then 1 else 0 := by
  change structureCoefficients ℤ (ofFinite n u) (ofFinite n (columnPieriFactor cut))
    (ofFinite n w) = _
  rw [← coinvariantSchubertBasis_repr_mul, ← coinvariantColumn_eq_basis cut hcut, mul_comm]
  exact coinvariantColumn_mul_basis_coordinates cut u w

end SchubertPolynomial
