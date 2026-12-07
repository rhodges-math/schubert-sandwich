import SchubertSandwich.SchubertPolynomials.Coinvariants.Divisors
import SchubertSandwich.SchubertPolynomials.Products.DivisorSpan

/-! # Finite cover convolution for Schubert structure constants

The finite coinvariant Schubert basis turns associativity of divisor
multiplication into the same crossing-cover convolution as the coefficient
of a generic flag intersection.
-/

namespace SchubertPolynomial

open FinitaryPerm
open scoped Classical BigOperators

/-- Supported integer structure constants vanish outside the balanced inversion degree. -/
theorem structureConst_finite_of_not_balanced {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hdegree : Schubert.FinPermutation.length w ≠
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v) :
    structureConst (ofFinite n u) (ofFinite n v) (ofFinite n w) = 0 := by
  rw [structureConst_eq_functional]
  apply schubertFunctional_off_degree _
    ((schubert_isHomogeneous (ofFinite n u)).mul (schubert_isHomogeneous (ofFinite n v)))
  simpa only [length_ofFinite, finiteLength] using hdegree

/-- Supported integer structure constants satisfy crossing-cover convolution. -/
theorem structureConst_finite_cutConvolution {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) :
    (∑ y : Equiv.Perm (Fin n),
        if Schubert.FinPermutation.MonkCover cut v y then
          structureConst (ofFinite n u) (ofFinite n y) (ofFinite n w) else 0) =
      ∑ z : Equiv.Perm (Fin n),
        if Schubert.FinPermutation.MonkCover cut z w then
          structureConst (ofFinite n u) (ofFinite n v) (ofFinite n z) else 0 := by
  have h := basis_product_divisor_convolution (coinvariantSchubertBasis ℤ n)
    (coinvariantDivisor ℤ) Schubert.FinPermutation.MonkCover
    (coinvariantDivisor_mul_basis (R := ℤ)) cut u v w
  simpa only [coinvariantSchubertBasis_repr_mul, structureConst] using h

end SchubertPolynomial
