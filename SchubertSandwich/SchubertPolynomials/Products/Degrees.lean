import SchubertSandwich.SchubertPolynomials.Products.Forward
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Product forward bounds through variable degrees

## Main results

Over a domain the separate degrees of a Schubert product add. Over the integers,
its forward bound is consequently the positive maximum of index plus summed
variable degree, with zero-degree variables omitted.

## Implementation notes

Artin membership and the finite/global basis support criterion connect polynomial
degrees to the support of the structure constants.
-/

namespace SchubertPolynomial

noncomputable section

open scoped Classical

/-- Separate variable degrees add in a Schubert product over a domain. -/
theorem schubert_mul_degreeOf {R : Type*} [CommRing R] [IsDomain R]
    (u v : FinitaryPerm ℕ+) (i : ℕ+) :
    (schubert R u * schubert R v).degreeOf i =
      (schubert R u).degreeOf i + (schubert R v).degreeOf i :=
  MvPolynomial.degreeOf_mul_eq (n := i) (schubert_ne_zero u) (schubert_ne_zero v)

/-- A positive forward bound is equivalent to all positive summed-degree Artin bounds. -/
theorem productForwardStability_le_iff_degree (u v : FinitaryPerm ℕ+)
    {n : ℕ} (hn : 1 ≤ n) :
    productForwardStability u v ≤ n ↔ ∀ i : ℕ+,
      0 < (schubert ℤ u).degreeOf i + (schubert ℤ v).degreeOf i →
      (i : ℕ) + ((schubert ℤ u).degreeOf i + (schubert ℤ v).degreeOf i) ≤ n := by
  rw [productForwardStability_le_iff_artin u v hn, mem_artinSpan_iff_degree_pos]
  simp only [schubert_mul_degreeOf]

private theorem mem_vars_union (u v : FinitaryPerm ℕ+) (i : ℕ+) :
    i ∈ (schubert ℤ u).vars ∪ (schubert ℤ v).vars ↔
      0 < (schubert ℤ u).degreeOf i + (schubert ℤ v).degreeOf i := by
  rw [Finset.mem_union, MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
    MvPolynomial.mem_vars_iff_degreeOf_ne_zero]
  omega

end

end SchubertPolynomial
