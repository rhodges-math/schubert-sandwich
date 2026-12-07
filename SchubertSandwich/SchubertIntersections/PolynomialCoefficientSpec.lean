import SchubertSandwich.SchubertIntersections.PolynomialCoefficients
import SchubertSandwich.SchubertIntersections.CoefficientSpec

/-! # Schubert polynomials and finite generic intersections

The coefficient extracted from the polynomial product has the degree and incidence
characterization of the generic flag intersection count.
-/

namespace SchubertIntersections

open Schubert.FinPermutation

/-- The integer polynomial coefficient has the generic intersection characterization. -/
theorem polynomialCoefficient_spec (n : ℕ) (u v w : Equiv.Perm (Fin n)) :
    (schubertCoefficient u v w : ℤ) =
      SchubertPolynomial.structureConst
        (FinitaryPerm.ofFinite n u) (FinitaryPerm.ofFinite n v) (FinitaryPerm.ofFinite n w) ∧
    (length w ≠ length u + length v → schubertCoefficient u v w = 0) ∧
    ∀ (_balanced : length w = length u + length v)
      (g₁ : Matrix.GeneralLinearGroup (Fin n) ℂ),
      ∃ polynomial : MvPolynomial (MatrixPairIndex n) ℂ, polynomial ≠ 0 ∧
        (∃ pair : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
          MvPolynomial.aeval (matrixPairEntries (pair.1.val, pair.2.val)) polynomial ≠ 0) ∧
        ∀ pair : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
          MvPolynomial.aeval (matrixPairEntries (pair.1.val, pair.2.val)) polynomial ≠ 0 →
          (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm)
            w g₁ pair).Finite ∧
          Nat.card (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm)
            w g₁ pair) = schubertCoefficient u v w :=
  ⟨schubertCoefficient_eq_structureConst u v w, schubertCoefficient_spec n u v w⟩

end SchubertIntersections
