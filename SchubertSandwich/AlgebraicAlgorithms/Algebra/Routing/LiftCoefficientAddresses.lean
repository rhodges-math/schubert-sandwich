import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.ResultantAddresses
import SchubertSandwich.PolynomialSystems.Elimination.RawGradientResultant

/-! # Exact coefficient insertion at the removed lift coordinate -/

namespace PolynomialSystems

open MvPolynomial

variable {R : Type*} [CommRing R] {n b : ℕ}

/-- In raw linear-form order the lift coordinate is the second coordinate. -/
noncomputable def insertLiftExponent (ell : ℕ) (e : Option (Fin n) →₀ ℕ) :
    Option (Fin (n + 1)) →₀ ℕ :=
  Finsupp.equivMapDomain (dropLiftCoordinateEquiv n).symm (e.optionElim ell)

/-- Inserting a lift coordinate preserves each original exponent. -/
theorem insertLiftExponent_retained (ell : ℕ) (e : Option (Fin n) →₀ ℕ)
    (i : Option (Fin n)) :
    insertLiftExponent ell e ((dropLiftCoordinateEquiv n).symm (some i)) = e i := by
  unfold insertLiftExponent
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  exact Finsupp.optionElim_apply_some ell e i

/-- The new lift coordinate carries the prescribed lift exponent. -/
theorem insertLiftExponent_extra (ell : ℕ) (e : Option (Fin n) →₀ ℕ) :
    insertLiftExponent ell e (some 0) = ell := by
  unfold insertLiftExponent
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
  change (e.optionElim ell) none = ell
  exact Finsupp.optionElim_apply_none ell e

/-- Reading the lift coefficient keeps the outer chart coordinate and the
ordered remaining exponents. -/
theorem coeff_dropLiftCoefficient (p : MvPolynomial (Option (Fin (n + 1))) R)
    (ell : ℕ) (e : Option (Fin n) →₀ ℕ) :
    (dropLiftCoefficient p ell).coeff e = p.coeff (insertLiftExponent ell e) := by
  classical
  let f := dropLiftCoordinateEquiv n
  have hOrder : (insertLiftExponent ell e).mapDomain f = e.optionElim ell := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext i
    simp only [insertLiftExponent, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      f, Equiv.apply_symm_apply]
  unfold dropLiftCoefficient
  rw [optionEquivLeft_coeff_coeff, ← hOrder]
  exact coeff_rename_mapDomain f f.injective p (insertLiftExponent ell e)

/-- The coefficient in the flat resultant bank is the coefficient of the
specified three-fold readout in the sampling construction. -/
theorem flattenResultant_projectedCoeff
    (p : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) R))))
    (outer inner lift : ℕ) (e : Option (Fin n) →₀ ℕ) (x : Fin b →₀ ℕ) :
    (flattenResultant (n + 1) b p).coeff (resultantFlatExponent (insertLiftExponent lift e)
      outer inner x) = ((dropLiftCoefficient (nestedCoefficient p outer inner) lift).coeff
        e).coeff x := by
  rw [flattenResultant_coeff, coeff_dropLiftCoefficient]

end PolynomialSystems
