import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.LiftCoefficientAddresses
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.FlattenResultant
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Partial differentiation through the resultant coefficient readouts -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {σ : Type*} {n b : ℕ}

/-- The raw linear-form coordinate of a retained coordinate. -/
def retainedResultantCoordinate (j : Option (Fin n)) : Option (Fin (n + 1)) :=
  (dropLiftCoordinateEquiv n).symm (some j)

/-- Coefficient extraction in the two deformation parameters commutes with the partial. -/
theorem nestedCoefficient_pderiv (p : MvPolynomial σ (Polynomial (Polynomial K)))
    (outer inner : ℕ) (j : σ) :
    nestedCoefficient (pderiv j p) outer inner = pderiv j (nestedCoefficient p outer inner) := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_nestedCoefficient, coeff_pderiv, coeff_pderiv, coeff_nestedCoefficient]
  have h (p : Polynomial (Polynomial K)) (c : ℕ) :
      ((p * (c : Polynomial (Polynomial K))).coeff outer).coeff inner =
        (p.coeff outer).coeff inner * (c : K) := by
    simp only [Polynomial.coeff_mul_natCast]
  simpa only [Nat.cast_add, Nat.cast_one] using h (p.coeff (e + Finsupp.single j 1)) (e j + 1)

private theorem insertLiftExponent_add_single (lift : ℕ) (e : Option (Fin n) →₀ ℕ)
    (j : Option (Fin n)) :
    insertLiftExponent lift (e + Finsupp.single j 1) =
      insertLiftExponent lift e + Finsupp.single (retainedResultantCoordinate j) 1 := by
  let f := (dropLiftCoordinateEquiv n).symm
  have h : (Finsupp.single j (1 : ℕ)).optionElim 0 = Finsupp.single (some j) 1 := by
    ext s
    cases s with
    | none => simp
    | some s => by_cases he : s = j <;> simp [he]
  change Finsupp.equivMapDomain f ((e + Finsupp.single j 1).optionElim lift) = _
  rw [← Nat.add_zero lift, Finsupp.optionElim_add, h, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  simp only [Nat.add_zero, insertLiftExponent, Finsupp.equivMapDomain_eq_mapDomain,
    retainedResultantCoordinate, f]

/-- A retained partial commutes with dropping the auxiliary coordinate. -/
theorem dropLiftCoefficient_pderiv (p : MvPolynomial (Option (Fin (n + 1))) K)
    (lift : ℕ) (j : Option (Fin n)) :
    dropLiftCoefficient (pderiv (retainedResultantCoordinate j) p) lift =
      pderiv j (dropLiftCoefficient p lift) := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_dropLiftCoefficient, coeff_pderiv, coeff_pderiv, coeff_dropLiftCoefficient,
    insertLiftExponent_add_single, retainedResultantCoordinate, insertLiftExponent_retained]

/-- The flattened position of a retained coordinate in the raw resultant. -/
def flatRetainedResultantCoordinate (b : ℕ) (j : Option (Fin n)) : Fin (n + 2 + (b + 2)) :=
  resultantVariableOrder (n + 1) b (.inl (retainedResultantCoordinate j))

/-- Taking the retained partial is one partial of the flattened integer bank. -/
theorem flattenResultant_retainedPartial
    (p : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) K))))
    (j : Option (Fin n)) :
    flattenResultant (n + 1) b (pderiv (retainedResultantCoordinate j) p) =
      pderiv (flatRetainedResultantCoordinate b j) (flattenResultant (n + 1) b p) := by
  let E := sumRingEquiv K (Option (Fin (n + 1))) (Fin (b + 2))
  let D := resultantVariableOrder (n + 1) b
  let f := flattenParameterPair (R := K) b
  let i := retainedResultantCoordinate j
  change rename D (E.symm (map f (pderiv i p))) =
    pderiv (D (.inl i)) (rename D (E.symm (map f p)))
  rw [pderiv_rename D.injective, ← pderiv_map]
  congr 1
  apply E.injective
  rw [RingEquiv.apply_symm_apply, ← pderiv_sumRingEquiv, RingEquiv.apply_symm_apply]

end PolynomialSystems
