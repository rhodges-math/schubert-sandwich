import SchubertSandwich.PolynomialSystems.Elimination.SplitBlockPolynomial

/-! # Read the final free coordinate as a univariate polynomial -/

namespace PolynomialSystems

open MvPolynomial Polynomial

/-- The last base family has exactly one real variable. -/
noncomputable abbrev freeCoordinatePolynomial (p : MvPolynomial (Fin 1) ℤ) : Polynomial ℤ :=
  uniqueAlgEquiv ℤ (Fin 1) p

/-- Converting the free variable into a univariate polynomial preserves the degree cap. -/
theorem natDegree_freeCoordinatePolynomial_le (p : MvPolynomial (Fin 1) ℤ) :
    (freeCoordinatePolynomial p).natDegree ≤ p.totalDegree := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  change (uniqueAlgEquiv ℤ (Fin 1) p : Polynomial ℤ).coeff k = 0
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have hSupp : Finsupp.single (default : Fin 1) k ∈ p.support := mem_support_iff.mpr h
  have hDegree : k ≤ p.totalDegree := by
    simpa using le_totalDegree hSupp
  exact (Nat.not_lt_of_ge hDegree) hk

/-- Evaluation of the univariate polynomial agrees with the original free coordinate. -/
theorem eval₂_freeCoordinatePolynomial (p : MvPolynomial (Fin 1) ℤ) (x : ℝ) :
    (freeCoordinatePolynomial p).eval₂ (Int.castRingHom ℝ) x =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun _ => x) p :=
  eval₂_const_uniqueAlgEquiv

end PolynomialSystems
