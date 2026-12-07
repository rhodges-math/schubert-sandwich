import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Division

/-! # Read the integral specialization of the shared symbolic Sturm division -/

namespace PolynomialSystems

open Polynomial Matrix Finset
open scoped Polynomial Matrix BigOperators

private abbrev ratMap := Int.castRingHom ℚ

/-- Each addressed coefficient is the corresponding Cramer determinant. -/
theorem symbolicSturmQuotient_coeff {R : Type*} [CommRing R] (p q : R[X])
    (m n : ℕ) (i : Fin (m - n + 1)) :
    (symbolicSturmQuotient p q m n).coeff i.val =
      (symbolicSturmQuotientMatrix q n (m - n + 1)).cramer (fun j => p.coeff (n + j.val)) i := by
  rw [symbolicSturmQuotient, finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [coeff_monomial, ite_true]
  · intro j _ hj
    exact coeff_monomial_of_ne _ (fun e => hj (Fin.ext e.symm))
  · simp

/-- Map the raw integer quotient into the field while preserving its signed scale. -/
theorem symbolicSturmQuotient_ratMap {p q : ℤ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) :
    (symbolicSturmQuotient p q p.natDegree q.natDegree).map ratMap =
      C (ratMap (symbolicSturmDivisor q p.natDegree q.natDegree)) * (p.map ratMap / q.map
        ratMap) := by
  have f : Function.Injective ratMap := Int.cast_injective
  have hP : p.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hp
  have hQ : q.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hq
  have hdp : (p.map ratMap).natDegree = p.natDegree := natDegree_map_eq_of_injective f p
  have hdq : (q.map ratMap).natDegree = q.natDegree := natDegree_map_eq_of_injective f q
  have hdeg : (q.map ratMap).natDegree ≤ (p.map ratMap).natDegree := by simpa only [hdq,
    hdp] using hd
  rw [map_symbolicSturmQuotient, map_symbolicSturmDivisor, ← hdp, ← hdq]
  exact symbolicSturmQuotient_eq hP hQ hdeg

/-- Map the retained raw integer remainder with the same signed scale. -/
theorem symbolicSturmRemainder_ratMap {p q : ℤ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) :
    (symbolicSturmRemainder p q p.natDegree q.natDegree).map ratMap =
      C (ratMap (symbolicSturmDivisor q p.natDegree q.natDegree)) * (p.map ratMap % q.map
        ratMap) := by
  rw [symbolicSturmRemainder, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_mul,
    symbolicSturmQuotient_ratMap hp hq hd]
  rw [EuclideanDomain.mod_eq_sub_mul_div, mul_sub]
  ring

end PolynomialSystems
