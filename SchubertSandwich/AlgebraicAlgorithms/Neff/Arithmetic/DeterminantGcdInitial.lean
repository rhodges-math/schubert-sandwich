
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.DetSquarefreePart

/-! # A determinant common factor for arbitrary initial degrees -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- One remainder gives a strict-degree pair, or a zero second input. -/
noncomputable def determinantPolynomialGcdInitial (p q : K[X]) : K[X] :=
  if q = 0 then normalize p else determinantPolynomialGcd q (determinantPolynomialRemainder p q)

/-- The first remainder preserves every common divisor. -/
theorem determinantPolynomialGcdInitial_eq {p q : K[X]} :
    determinantPolynomialGcdInitial p q = normalize (EuclideanDomain.gcd p q) := by
  unfold determinantPolynomialGcdInitial
  split_ifs with hq
  · subst q
    rw [EuclideanDomain.gcd_zero_right]
  · rw [determinantPolynomialRemainder_eq]
    have hb : p % q = 0 ∨ (p % q).natDegree < q.natDegree := by
      by_cases h : p % q = 0
      · exact Or.inl h
      · exact Or.inr (natDegree_lt_natDegree h (degree_mod_lt p hq))
    rw [determinantPolynomialGcd_eq_normalize hq hb]
    apply normalize_eq_normalize_iff.mpr
    constructor
    · let d := EuclideanDomain.gcd q (p % q)
      have hdq : d ∣ q := EuclideanDomain.gcd_dvd_left _ _
      have hdr : d ∣ p % q := EuclideanDomain.gcd_dvd_right _ _
      exact EuclideanDomain.dvd_gcd ((EuclideanDomain.dvd_mod_iff hdq).mp hdr) hdq
    · let d := EuclideanDomain.gcd p q
      have hdp : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
      have hdq : d ∣ q := EuclideanDomain.gcd_dvd_right _ _
      exact EuclideanDomain.dvd_gcd hdq ((EuclideanDomain.dvd_mod_iff hdq).mpr hdp)

/-- A field embedding preserves the normalized common factor. -/
theorem normalize_euclideanGcd_map {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (p q : K[X]) :
    (normalize (EuclideanDomain.gcd p q)).map f =
      normalize (EuclideanDomain.gcd (p.map f) (q.map f)) := by
  rw [Polynomial.map_normalize]
  apply normalize_eq_normalize_iff.mpr
  constructor
  · exact EuclideanDomain.dvd_gcd (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_left _ _))
      (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_right _ _))
  · rw [EuclideanDomain.gcd_eq_gcd_ab p q, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_mul]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)

end PolynomialSystems
