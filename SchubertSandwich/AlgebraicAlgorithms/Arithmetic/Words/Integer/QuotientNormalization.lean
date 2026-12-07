import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.PolynomialQuotient
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativePrefix

/-! # Normalize integer Cramer quotients with their leading coefficient -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- A nonzero exact quotient has the same normalization after either operand is normalized. -/
theorem normalize_div_normalize {K : Type*} [Field K] [DecidableEq K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hd : q ∣ p) :
    normalize (p / q) = normalize (normalize p / normalize q) := by
  let P := normalize p
  let Q := normalize q
  let a := p.leadingCoeff
  let b := q.leadingCoeff
  let s := C (a / b)
  let R := P / Q
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hQ : Q ≠ 0 := (monic_normalize hq).ne_zero
  have hQP : Q ∣ P :=
    (dvd_normalize_iff).mpr ((normalize_associated q).dvd.trans hd)
  have hP : Q * R = P := EuclideanDomain.mul_div_cancel' hQ hQP
  have he : p / q = s * R := by
    apply mul_left_cancel₀ hq
    rw [EuclideanDomain.mul_div_cancel' hq hd]
    have eq : q = C b * Q := polynomial_eq_leadingCoeff_mul_normalize hq
    calc
      p = C a * P := polynomial_eq_leadingCoeff_mul_normalize hp
      _ = (C b * Q) * (s * R) := by
        rw [← hP, show s = C (a / b) from rfl]
        calc
          _ = (C b * C (a / b)) * (Q * R) := by
            have hba : b * (a / b) = a := by rw [mul_comm, div_mul_cancel₀ _ hb]
            rw [← map_mul C, hba]
          _ = _ := by ring
      _ = _ := by rw [← eq]
  rw [he]
  exact normalize_C_mul_ne_zero (div_ne_zero ha hb) R

/-- The Cramer numerator's highest coefficient is enough to remove the determinant scale. -/
theorem symbolicSturmQuotient_normalize_int {p q : ℤ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) :
    let N := symbolicSturmQuotient p q p.natDegree q.natDegree
    normalize (N.map ratMap) = normalize (p.map ratMap / q.map ratMap) := by
  intro N
  rw [symbolicSturmQuotient_ratMap hp hq hdeg]
  apply normalize_C_mul_ne_zero
  rw [symbolicSturmDivisor, coeff_natDegree, map_pow, Int.coe_castRingHom]
  exact pow_ne_zero _ (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq))

/-- The integer Cramer numerator is nonzero when the divisor degree is within the dividend. -/
theorem symbolicSturmQuotient_ne_zero_int {p q : ℤ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) :
    symbolicSturmQuotient p q p.natDegree q.natDegree ≠ 0 := by
  have f : Function.Injective ratMap := Int.cast_injective
  have hP : p.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hp
  have hQ : q.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hq
  have hr : p.map ratMap / q.map ratMap ≠ 0 := by
    intro h
    have hh := (Polynomial.div_eq_zero_iff hQ).mp h
    have hn := natDegree_lt_natDegree hP hh
    rw [natDegree_map_eq_of_injective f, natDegree_map_eq_of_injective f] at hn
    exact (not_lt_of_ge hdeg) hn
  intro h
  have he := symbolicSturmQuotient_ratMap hp hq hdeg
  rw [h, Polynomial.map_zero, symbolicSturmDivisor, coeff_natDegree, map_pow,
    Int.coe_castRingHom] at he
  have hg : ((q.leadingCoeff : ℚ) ^ (p.natDegree - q.natDegree + 1)) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq))
  exact (mul_ne_zero (C_ne_zero.mpr hg) hr) he.symm

end PolynomialSystems
