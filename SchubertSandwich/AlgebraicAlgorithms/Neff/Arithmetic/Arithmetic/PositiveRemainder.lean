import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.PolynomialQuotient
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SturmRepresentative

/-! # Clear an integer remainder while preserving the sign of both tail polynomials -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev rat := Int.castRingHom ℚ

/-- The common positive factor depends only on the degree gap and the divisor's leading word. -/
noncomputable def positiveRemainderFactor (p q : ℤ[X]) : ℤ :=
  if p = 0 ∨ p.natDegree < q.natDegree then 1
  else (symbolicSturmDivisor q p.natDegree q.natDegree) ^ 2

/-- Keep a nonnegative global scale when forming the next signed Euclidean pair. -/
noncomputable def positiveRemainderNumerator (p q : ℤ[X]) : ℤ[X] :=
  if p = 0 ∨ p.natDegree < q.natDegree then p
  else C (symbolicSturmDivisor q p.natDegree q.natDegree) *
    symbolicSturmRemainder p q p.natDegree q.natDegree

/-- Both inputs to the tail use the same positive factor, even for a negative divisor leading
coefficient. -/
theorem positiveRemainderNumerator_spec {p q : ℤ[X]} (hq : q ≠ 0) :
    0 < positiveRemainderFactor p q ∧
      (positiveRemainderNumerator p q).map rat =
        C (rat (positiveRemainderFactor p q)) * (p.map rat % q.map rat) := by
  by_cases h : p = 0 ∨ p.natDegree < q.natDegree
  · rw [positiveRemainderFactor, positiveRemainderNumerator, ite_eq_left h, ite_eq_left h,
      map_one, map_one, one_mul]
    refine ⟨by decide, ?_⟩
    rcases h with hp | ht
    · rw [hp, Polynomial.map_zero, EuclideanDomain.zero_mod]
    · have hinj : Function.Injective rat := Int.cast_injective
      have hQ : q.map rat ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hq
      have hd : (p.map rat).natDegree < (q.map rat).natDegree := by
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
        exact ht
      exact ((Polynomial.mod_eq_self_iff hQ).mpr (degree_lt_degree hd)).symm
  · rw [positiveRemainderFactor, positiveRemainderNumerator, ite_eq_right h, ite_eq_right h]
    have hp : p ≠ 0 := fun hp => h (Or.inl hp)
    have hd : q.natDegree ≤ p.natDegree := le_of_not_gt (fun hh => h (Or.inr hh))
    let d := symbolicSturmDivisor q p.natDegree q.natDegree
    have hd₀ : d ≠ 0 := by
      change q.coeff q.natDegree ^ (p.natDegree - q.natDegree + 1) ≠ 0
      rw [coeff_natDegree]
      exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)
    refine ⟨sq_pos_of_ne_zero hd₀, ?_⟩
    rw [Polynomial.map_mul, map_C, symbolicSturmRemainder_ratMap hp hq hd, ← mul_assoc,
      ← C_mul, map_pow, pow_two]

/-- Passing to the cleared tail preserves every finite endpoint sign. -/
theorem positiveRemainderNumerator_signs {p q : ℤ[X]} (hq : q ≠ 0) (x : ℚ) :
    let d := positiveRemainderFactor p q
    let r := positiveRemainderNumerator p q
    orderedSturmSignList ((C d * q).map rat) (r.map rat) x =
      orderedSturmSignList (q.map rat) (p.map rat % q.map rat) x := by
  intro d r
  obtain ⟨hd, hr⟩ := positiveRemainderNumerator_spec (p := p) hq
  change r.map rat = _ at hr
  rw [Polynomial.map_mul, map_C, hr]
  exact orderedSturmSignList_C_mul_pos (c := rat d) (by
    change (0 : ℚ) < (d : ℚ); exact_mod_cast hd) _ _ x

end PolynomialSystems
