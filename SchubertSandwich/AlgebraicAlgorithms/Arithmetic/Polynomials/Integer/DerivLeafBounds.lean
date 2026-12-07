import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativeBounds

/-! # Uniform bounds and padding for integer derivative-prefix leaves -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- The raw selected row of an operand paired with itself is that operand. -/
theorem integerGcdPair_self (p : ℤ[X]) (size : ℕ) : integerGcdPair p p size = p := by
  by_cases hp : p = 0
  · simp [integerGcdPair, hp]
  · let f := Int.castRingHom ℚ
    let P := p.map f
    let Q := EuclideanDomain.gcd P P
    have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (show Function.Injective f from
      Int.cast_injective)).mpr hp
    have hQ : Q ≠ 0 := fun h =>
      hP (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left P P))
    have hD := le_antisymm (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P P) hP)
      (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd (dvd_rfl : P ∣ P) dvd_rfl) hQ)
    have hD' : Q.natDegree = p.natDegree :=
      hD.trans (natDegree_map_eq_of_injective (show Function.Injective f from Int.cast_injective) p)
    rw [integerGcdPair, ite_eq_right hp, integerGcdCandidate]
    exact ite_eq_left hD'

/-- Set the omitted derivative slots to order zero and keep the original polynomial. -/
theorem integerDerivativePrefixLeaf_order_zero (p : ℤ[X]) (k size j : ℕ) :
    integerGcdPair p (derivative^[if j < k then j else 0] p) size =
      integerDerivativePrefixLeaf p k size j := by
  unfold integerDerivativePrefixLeaf
  by_cases h : j < k
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Function.iterate_zero_apply, integerGcdPair_self]

/-- All nonzero prefix leaves fit one pair of determinant scales. -/
theorem integerDerivativePrefixLeaf_bounds {p : ℤ[X]} (hp : p ≠ 0) {size degree bits : ℕ}
    (hs : degree + degree ≤ size) (hd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (k j : ℕ) (hk : k ≤ p.natDegree) :
    let P := integerDerivativePrefixLeaf p k size j
    P ≠ 0 ∧ P.natDegree ≤ degree ∧
      ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ remainderNumeratorBits size (bits + degree * degree) := by
  intro P
  let order := if j < k then j else 0
  let r := derivative^[order] p
  have horder : order ≤ p.natDegree := by
    unfold order
    split <;> omega
  have hr : r.natDegree ≤ degree :=
    (natDegree_iterate_derivative p order).trans ((Nat.sub_le _ _).trans hd)
  have hs' : p.natDegree + r.natDegree ≤ size := (Nat.add_le_add hd hr).trans hs
  have hp' (i : ℕ) : |p.coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) :=
    (hc i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
  have hr' (i : ℕ) : |r.coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) :=
    PolynomialSystems.integer_iteratedDerivative_coeff_bound hd hc order i (horder.trans hd)
  have he : P = integerGcdPair p r size := (integerDerivativePrefixLeaf_order_zero p k size j).symm
  rw [he]
  refine ⟨?_, (integerGcdPair_degree_le p r hs').trans (max_le hd hr), fun i => ?_⟩
  · rw [integerGcdPair, ite_eq_right hp]
    exact (integerGcdCandidate_spec hp hs').1
  · rw [integerGcdPair, ite_eq_right hp, integerGcdCandidate]
    split
    · exact (hp' i).trans (pow_le_pow_right₀ (by decide) (by unfold remainderNumeratorBits; omega))
    · exact integerRemainderNumerator_bound _ _ _ i hs' hp' hr'

end RelativizedClasses
