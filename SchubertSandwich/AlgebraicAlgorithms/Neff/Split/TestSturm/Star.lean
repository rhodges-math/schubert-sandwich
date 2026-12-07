import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation

/-! # Tests layer: the shifted head `P + X^m Q`

For `deg P < m` and `Q ≠ 0`, the pair `(P + X^m Q, Q)` is strict, and its Sturm sequence has the
same tail as that of `(P, Q)`: `-(P + X^m Q) % Q = -P % Q`. So the variation of the Sturm sign list
of `(P, Q)` is that of the shifted pair's list with the head replaced by the sign of `P`.
-/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

/-- The shifted head. -/
noncomputable def sturmStar (P Q : ℤ[X]) (m : ℕ) : ℤ[X] := P + X ^ m * Q

/-- The shifted head adds the second polynomial's coefficients starting at the shift degree. -/
theorem sturmStar_coeff (P Q : ℤ[X]) (m k : ℕ) :
    (sturmStar P Q m).coeff k = P.coeff k + if m ≤ k then Q.coeff (k - m) else 0 := by
  rw [sturmStar, coeff_add, coeff_X_pow_mul']

/-- Below the shift degree, the shifted head has the first polynomial's coefficients. -/
theorem sturmStar_coeff_lt {P Q : ℤ[X]} {m k : ℕ} (hk : k < m) : (sturmStar P Q m).coeff k
    = P.coeff k := by
  rw [sturmStar_coeff, ite_eq_right (by omega), add_zero]

/-- At or above a shift larger than the first degree, only the shifted second coefficients
remain. -/
theorem sturmStar_coeff_ge {P Q : ℤ[X]} {m k : ℕ} (hP : P.natDegree < m) (hk : m ≤ k) :
    (sturmStar P Q m).coeff k = Q.coeff (k - m) := by
  rw [sturmStar_coeff, ite_eq_left hk, coeff_eq_zero_of_natDegree_lt (by omega), zero_add]

/-- The shifted head has degree equal to the shift plus the degree of the nonzero second
polynomial. -/
theorem sturmStar_natDegree {P Q : ℤ[X]} {m : ℕ} (hP : P.natDegree < m) (hQ : Q ≠ 0) :
    (sturmStar P Q m).natDegree = m + Q.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : m + Q.natDegree < k := by exact_mod_cast hk
    rw [sturmStar_coeff_ge hP (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [sturmStar_coeff_ge hP (by omega), Nat.add_sub_cancel_left]
    exact leadingCoeff_ne_zero.mpr hQ

/-- The shifted head has the second polynomial's leading coefficient. -/
theorem sturmStar_leadingCoeff {P Q : ℤ[X]} {m : ℕ} (hP : P.natDegree < m) (hQ : Q ≠ 0) :
    (sturmStar P Q m).leadingCoeff = Q.leadingCoeff := by
  rw [leadingCoeff, sturmStar_natDegree hP hQ, sturmStar_coeff_ge hP (by omega),
    Nat.add_sub_cancel_left]
  rfl

/-- The shifted head is nonzero when the second polynomial is nonzero and the degrees do not
overlap. -/
theorem sturmStar_ne_zero {P Q : ℤ[X]} {m : ℕ} (hP : P.natDegree < m) (hQ : Q ≠ 0) :
    sturmStar P Q m ≠ 0 := by
  intro h
  have := sturmStar_leadingCoeff hP hQ
  rw [h, leadingCoeff_zero] at this
  exact leadingCoeff_ne_zero.mpr hQ this.symm

/-- The value at `0`. -/
theorem sturmStar_eval_zero {P Q : ℤ[X]} {m : ℕ} (hm : 0 < m) :
    (sturmStar P Q m).coeff 0 = P.eval 0 := by
  rw [sturmStar_coeff_lt hm, coeff_zero_eq_eval_zero]

/-- The value at `1` is the sum of the first `m` words. -/
theorem sturmStar_sum {P Q : ℤ[X]} {m : ℕ} (hP : P.natDegree < m) :
    ∑ k ∈ Finset.range m, (sturmStar P Q m).coeff k = P.eval 1 := by
  rw [eval_eq_sum_range' hP]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sturmStar_coeff_lt (Finset.mem_range.mp hk), one_pow, mul_one]

private theorem signVariation_none_cons (l : List (Option Bool)) :
    signVariation (none :: l) = signVariation l := by
  simp [signVariation]

/-- **Head replacement.** -/
theorem sturmStar_variation (P Q : ℤ[X]) {m : ℕ} (hP : P.natDegree < m) (hQ : Q ≠ 0) (x : ℚ) :
    signVariation (orderedSturmSignList (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) x) =
      signVariation (orderedEvaluationSign ((P.map (Int.castRingHom ℚ)).eval x) ::
        (orderedSturmSignList ((sturmStar P Q m).map (Int.castRingHom ℚ))
          (Q.map (Int.castRingHom ℚ)) x).tail) := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  set P' := P.map (Int.castRingHom ℚ)
  set Q' := Q.map (Int.castRingHom ℚ)
  have hQ' : Q' ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  have hS' : (sturmStar P Q m).map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (sturmStar_ne_zero hP hQ)
  have hS : (sturmStar P Q m).map (Int.castRingHom ℚ) = P' + X ^ m * Q' := by
    simp [sturmStar, P', Q', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hmod : -((sturmStar P Q m).map (Int.castRingHom ℚ)) % Q' = -P' % Q' := by
    rw [hS]
    apply Polynomial.mod_eq_of_dvd_sub
    exact ⟨-(X ^ m), by ring⟩
  unfold orderedSturmSignList
  rw [sturmSeq_cons hS', List.map_cons, List.tail_cons, hmod]
  by_cases hP0 : P' = 0
  · rw [hP0, sturmSeq_zero_left, List.map_nil, eval_zero]
    have h0 : orderedEvaluationSign (0 : ℚ) = none := by simp [orderedEvaluationSign]
    rw [h0, signVariation_none_cons, neg_zero, EuclideanDomain.zero_mod, sturmSeq_cons hQ',
      sturmSeq_zero_left, List.map_cons, List.map_nil, signVariation_singleton]
    rfl
  · rw [sturmSeq_cons hP0, List.map_cons]

end PolynomialSystems
