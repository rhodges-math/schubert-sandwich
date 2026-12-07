import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelSpec
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdRepresentative

/-! # Tests selection, line gadgets: mathematics

* `orderedSturm_variation_correction`: when `deg u < deg v` (and `u ≠ 0`), the Sturm chain of
  `(u, v)` has one more sign change at `t` than that of `(u, v % u)` exactly when `u(t) ≠ 0` or
  `v(t) ≠ 0`; so a single Sturm core call on the integer side pair gives the contour variation.
* `orderedSturm_variation_le`: variations are at most `natDegree q + 2`.
* `integerContourLine_component_bound`: coefficient widths of the integer side pair.
* `integerGcdPair_coeff_bound`: coefficient widths of the integer common factor.
-/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev rat := Int.castRingHom ℚ

section Variation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An absent first sign contributes no variation. -/
theorem signVariation_none_cons (l : List (Option Bool)) :
    signVariation (none :: l) = signVariation l := rfl

/-- An absent sign after the first entry can be dropped without changing variation. -/
theorem signVariation_cons_none (a : Option Bool) (l : List (Option Bool)) :
    signVariation (a :: none :: l) = signVariation (a :: l) := by
  cases a <;> rfl

private theorem signVariation_some_le :
    ∀ (l : List (Option Bool)) (a : Bool), signVariation (some a :: l) ≤ l.length
  | [], _ => by simp
  | none :: l, a => by
    rw [signVariation_cons_none]
    exact (signVariation_some_le l a).trans (by simp)
  | some b :: l, a => by
    rw [signVariation_cons_pair]
    have := signVariation_some_le l b
    simp only [List.length_cons]
    split <;> omega

/-- The number of sign changes is at most the length of the optional sign list. -/
theorem signVariation_le_length : ∀ l : List (Option Bool), signVariation l ≤ l.length
  | [] => le_of_eq rfl
  | none :: l => by
    rw [signVariation_none_cons]
    exact (signVariation_le_length l).trans (by simp)
  | some a :: l => (signVariation_some_le l a).trans (by simp)

omit [IsStrictOrderedRing K] in
/-- A Sturm sequence has at most two more rows than the degree of its second polynomial. -/
theorem sturmSeq_length_le (p q : K[X]) : (sturmSeq p q).length ≤ q.natDegree + 2 := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons hp, List.length_cons]
    by_cases hq : q = 0
    · subst hq
      simp
    by_cases hr : -p % q = 0
    · rw [hr, sturmSeq_zero_right, ite_eq_right hq]
      simp
    · have hlt : (-p % q).natDegree < q.natDegree :=
        natDegree_lt_natDegree hr (EuclideanDomain.mod_lt (-p) hq)
      omega

omit [IsStrictOrderedRing K] in
/-- The variation of a Sturm sign list is bounded by the number of rows. -/
theorem orderedSturm_variation_le (p q : K[X]) (t : K) :
    signVariation (orderedSturmSignList p q t) ≤ q.natDegree + 2 := by
  refine (signVariation_le_length _).trans ?_
  rw [orderedSturmSignList, List.length_map]
  exact sturmSeq_length_le p q

omit [IsStrictOrderedRing K] in
private theorem orderedSturmSignList_def (p q : K[X]) (t : K) :
    orderedSturmSignList p q t = (sturmSeq p q).map fun f => orderedEvaluationSign (f.eval t) := rfl

/-- The prefix `(u, v)` of the chain of a pair with `deg u < deg v`. -/
theorem orderedSturm_variation_correction (P Q : K[X]) (t : K) :
    signVariation (orderedSturmSignList P Q t) =
      signVariation (orderedSturmSignList P (if P.degree < Q.degree then Q % P else Q) t) +
        if P ≠ 0 ∧ P.degree < Q.degree ∧ (P.eval t ≠ 0 ∨ Q.eval t ≠ 0) then 1 else 0 := by
  by_cases hP : P = 0
  · subst hP
    simp [orderedSturmSignList_def, sturmSeq_zero_left]
  by_cases hd : P.degree < Q.degree
  swap
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2.1), Nat.add_zero]
  rw [ite_eq_left hd]
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hd
  have hneg : -P % Q = -P := (Polynomial.mod_eq_self_iff hQ).mpr (by rwa [degree_neg])
  have hm1 : (C (-1 : K)) ≠ 0 := C_ne_zero.mpr (by norm_num)
  have hseq : sturmSeq P Q = P :: Q :: (sturmSeq P (Q % P)).map (C (-1 : K) * ·) := by
    have e1 : -P = C (-1 : K) * P := by simp
    have e2 : -Q % -P = C (-1 : K) * (Q % P) := by
      rw [e1, show -Q = C (-1 : K) * Q by simp, mul_mod_mul_left]
    rw [sturmSeq_cons hP, hneg, sturmSeq_cons hQ, e2, e1, sturmSeq_mul_left hm1]
  have hflip : ((sturmSeq P (Q % P)).map (C (-1 : K) * ·)).map
      (fun f => orderedEvaluationSign (f.eval t)) =
      (orderedSturmSignList P (Q % P) t).map (Option.map Bool.not) := by
    have h := orderedSturmSignList_C_mul_neg (show (-1 : K) < 0 by norm_num) P (Q % P) t
    rw [orderedSturmSignList_def, sturmSeq_mul_left hm1] at h
    exact h
  rw [orderedSturmSignList_def P Q, hseq, List.map_cons, List.map_cons, hflip]
  -- the tail chain of `(P, Q % P)`
  have htail : orderedSturmSignList P (Q % P) t = orderedEvaluationSign (P.eval t) ::
      ((sturmSeq (Q % P) (-P % (Q % P))).map fun f => orderedEvaluationSign (f.eval t)) := by
    rw [orderedSturmSignList_def, sturmSeq_cons hP, List.map_cons]
  rw [htail]
  generalize hR : ((sturmSeq (Q % P) (-P % (Q % P))).map fun f =>
    orderedEvaluationSign (f.eval t)) = R
  by_cases hPt : P.eval t = 0
  · -- `P(t) = 0`: then `(Q % P)(t) = Q(t)`
    have hev : (Q % P).eval t = Q.eval t := by
      have h := congrArg (fun f => f.eval t) (EuclideanDomain.div_add_mod Q P)
      simp only [eval_add, eval_mul, hPt, zero_mul, zero_add] at h
      exact h
    have hs0 : orderedEvaluationSign (P.eval t) = none := by simp [orderedEvaluationSign, hPt]
    rw [hs0, List.map_cons, Option.map_none, signVariation_none_cons, signVariation_none_cons,
      signVariation_cons_none]
    by_cases hr : Q % P = 0
    · have hQt : Q.eval t = 0 := by rw [← hev, hr, eval_zero]
      rw [hr, sturmSeq_zero_left, List.map_nil] at hR
      subst hR
      have hsQ : orderedEvaluationSign (Q.eval t) = none := by simp [orderedEvaluationSign, hQt]
      rw [hsQ, ite_eq_right (by simp [hPt, hQt])]
      rfl
    · rw [sturmSeq_cons hr, List.map_cons, hev] at hR
      subst hR
      rcases hq : orderedEvaluationSign (Q.eval t) with _ | c
      · have hQt : Q.eval t = 0 := by
          by_contra h
          simp [orderedEvaluationSign, h] at hq
        rw [ite_eq_right (by simp [hPt, hQt]), List.map_cons, Option.map_none,
          signVariation_none_cons,
          signVariation_none_cons, signVariation_map_not]
        rfl
      · have hQt : Q.eval t ≠ 0 := by
          intro h
          simp [orderedEvaluationSign, h] at hq
        rw [ite_eq_left ⟨hP, hd, Or.inr hQt⟩, List.map_cons, Option.map_some,
          signVariation_cons_pair,
          ite_eq_right (by cases c <;> decide)]
        have e := signVariation_map_not (some c :: (sturmSeq (-P % (Q % P))
          (-(Q % P) % (-P % (Q % P)))).map fun f => orderedEvaluationSign (f.eval t))
        rw [List.map_cons, Option.map_some] at e
        rw [e]
        omega
  · obtain ⟨b, hb⟩ : ∃ b, orderedEvaluationSign (P.eval t) = some b :=
      ⟨decide (0 < P.eval t), by simp [orderedEvaluationSign, hPt]⟩
    rw [hb, ite_eq_left ⟨hP, hd, Or.inl hPt⟩, List.map_cons, Option.map_some]
    have hmid := signVariation_replace_middle [] (List.map (Option.map Bool.not) R) b
      (orderedEvaluationSign (Q.eval t)) none
    simp only [List.nil_append] at hmid
    rw [hmid, signVariation_cons_none, signVariation_cons_pair, ite_eq_right (by
      cases b <;> decide)]
    have e := signVariation_map_not (some b :: R)
    rw [List.map_cons, Option.map_some] at e
    rw [e]
    omega

end Variation

/-- The correction for an integer pair: `U ≠ 0`, `natDegree U < natDegree V`, and `U(t) ≠ 0` or
`V(t) ≠ 0`. -/
noncomputable def integerVariationCorrection (U V : ℤ[X]) (t : ℤ) : Bool :=
  decide (U ≠ 0 ∧ U.natDegree < V.natDegree ∧ (U.eval t ≠ 0 ∨ V.eval t ≠ 0))

/-- The integer contour pair and its endpoint correction give the variation of the original pair. -/
theorem integerPair_variation_correction (U V : ℤ[X]) (t : ℤ) :
    signVariation (orderedSturmSignList (U.map rat) (V.map rat) (t : ℚ)) =
      signVariation (orderedSturmSignList ((integerContourSturmPair U V).1.map rat)
        ((integerContourSturmPair U V).2.map rat) (t : ℚ)) +
        (integerVariationCorrection U V t).toNat := by
  have hs := integerContourSturmPair_signs U V (t : ℚ)
  dsimp only at hs
  rw [hs, orderedSturm_variation_correction]
  congr 1
  have hinj : Function.Injective rat := Int.cast_injective
  have hev (W : ℤ[X]) : (W.map rat).eval (t : ℚ) = ((W.eval t : ℤ) : ℚ) := by
    rw [eval_map]
    exact eval₂_at_intCast (Int.castRingHom ℚ) t
  unfold integerVariationCorrection
  by_cases hU : U = 0
  · subst hU
    simp
  · have hUm : U.map rat ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hU
    have hdeg : (U.map rat).degree < (V.map rat).degree ↔ U.natDegree < V.natDegree := by
      rw [degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]
      constructor
      · intro h
        exact natDegree_lt_natDegree hU h
      · intro h
        exact degree_lt_degree h
    have hAB : (map rat U ≠ 0 ∧ (map rat U).degree < (map rat V).degree ∧
        ((map rat U).eval (t : ℚ) ≠ 0 ∨ (map rat V).eval (t : ℚ) ≠ 0)) ↔
        (U ≠ 0 ∧ U.natDegree < V.natDegree ∧ (U.eval t ≠ 0 ∨ V.eval t ≠ 0)) := by
      simp only [hev, ne_eq, Int.cast_eq_zero, hdeg, hU, hUm, not_false_eq_true, true_and]
    by_cases hb : U ≠ 0 ∧ U.natDegree < V.natDegree ∧ (U.eval t ≠ 0 ∨ V.eval t ≠ 0)
    · rw [ite_eq_left (hAB.mpr hb), decide_eq_true hb]
      rfl
    · rw [ite_eq_right (mt hAB.mp hb), decide_eq_false hb]
      rfl

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The common factor representative uses the remainder-numerator width. -/
theorem integerGcdPair_coeff_bound {p r : ℤ[X]} {size bits : ℕ}
    (hs : p.natDegree + r.natDegree ≤ size)
    (hp : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ bits) (hr : ∀ j, |r.coeff j| ≤ (2 : ℤ) ^ bits) (i : ℕ) :
    |(integerGcdPair p r size).coeff i| ≤ (2 : ℤ) ^ remainderNumeratorBits size bits := by
  have hle : bits ≤ remainderNumeratorBits size bits := by unfold remainderNumeratorBits; omega
  by_cases h0 : p = 0
  · rw [integerGcdPair, ite_eq_left h0]
    exact (hr i).trans (pow_le_pow_right₀ (by decide) hle)
  · rw [integerGcdPair, ite_eq_right h0, integerGcdCandidate]
    split
    · exact (hp i).trans (pow_le_pow_right₀ (by decide) hle)
    · exact integerRemainderNumerator_bound _ _ _ i hs hp hr

end RelativizedClasses
