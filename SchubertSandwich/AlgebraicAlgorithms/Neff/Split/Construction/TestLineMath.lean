import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.IntegerContourVariation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.BoundaryCheck
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdTree
import SchubertSandwich.PolynomialSystems.Roadmaps.SignVariation

/-! # Tests layer: the segment test through an integer common factor

`rationalLineAvoidsRoots p.value a.value b.value` depends only on any integer polynomial `G` whose
normalization is the monic gcd of the two integer components of the exact side record
`integerContourLine p a b degree`: its values at `0, 1` and the Sturm variation of `(G, G')` at
`0, 1`. Every nonzero rescaling (of either sign) of a Sturm pair keeps the variation.
-/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev rat := Int.castRingHom ℚ

/-- A negative common scalar flips every sign. -/
theorem orderedSturmSignList_C_mul_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : K} (hc : c < 0) (p q : K[X]) (x : K) :
    orderedSturmSignList (C c * p) (C c * q) x = (orderedSturmSignList p q x).map (Option.map
      Bool.not) := by
  unfold orderedSturmSignList
  rw [sturmSeq_mul_left (C_ne_zero.mpr hc.ne) p q, List.map_map, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, eval_mul, eval_C]
  rcases lt_trichotomy (r.eval x) 0 with h | h | h
  · rw [orderedEvaluationSign_pos (mul_pos_of_neg_of_neg hc h), orderedEvaluationSign_neg h]
    rfl
  · rw [h, mul_zero]
    simp [orderedEvaluationSign]
  · rw [orderedEvaluationSign_neg (mul_neg_of_neg_of_pos hc h), orderedEvaluationSign_pos h]
    rfl

/-- Any nonzero common scalar keeps the Sturm variation. -/
theorem signVariation_orderedSturmSignList_C_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0) (p q : K[X]) (x : K) :
    signVariation (orderedSturmSignList (C c * p) (C c * q) x) =
      signVariation (orderedSturmSignList p q x) := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [orderedSturmSignList_C_mul_neg h, signVariation_map_not]
  · rw [orderedSturmSignList_C_mul_pos h]

/-- The Sturm variation of a polynomial and its derivative is that of any nonzero multiple. -/
theorem signVariation_derivative_C_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0) (p : K[X]) (x : K) :
    signVariation (orderedSturmSignList (C c * p) (C c * p).derivative x) =
      signVariation (orderedSturmSignList p p.derivative x) := by
  rw [derivative_C_mul]
  exact signVariation_orderedSturmSignList_C_mul hc p p.derivative x

/-- The boundary common factor is the normalization of any integer common factor representative. -/
theorem rationalLineRootPolynomial_integer {p : GaussianScaledPolynomial} {degree : ℕ}
    (hp : p.numerator.natDegree ≤ degree) (a b : GaussianFraction) (G : ℤ[X])
    (hG : normalize (G.map rat) = normalize (EuclideanDomain.gcd
        (((integerContourLine p a b degree).integerComponentNumerator false degree).map rat)
        (((integerContourLine p a b degree).integerComponentNumerator true degree).map rat))) :
    rationalLineRootPolynomial p.value a.value b.value = normalize (G.map rat) := by
  let L := integerContourLine p a b degree
  have hL : L.value = rationalLinePolynomial p.value a.value b.value :=
    GaussianScaledPolynomial.homogeneousCompose_line_value a b hp
  have hdeg : L.numerator.natDegree ≤ degree := integerContourLine_degree a b degree
  have hs : (1 / (L.denominator : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < L.denominator := by exact_mod_cast L.denominator_pos
    exact one_div_ne_zero this.ne'
  unfold rationalLineRootPolynomial
  dsimp only
  rw [determinantPolynomialGcdInitial_eq, ← hL,
    GaussianScaledPolynomial.rationalComponentPolynomial_value hdeg false,
    GaussianScaledPolynomial.rationalComponentPolynomial_value hdeg true,
    normalizedGcd_mul_constants _ _ hs hs, hG]

/-- The segment test reads `G(0)`, `G(1)` and the two Sturm variations of `(G, G')`. -/
theorem rationalLineAvoidsRoots_integer {p : GaussianScaledPolynomial} {degree : ℕ}
    (hp : p.numerator.natDegree ≤ degree) (a b : GaussianFraction) (G : ℤ[X])
    (hG : normalize (G.map rat) = normalize (EuclideanDomain.gcd
        (((integerContourLine p a b degree).integerComponentNumerator false degree).map rat)
        (((integerContourLine p a b degree).integerComponentNumerator true degree).map rat))) :
    rationalLineAvoidsRoots p.value a.value b.value =
      decide (G.eval 0 ≠ 0 ∧ G.eval 1 ≠ 0 ∧
        signVariation (orderedSturmSignList (G.map rat) (G.map rat).derivative 0) -
          signVariation (orderedSturmSignList (G.map rat) (G.map rat).derivative 1) = 0) := by
  have hg := rationalLineRootPolynomial_integer hp a b G hG
  unfold rationalLineAvoidsRoots
  simp only [hg]
  apply decide_eq_decide.mpr
  by_cases hG0 : G = 0
  · subst hG0
    simp
  · let P := G.map rat
    have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hG0
    have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hPeq : P = C P.leadingCoeff * normalize P := polynomial_eq_leadingCoeff_mul_normalize hP
    have hval (t : ℤ) : (normalize P).eval (t : ℚ) ≠ 0 ↔ G.eval t ≠ 0 := by
      have e : P.eval (t : ℚ) = P.leadingCoeff * (normalize P).eval (t : ℚ) := by
        conv_lhs => rw [hPeq]
        rw [eval_mul, eval_C]
      have e2 : P.eval (t : ℚ) = ((G.eval t : ℤ) : ℚ) := by
        change (G.map (Int.castRingHom ℚ)).eval (t : ℚ) = _
        rw [eval_map]
        exact Polynomial.eval₂_hom (Int.castRingHom ℚ) t
      constructor
      · intro h hz
        apply h
        have : P.leadingCoeff * (normalize P).eval (t : ℚ) = 0 := by rw [← e, e2, hz, Int.cast_zero]
        exact (mul_eq_zero.mp this).resolve_left hc
      · intro h hz
        apply h
        have : ((G.eval t : ℤ) : ℚ) = 0 := by rw [← e2, e, hz, mul_zero]
        exact_mod_cast this
    have hvar (t : ℚ) : signVariation (determinantSturmSignListInitial (normalize P)
        (normalize P).derivative t) = signVariation (orderedSturmSignList P P.derivative t) := by
      rw [determinantSturmSignListInitial_eq]
      conv_rhs => rw [hPeq]
      exact (signVariation_derivative_C_mul hc _ t).symm
    have h0 := hval 0
    have h1 := hval 1
    rw [Int.cast_zero] at h0
    rw [Int.cast_one] at h1
    change ((normalize P).eval 0 ≠ 0 ∧ (normalize P).eval 1 ≠ 0 ∧
        signVariation (determinantSturmSignListInitial (normalize P) (normalize P).derivative 0) -
          signVariation (determinantSturmSignListInitial (normalize P) (normalize P).derivative 1)
            = 0) ↔ _
    rw [hvar 0, hvar 1]
    exact and_congr h0 (and_congr h1 Iff.rfl)

end PolynomialSystems
