import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.PositiveRemainder
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.AffineWords
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.IntegerComponents
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TriangleCounts

/-! # Transfer the directed-side variation to two integer polynomials -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev rat := Int.castRingHom ℚ

/-- Correct the starting pair when the imaginary degree exceeds the real degree. -/
noncomputable def integerContourSturmPair (p q : ℤ[X]) : ℤ[X] × ℤ[X] :=
  if p = 0 then (0, 0)
  else if p.degree < q.degree then
    let scale := positiveRemainderFactor q p
    (C scale * p, positiveRemainderNumerator q p)
  else (p, q)

/-- Clearing the starting pair preserves the signed Sturm list exactly. -/
theorem integerContourSturmPair_signs (p q : ℤ[X]) (t : ℚ) :
    let P := p.map rat
    let Q := q.map rat
    let mapped := integerContourSturmPair p q
    orderedSturmSignList (mapped.1.map rat) (mapped.2.map rat) t =
      orderedSturmSignList P (if P.degree < Q.degree then Q % P else Q) t := by
  intro P Q mapped
  let inj : Function.Injective rat := Int.cast_injective
  by_cases hp : p = 0
  · simp [mapped, integerContourSturmPair, hp, P, orderedSturmSignList]
  · have degree : P.degree < Q.degree ↔ p.degree < q.degree := by
      change (p.map rat).degree < (q.map rat).degree ↔ _
      rw [degree_map_eq_of_injective inj, degree_map_eq_of_injective inj]
    by_cases h : p.degree < q.degree
    · dsimp only [mapped, integerContourSturmPair]
      rw [ite_eq_right hp, ite_eq_left h, ite_eq_left (degree.mpr h)]
      exact positiveRemainderNumerator_signs hp t
    · dsimp only [mapped, integerContourSturmPair]
      rw [ite_eq_right hp, ite_eq_right h, ite_eq_right (fun h' => h (degree.mp h'))]

/-- The exact affine side in a shared-denominator Gaussian representation. -/
noncomputable def integerContourLine (p : GaussianScaledPolynomial) (a b : GaussianFraction)
    (degree : ℕ) : GaussianScaledPolynomial :=
  p.homogeneousCompose (GaussianScaledPolynomial.affinePolynomial a (b.add a.neg)) degree

/-- The padded arithmetic line still has degree at most the input degree. -/
theorem integerContourLine_degree {p : GaussianScaledPolynomial} (a b : GaussianFraction)
    (degree : ℕ) :
    (integerContourLine p a b degree).numerator.natDegree ≤ degree := by
  let A := GaussianScaledPolynomial.affinePolynomial a (b.add a.neg)
  exact (GaussianScaledPolynomial.homogeneousCompose_natDegree_le p A degree).trans
    ((Nat.mul_le_mul_left _ (GaussianScaledPolynomial.affinePolynomial_degree_le a (b.add
      a.neg))).trans_eq (mul_one _))

/-- The rational directed side of an integer pair has the same ordered variation. -/
theorem integerContourLine_variation {p : GaussianScaledPolynomial} {degree : ℕ}
    (hp : p.numerator.natDegree ≤ degree) (a b : GaussianFraction) (t : ℚ) :
    let line := integerContourLine p a b degree
    let realPart := line.integerComponentNumerator false degree
    let imagPart := line.integerComponentNumerator true degree
    let rows := integerContourSturmPair realPart imagPart
    signVariation (orderedSturmSignList (rows.1.map rat) (rows.2.map rat) t) =
      rationalContourVariation p.value a.value b.value t := by
  intro line realPart imagPart rows
  let u := realPart.map rat
  let v := imagPart.map rat
  let scale := 1 / (line.denominator : ℚ)
  let raw := rationalLinePolynomial p.value a.value b.value
  have hscale : 0 < scale := by
    have h : (0 : ℚ) < line.denominator := by exact_mod_cast line.denominator_pos
    exact div_pos (by decide) h
  have rawEq : line.value = raw :=
    GaussianScaledPolynomial.homogeneousCompose_line_value a b hp
  have hreal : rationalComponentPolynomial raw false = C scale * u := by
    rw [← rawEq]
    exact GaussianScaledPolynomial.rationalComponentPolynomial_value (integerContourLine_degree
      a b degree) false
  have himag : rationalComponentPolynomial raw true = C scale * v := by
    rw [← rawEq]
    exact GaussianScaledPolynomial.rationalComponentPolynomial_value (integerContourLine_degree
      a b degree) true
  have start : (if (C scale * u).degree < (C scale * v).degree then (C scale * v) % (C scale * u)
    else C scale * v) = C scale * (if u.degree < v.degree then v % u else v) := by
    rw [degree_C_mul_of_isUnit (Ne.isUnit hscale.ne'), degree_C_mul_of_isUnit (Ne.isUnit
      hscale.ne')]
    split <;> simp only [mul_mod_mul_left]
  rw [integerContourSturmPair_signs]
  change signVariation (orderedSturmSignList u (if u.degree < v.degree then v % u else v) t) = _
  unfold rationalContourVariation
  change _ = signVariation (determinantSturmSignListInitial
    (rationalComponentPolynomial raw false) _ t)
  rw [determinantSturmSignListInitial_eq, hreal, himag, determinantPolynomialRemainder_eq, start,
    orderedSturmSignList_C_mul_pos hscale]

end PolynomialSystems
