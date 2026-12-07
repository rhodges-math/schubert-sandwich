import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBits
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth

/-! # Candidate bank, arm math (part B, first half)

The translated component pair is the scaled rational pair `shiftU`, `shiftV`; evaluation numerators
are scaled values of `P`; the base of the arm state carries the node record's real coefficient
words and denominator. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The constant term of a Taylor shift with common denominator, as a scaled value. -/
theorem armTaylor_coeff_zero_re (rec : GaussianScaledPolynomial) (a : GaussianFraction) {d : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) :
    (((rec.taylorCommonDenominator a d).numerator.coeff 0).re : ℚ) =
      (rec.value.eval a.value).re * ((rec.denominator * a.denominator ^ d : ℕ) : ℚ) := by
  have h1 := congrArg QuadraticAlgebra.re
    (GaussianScaledPolynomial.coeff_value (rec.taylorCommonDenominator a d) 0)
  rw [GaussianScaledPolynomial.value_taylorCommonDenominator a hdeg, Polynomial.taylor_coeff_zero]
    at h1
  have hpos : ((rec.denominator * a.denominator ^ d : ℕ) : ℚ) ≠ 0 := by
    have := rec.denominator_pos
    have := a.denominator_pos
    positivity
  rw [h1]
  simp only [GaussianFraction.value, GaussianScaledPolynomial.readCoeff]
  change _ = _ / ((rec.denominator * a.denominator ^ d : ℕ) : ℚ) * _
  field_simp

/-- A real coefficient is the corresponding integer numerator divided by the record denominator. -/
theorem coeff_of_record {rec : GaussianScaledPolynomial} {P : ℚ[X]}
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (k : ℕ) :
    P.coeff k = ((rec.numerator.coeff k).re : ℚ) / rec.denominator := by
  have h := congrArg QuadraticAlgebra.re (GaussianScaledPolynomial.coeff_value rec k)
  rw [hP, coeff_map, QuadraticAlgebra.algebraMap_re] at h
  rw [h]
  rfl

/-- The integer evaluation numerator agrees with evaluating the rational polynomial at the dyadic
input. -/
theorem evalNumer_eq {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ}
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d)
    (c : ℕ) (x : ℤ) :
    (evalNumer rec d c x : ℚ) = P.eval ((x : ℚ) / 2 ^ c) * ((rec.denominator * (2 ^ c) ^ d
      : ℕ) : ℚ) := by
  unfold evalNumer
  rw [armTaylor_coeff_zero_re rec (centerFraction c x) hdeg, hP]
  have hv : (centerFraction c x).value = algebraMap ℚ GaussianRational ((x : ℚ) / 2 ^ c) := by
    apply QuadraticAlgebra.ext
    · show ((x : ℤ) : ℚ) / ((2 ^ c : ℕ) : ℚ) = (x : ℚ) / 2 ^ c
      push_cast
      rfl
    · show ((0 : ℤ) : ℚ) / ((2 ^ c : ℕ) : ℚ) = 0
      simp
  rw [hv, eval_map, eval₂_at_apply, QuadraticAlgebra.algebraMap_re]
  rfl

private theorem shiftPoint_value (Ep Em : ℕ) :
    (shiftPoint Ep Em).value = (⟨0, (2 : ℚ) ^ ((Ep : ℤ) - Em)⟩ : GaussianRational) := by
  apply QuadraticAlgebra.ext
  · simp [GaussianFraction.value, shiftPoint]
  · simp only [GaussianFraction.value, shiftPoint]
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    push_cast
    rfl

private theorem shiftRecord_value {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ}
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d)
    (Ep Em : ℕ) : (shiftRecord rec d Ep Em).value = shiftedGaussian P ((Ep : ℤ) - Em) := by
  rw [shiftRecord, GaussianScaledPolynomial.value_taylorCommonDenominator _ hdeg, hP,
    shiftedGaussian,
    Polynomial.taylor_apply, shiftPoint_value]

/-- A shifted integer component is the corresponding rational component with denominators
cleared. -/
theorem shiftComp_map {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ}
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d)
    (Ep Em : ℕ) (im : Bool) :
    (shiftComp rec d Ep Em im).map (Int.castRingHom ℚ) =
      C ((rec.denominator * (2 ^ Em) ^ d : ℕ) : ℚ) *
        (if im then shiftV P ((Ep : ℤ) - Em) else shiftU P ((Ep : ℤ) - Em)) := by
  have hnd := shiftRecord_natDegree_le rec d Ep Em
  have hv := GaussianScaledPolynomial.rationalComponentPolynomial_value hnd im
  rw [shiftRecord_value hP hdeg] at hv
  have hden : ((shiftRecord rec d Ep Em).denominator : ℚ) = ((rec.denominator * (2 ^ Em) ^
    d : ℕ) : ℚ) :=
    rfl
  have hpos : ((rec.denominator * (2 ^ Em) ^ d : ℕ) : ℚ) ≠ 0 := by
    have := rec.denominator_pos
    positivity
  have key : (if im then shiftV P ((Ep : ℤ) - Em) else shiftU P ((Ep : ℤ) - Em)) =
      rationalComponentPolynomial (shiftedGaussian P ((Ep : ℤ) - Em)) im := by
    cases im <;> rfl
  rw [key, hv, hden, ← mul_assoc, ← C_mul, mul_one_div_cancel hpos, C_1, one_mul]

/-- The real component has degree `d` and the imaginary component degree `d - 1`. -/
theorem shiftComp_natDegree {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ GaussianRational))
    (hdeg : rec.numerator.natDegree ≤ d) (Ep Em : ℕ) :
    (shiftComp rec d Ep Em false).natDegree = d ∧ (shiftComp rec d Ep Em true).natDegree
      = d - 1 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hPd; omega
  have hpos : ((rec.denominator * (2 ^ Em) ^ d : ℕ) : ℚ) ≠ 0 := by
    have := rec.denominator_pos
    positivity
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  constructor
  · rw [← natDegree_map_eq_of_injective hinj, shiftComp_map hP hdeg, ite_eq_right
    Bool.false_ne_true,
      natDegree_C_mul hpos, shiftU_natDegree _ hP0, hPd]
  · rw [← natDegree_map_eq_of_injective hinj, shiftComp_map hP hdeg, ite_eq_left rfl,
      natDegree_C_mul hpos, shiftV_natDegree _ (hPd ▸ hd), hPd]

/-- The signed slot exponent splits into separate natural numerator and denominator shifts. -/
theorem slotExponent_eq (c d e : ℕ) :
    (d : ℚ) * 2 ^ slotExponent c d e = (d : ℚ) * 2 ^ (e - (c + d)) / 2 ^ ((c + d) - e) := by
  have h : slotExponent c d e = ((e - (c + d) : ℕ) : ℤ) - ((c + d - e : ℕ) : ℤ) := by
    unfold slotExponent
    omega
  rw [h, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]

/-- The half mean of the roots uses the signed next-to-leading numerator coefficient. -/
theorem meanPoint_half {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) :
    meanPoint P / 2 =
      ((-(rec.numerator.coeff (d - 1)).re : ℤ) : ℚ) / ((rec.denominator * (d * 2 ^ 1) : ℕ)
        : ℚ) := by
  have hden : (rec.denominator : ℚ) ≠ 0 := by have := rec.denominator_pos; positivity
  have hd' : (d : ℚ) ≠ 0 := by have : (0 : ℚ) < d := by exact_mod_cast hd
                               exact this.ne'
  unfold meanPoint
  rw [nextCoeff_of_natDegree_pos (by omega), hPd, coeff_of_record hP]
  push_cast
  field_simp

/-- A half displacement between two rational roots plus a dyadic shift has an integer fraction
form. -/
theorem root_point_half (a b cc e : ℤ) (hb : b ≠ 0) (he : e ≠ 0) (d Ep Em : ℕ) (σ : ℤ) :
    ((a : ℚ) / b - cc / e + σ * ((d : ℚ) * 2 ^ Ep / 2 ^ Em)) / 2 =
      ((((a * e - cc * b) * (b * e)) * ((1 * 2 ^ Em : ℕ) : ℤ) +
          ((b * e) * (b * e)) * ((d * 2 ^ Ep : ℕ) : ℤ) * σ : ℤ) : ℚ) /
        ((((b * e) * (b * e)) * ((1 * 2 ^ (Em + 1) : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he
  push_cast
  field_simp
  ring

/-! ## The base record -/

private theorem armRecordBits_coeff {q : ℕ} (p : GaussianScaledPolynomial) (k b : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) p ⟨gaussianCoefficientAddress q false k.val b.val, by
      have := gaussianCoefficientAddress_lt (q := q) false k b; have := Nat.two_pow_pos q
      unfold scaledPolynomialRecordWidth; omega⟩ =
      modularBit (((p.numerator.coeff k.val).re : ℤ) : Word q) b := by
  unfold scaledPolynomialRecordBits polynomialWithDenominatorBits
  rw [dite_eq_left (gaussianCoefficientAddress_lt false k b)]
  rw [gaussianPolynomialBits_component _ false k b, coeff_map,
    PolynomialSystems.QuadraticComponents.component_false,
    gaussianWordReduction_re]

private theorem armRecordBits_den {q : ℕ} (p : GaussianScaledPolynomial) (b : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) p ⟨gaussianCoefficientCapacity q + b.val,
      Nat.add_lt_add_left b.isLt _⟩ = modularBit (p.denominator : Word q) b :=
  polynomialDenominatorBits_read _ _ b

/-- The first record's real numerator and denominator agree with the initial word reads. -/
theorem baseWords_record (q : ℕ) (rec : GaussianScaledPolynomial) :
    BaseWords q (fun t => if h : t < recordWidth q then scaledPolynomialRecordBits (q :=
      q) rec ⟨t, h⟩
      else false) (fun k => (rec.numerator.coeff k).re) rec.denominator := by
  have hn := Nat.two_pow_pos q
  constructor
  · intro k hk b hb
    have hlt : k * 2 ^ q + b < recordWidth q := by
      have : (k + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul] at this
      unfold recordWidth; omega
    simp only [dite_eq_left hlt]
    have e := armRecordBits_coeff rec (q := q) ⟨k, hk⟩ ⟨b, hb⟩
    simp only [gaussianCoefficientAddress, Bool.toNat_false, zero_mul, zero_add] at e
    exact e
  · intro b hb
    have hlt : 2 * (2 ^ q * 2 ^ q) + b < recordWidth q := by unfold recordWidth; omega
    simp only [dite_eq_left hlt]
    rw [Int.cast_natCast]
    exact armRecordBits_den rec (q := q) ⟨b, hb⟩

/-- The initial input words give the represented scaled polynomial record. -/
theorem baseRecord_record (q : ℕ) (rec : GaussianScaledPolynomial) :
    BaseRecord q (fun t => if h : t < recordWidth q then scaledPolynomialRecordBits (q :=
      q) rec ⟨t, h⟩
      else false) rec := by
  intro t h
  simp only [dite_eq_left h]

end RelativizedClasses
