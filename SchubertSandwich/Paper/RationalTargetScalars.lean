import SchubertSandwich.Paper.ParameterFP

/-! # Cleared scalars on a dyadic source mesh

The center evaluator's denominator also clears the half-mesh, affine
error, and full-mesh conditioning budget at any dyadic exponent.
-/

namespace Sandwich

open Complexity LinearProgramming

/-- Exponent of the common center denominator. -/
def centerScaleExponent (n p : ℕ) : ℕ := cubeEvaluationPrecision n p + 2

/-- Common positive center denominator at an arbitrary mesh. -/
def centerScale (n p : ℕ) : ℤ := 2 ^ centerScaleExponent n p

/-- The half-mesh at the center denominator. -/
def centerRadiusNum (n p : ℕ) : ℤ := 2 ^ (centerScaleExponent n p - (p + 1))

/-- The affine error at the center denominator. -/
def centerErrorNum (n p : ℕ) : ℤ :=
  (coverBound n : ℤ) * 2 ^ (centerScaleExponent n p - (2 * p + 2))

/-- The inverse-test budget at the center denominator. -/
def centerGoodNum (n p : ℕ) : ℤ :=
  2 ^ (centerScaleExponent n p - 3 * p) +
    (coverBound n : ℤ) * 2 ^ (centerScaleExponent n p - p)

/-- The denominator is strictly positive. -/
theorem centerScale_pos (n p : ℕ) : 0 < centerScale n p := by
  unfold centerScale
  positivity

private theorem shifted_pow_fraction (a b : ℕ) (hb : b ≤ a) :
    (2 : ℚ) ^ (a - b) / 2 ^ a = ((2 : ℚ) ^ b)⁻¹ := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hb, pow_add]
  field_simp

/-- Dividing the radius numerator gives half a mesh step. -/
theorem centerRadiusNum_fraction (n p : ℕ) :
    (centerRadiusNum n p : ℚ) / (centerScale n p : ℚ) =
      ((2 : ℚ) ^ p)⁻¹ / 2 := by
  have hp : p + 1 ≤ centerScaleExponent n p := by
    unfold centerScaleExponent cubeEvaluationPrecision
    omega
  simp only [centerRadiusNum, centerScale, Int.cast_pow, Int.cast_ofNat,
    shifted_pow_fraction _ _ hp, pow_succ]
  field_simp

/-- Dividing the error numerator gives the affine error radius. -/
theorem centerErrorNum_fraction (n p : ℕ) :
    (centerErrorNum n p : ℚ) / (centerScale n p : ℚ) =
      (coverBound n : ℚ) * (((2 : ℚ) ^ p)⁻¹) ^ 2 / 4 := by
  have hp : 2 * p + 2 ≤ centerScaleExponent n p := by
    unfold centerScaleExponent cubeEvaluationPrecision
    omega
  simp only [centerErrorNum, centerScale, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, mul_div_assoc, shifted_pow_fraction _ _ hp, pow_add]
  rw [Nat.mul_comm 2 p, pow_mul]
  norm_num
  field_simp
  simp

/-- Dividing the budget numerator gives the evaluation error plus the full-mesh derivative term. -/
theorem centerGoodNum_fraction (n p : ℕ) :
    (centerGoodNum n p : ℚ) / (centerScale n p : ℚ) =
      (((2 : ℚ) ^ p)⁻¹) ^ 3 + (coverBound n : ℚ) * ((2 : ℚ) ^ p)⁻¹ := by
  have hp : 3 * p ≤ centerScaleExponent n p := by
    unfold centerScaleExponent cubeEvaluationPrecision
    omega
  simp only [centerGoodNum, centerScale, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, add_div, mul_div_assoc, shifted_pow_fraction _ _ hp,
    shifted_pow_fraction _ p (by omega : p ≤ centerScaleExponent n p)]
  rw [Nat.mul_comm, pow_mul, inv_pow]

section WordFunctions

variable {N P W : List Bool → ℕ}

/-- The center denominator exponent has a unary polynomial-time computation. -/
theorem centerScaleExponent_unary (hN : UnaryFn N) (hP : UnaryFn P) :
    UnaryFn fun y => centerScaleExponent (N y) (P y) :=
  (((UnaryFn.const 3).mul hP).add (coordinateDimension_unary hN)).add (UnaryFn.const 6)
    |>.of_eq (fun _ => by simp only [centerScaleExponent, cubeEvaluationPrecision])

/-- The unscaled denominator is a polynomial-time word. -/
theorem centerScale_wordFn (hN : UnaryFn N) (hP : UnaryFn P) (hW : UnaryFn W) :
    WordFn W fun y => centerScale (N y) (P y) :=
  (WordFn.const hW 2).pow (centerScaleExponent_unary hN hP)

/-- The unscaled radius numerator is a polynomial-time word. -/
theorem centerRadiusNum_wordFn (hN : UnaryFn N) (hP : UnaryFn P) (hW : UnaryFn W) :
    WordFn W fun y => centerRadiusNum (N y) (P y) :=
  (WordFn.const hW 2).pow ((centerScaleExponent_unary hN hP).sub (hP.add (UnaryFn.const 1)))

/-- The unscaled affine error numerator is a polynomial-time word. -/
theorem centerErrorNum_wordFn (hN : UnaryFn N) (hP : UnaryFn P) (hW : UnaryFn W) :
    WordFn W fun y => centerErrorNum (N y) (P y) :=
  (WordFn.ofNat hW (coverBound_unary hN)).mul ((WordFn.const hW 2).pow
    ((centerScaleExponent_unary hN hP).sub (((UnaryFn.const 2).mul hP).add (UnaryFn.const 2))))

/-- The inverse-test budget numerator is a polynomial-time word. -/
theorem centerGoodNum_wordFn (hN : UnaryFn N) (hP : UnaryFn P) (hW : UnaryFn W) :
    WordFn W fun y => centerGoodNum (N y) (P y) :=
  ((WordFn.const hW 2).pow ((centerScaleExponent_unary hN hP).sub ((UnaryFn.const 3).mul hP))).add
    ((WordFn.ofNat hW (coverBound_unary hN)).mul
      ((WordFn.const hW 2).pow ((centerScaleExponent_unary hN hP).sub hP)))

end WordFunctions

end Sandwich
