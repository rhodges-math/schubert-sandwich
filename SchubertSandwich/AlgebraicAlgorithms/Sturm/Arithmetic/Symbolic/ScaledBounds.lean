import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Scaled
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.EndpointBounds

/-! # Resource bounds for the final cleared remainder test -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent PolynomialSystems.Berkowitz
open scoped Polynomial

private theorem scaledHold_width_le {q count : ℕ} (hc : count ≤ 2 ^ q) :
    WithinExponent (3 * q + 2) (sturmScaledInputWidth q count) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hTwo : WithinExponent 1 2 := le_rfl
  have hOne : WithinExponent 0 1 := le_rfl
  have h := ((hTwo.mul hc).add hOne).mul (hN.mul hN)
  exact h.mono (by omega)

private theorem scaledInput_width_le {q count ec width : ℕ} (t : SturmMatrixTag)
    (ht : t.order + 1 ≤ 2 ^ q) (hc : count ≤ 2 ^ q) (he : ec + 1 ≤ 2 ^ q) :
    WithinExponent (11 * q + 8) (sturmScaledArithmeticFrame q t count ec width).width := by
  let W := sturmScaledInputWidth q count
  let S := sturmRowArithmetic q t count ec width
  change WithinExponent (11 * q + 8) (max W (S.width + W))
  have hW := scaledHold_width_le hc
  have hS : WithinExponent (11 * q + 7) S.width := sturmRowArithmetic_width_le t ht hc he
  exact max_le (hW.mono (by omega)) ((hS.add hW).mono (by omega))

private theorem coefficientOp_width {q : ℕ} (subtraction : Bool) :
    WithinExponent (2 * q + 4) (polynomialCoefficientOp q subtraction).width := by
  cases subtraction
  · exact carryAdder_width_le q
  · exact subtractWidth_le q

private theorem linearOp_width_le (q : ℕ) (subtraction : Bool) :
    WithinExponent (3 * q + 4) (densePolynomialLinearOp q subtraction).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hTwo : WithinExponent 1 2 := le_rfl
  change WithinExponent (3 * q + 4)
    (max (max (2 * (2 ^ q * 2 ^ q)) (2 ^ q * (polynomialCoefficientOp q subtraction).width))
      (2 ^ q * 2 ^ q))
  exact max_le
    (max_le ((hTwo.mul (hN.mul hN)).mono (by omega))
      ((hN.mul (coefficientOp_width subtraction)).mono (by omega))) ((hN.mul hN).mono (by omega))

private theorem scaledProducts_width_le {q count ec width power : ℕ} (t : SturmMatrixTag)
    (ht : t.order + 1 ≤ 2 ^ q) (hc : count ≤ 2 ^ q) (he : ec + 1 ≤ 2 ^ q) :
    WithinExponent (11 * q + 8) (sturmScaledProducts q t count ec width power).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  change WithinExponent (11 * q + 8) (max
    (max (sturmScaledArithmeticFrame q t count ec width).width
      ((2 ^ q * 2 ^ q) * (2 ^ q * (convolutionSeparated q).width)))
    (2 ^ q * (2 ^ q * (densePolynomialLinearOp q false).width)))
  have hP := (hN.mul hN).mul (hN.mul (convolutionSeparated_width_le q))
  have hS := hN.mul (hN.mul (linearOp_width_le q false))
  exact max_le (max_le (scaledInput_width_le t ht hc he) (hP.mono (by omega))) (hS.mono (by omega))

private theorem linearOp_depth (q : ℕ) (subtraction : Bool) :
    (densePolynomialLinearOp q subtraction).depth = 2 * q + (if subtraction then 12 else 10) := by
  change 0 + (1 + (polynomialCoefficientOp q subtraction).depth) + (1 + 0) = _
  cases subtraction
  · rw [show (polynomialCoefficientOp q false).depth = _ from carryAdder_depth q]
    change 0 + (1 + (2 * q + 8)) + (1 + 0) = 2 * q + 10
    omega
  · rw [show (polynomialCoefficientOp q true).depth = _ from wordSubtractSchedule_depth q]
    change 0 + (1 + (2 * q + 10)) + (1 + 0) = 2 * q + 12
    omega

/-- The scaled arithmetic schedule has depth at most `448 * (q + 1)^3`. -/
theorem sturmScaledArithmetic_depth_le (q : ℕ) (t : SturmMatrixTag) (count ec width power : ℕ) :
    (sturmScaledArithmetic q t count ec width power).depth ≤ 448 * (q + 1) ^ 3 := by
  change (0 + (1 + (sturmRowArithmetic q t count ec width).depth)) +
    (1 + (0 + q * ((convolutionSeparated q).depth + 1))) +
    (1 + (0 + q * ((densePolynomialLinearOp q false).depth + 1))) +
    (1 + (densePolynomialLinearOp q true).depth) + (1 + (convolutionSeparated q).depth) ≤ _
  rw [convolutionSeparated_depth, linearOp_depth, linearOp_depth]
  have hS := sturmRowArithmetic_depth_le q t count ec width
  simp only [Bool.false_eq_true, ite_false, ite_true] at *
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

end RelativizedClasses
