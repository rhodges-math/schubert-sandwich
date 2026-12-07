import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportLayout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect

/-! # Layer and wire bounds of the dense coefficient importer -/

namespace RelativizedClasses

open PolynomialSystems

/-- The input conversion adds a fixed number of layers to the carry adder. -/
theorem signedInputSchedule_depth (q : ℕ) : (signedInputSchedule q).depth = 2 * q + 16 := by
  change (0 + (1 + (0 + (1 + ((0 + (1 + (carryAdderSchedule q).depth)) +
    (1 + 0)))))) + (1 + 3) = 2 * q + 16
  rw [carryAdder_depth]
  omega

/-- All coefficients share one conversion depth, with two routing layers
around the bank. -/
theorem renegarCoefficientImportSchedule_depth (shape : RealQEShape) (q : ℕ) :
    (renegarCoefficientImportSchedule shape q).depth = 2 * q + 18 := by
  change (0 + (1 + (signedInputSchedule q).depth)) + (1 + 0) = _
  rw [signedInputSchedule_depth]
  omega

end RelativizedClasses
