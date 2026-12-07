import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitLayout
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportResource

/-! # Resources for the normalized coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems

/-- The two input conversions take a fixed affine function of the modular word exponent. -/
theorem renegarInitSchedule_depth (shape : RealQEShape) (q w radix : ℕ) :
    (renegarInitSchedule shape q w radix).depth = 2 * w + 19 := by
  rw [renegarInitSchedule_depth_fromImport, renegarCoefficientImportSchedule_depth]

end RelativizedClasses
