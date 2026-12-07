import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankCompose
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.GramPencilBankResources
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBankResources

/-! # Width and depth of the physical Sylvester Gram coefficient circuit -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

/-- The full composition has cubic depth in the binary address parameter. -/
theorem sylvesterGramPencil_depth_le (q size base count width : ℕ) :
    (sylvesterGramPencilSchedule q size base count width).depth ≤ 336 * (q + 1) ^ 3 := by
  let P := polynomialMatrixProductSchedule q size size size
  have hP : P.depth ≤ 64 * (q + 1) ^ 3 := by
    change (polynomialMatrixProductSchedule q size size size).depth ≤ _
    rw [gramPolynomialProduct_depth]
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  have h := gramPencilDeterminant_depth_le P q size base count width 0
    (densePolynomialSumBank q q).width
  exact h.trans ((Nat.add_le_add_right hP _).trans (by rw [← Nat.add_mul]))

end RelativizedClasses
