import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Bank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # Width and depth of the outer gradient pencil bank -/

namespace RelativizedClasses

/-- Each coefficient passes through one subtraction and one multiplication. -/
theorem outerPencilBank_depth (S : LayerSchedule) (q n B : ℕ)
    (perturbation : ℕ → ℕ → ℕ → AddressedGate) :
    (outerPencilBank S q n B perturbation).depth = S.depth + (q * (2 * q + 9) + 2 * q + 13) := by
  change S.depth + (1 + (wordSubtractSchedule q).depth) + (1 + (productSchedule q).depth) = _
  rw [PolynomialSystems.Berkowitz.wordSubtractSchedule_depth, productSchedule_depth]
  omega

end RelativizedClasses
