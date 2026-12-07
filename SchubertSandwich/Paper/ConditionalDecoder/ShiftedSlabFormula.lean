import SchubertSandwich.Paper.ConditionalDecoder.SlabRealFormula
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedAtomBounds

/-! # The indexed integer formula for a dyadic endpoint step -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems RealAlgebraicSets Set

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

variable [DecidableEq ι]

end Sandwich
