import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Shape
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Tolerance
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabFormula

/-! # Reading squared slab atoms on an assignment -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} [Fintype ι] {f d L : ℕ}
  (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

local notation "W" => TargetSlabWires (d := d) p
local notation "A" => TargetSlabAtomLabel p d
local notation "V" => squaredSlabVars f p.size d

end Sandwich
