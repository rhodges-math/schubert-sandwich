import SchubertSandwich.Paper.ConditionalTargetLiftProjection

/-! # Reading the pivot from the original quadratic chart equations -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set

variable {ι : Type*} [DecidableEq ι] {d : ℕ}
  (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p

/-- The value of the projected output written in the original arithmetic wire variables. -/
def targetSlabRawOutput (box : TargetSlab d) (out : Fin d → Fin p.size) (τ : ℝ)
    (z : W → ℝ) : ℝ := z (.inr (out box.pivot)) + τ * z (.inl (.inr (.inr box.pivot)))

end Sandwich
