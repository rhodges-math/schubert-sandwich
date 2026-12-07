import SchubertSandwich.Paper.ConditionalDecoder.ShiftedVariableReads
import SchubertSandwich.Paper.ConditionalDecoder.SlabPrefixReads

/-! # Compact coefficient access in the slab equations -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι ν : Type*} [DecidableEq ν] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p

/-- The signed maximum equation uses one common shift. -/
def slabMaximumCoefficient (wire : W → ν) (b : ℕ) (atIndex : Fin d) (negative : Bool)
    (e : ν →₀ ℕ) : ShiftedCoefficient :=
  ⟨linearWireCoefficient e (wire (.inl (.inr (.inl atIndex)))) -
    (if 0 = e then if negative then -1 else 1 else 0), b * slabShiftBudget d L⟩

/-- An off-pivot variable coefficient is a shifted output or a shifted slack. -/
def slabOffPivotVariableCoefficient (wire : W → ν) (out : Fin d → Fin p.size)
    (b s : ℕ) (i : Fin d) (e : ν →₀ ℕ) : ShiftedCoefficient :=
  shiftedVariableCoefficient (X (wire (.inr (out i))))
    (b * slabShiftBudget d L) (wire (.inl (.inr (.inr i))))
    ⟨-3, b * (slabShiftBudget d L - targetCoordinateNumber i * s)⟩ e

end Sandwich
