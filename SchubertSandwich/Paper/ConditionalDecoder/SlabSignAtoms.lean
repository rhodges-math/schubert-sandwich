import SchubertSandwich.Paper.ConditionalDecoder.SlabUnscaledProjection
import SchubertSandwich.Paper.ConditionalDecoder.SlabRationalAtoms
import SchubertSandwich.PolynomialSystems.DecoderEncoding.FiniteSignAlternatives

/-! # Integer-polynomial atoms for the unscaled chart projection -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems RealAlgebraicSets Set

variable {ι : Type*} [Fintype ι] {d : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "k" => Fintype.card W

/-- One entry for each signed equation, shared weak inequality, and output equation. -/
abbrev TargetSlabAtomLabel {ι : Type*} (p : TargetRationalProgram ι) (d : ℕ) :=
  ((Fin d × Bool) × (Fin p.size ⊕ (Unit ⊕ Fin d))) ⊕ (TargetSlabWeakIndex ι d ⊕ Unit)

/-- The chart wires occupy the quantified coordinates, followed by the free output variable. -/
def targetSlabAtomWire (w : W) : Fin (k + 1) := ((Fintype.equivFin W) w).castSucc

/-- Equations are tested for zero and weak inequalities for nonnegative value. -/
def targetSlabAtomSign : TargetSlabAtomLabel p d → SignTest
  | .inl _ | .inr (.inr _) => .eq
  | .inr (.inl _) => .ge

end Sandwich
