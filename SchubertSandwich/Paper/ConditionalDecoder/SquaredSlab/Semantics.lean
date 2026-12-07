import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.AtomSemantics
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Projection

/-! # The one-block formula has exactly the prescribed projected set -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems RealAlgebraicSets Set

variable {ι : Type*} [Fintype ι] {f d L : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
local notation "W" => TargetSlabWires (d := d) p
local notation "A" => TargetSlabAtomLabel p d
local notation "V" => squaredSlabVars f p.size d

/-- The exact squared derivative condition implies the linear bound on the row. -/
theorem squaredSlabTolerance_le_coarse (full : Bool) (b d L : ℕ) {r : ℝ}
    (h : r ^ 2 ≤ squaredSlabTolerance full b d L) :
    |r| ≤ (d : ℝ) * encodedTargetRadius b d L := by
  have hτ : 0 ≤ encodedTargetRadius b d L := by unfold encodedTargetRadius targetRadix; positivity
  cases full
  · rw [(squaredSlabTolerance_face b d L r).mp h, abs_zero]
    positivity
  · exact ((squaredSlabTolerance_full b d L r).mp h).trans (chartNormal_sqrt_mul_le hτ)

end Sandwich
