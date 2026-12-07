import SchubertSandwich.Paper.ConditionalDecoder.SlabMonomialReads

/-! # Squared derivative constraints with quadratic gate equations -/

noncomputable section
namespace Sandwich
open MvPolynomial

variable {ι ν : Type*} {d : ℕ}

/-- The allowed squared derivative in real coordinates. -/
def squaredSlabTolerance (full : Bool) (b d L : ℕ) : ℝ :=
  if full then (d : ℝ) * encodedTargetRadius b d L ^ 2 else 0

/-- The integral row and the real derivative row evaluate to the same scalar. -/
theorem integralSlabRow_eval (p : TargetRationalProgram ι)
    (Dout : Fin d → ι → Fin p.size) (j : ι) (x : TargetSlabWires (d := d) p → ℝ) :
    eval₂ (Int.castRingHom ℝ) x (integralSlabRow p Dout j) =
      eval x (targetSlabRow p Dout j) := by
  simp [integralSlabRow, targetSlabRow, eval₂_sum]

end Sandwich
