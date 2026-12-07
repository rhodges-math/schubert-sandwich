import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabEquations

/-! # Dyadically cleared slab inequalities -/

noncomputable section

namespace Sandwich

open MvPolynomial

variable {ι : Type*} {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p

/-- Evaluate the derivative row as an integer polynomial in the derivative wires. -/
def integralSlabRow (Dout : Fin d → ι → Fin p.size) (j : ι) : MvPolynomial W ℤ :=
  ∑ i : Fin d, X (.inl (.inr (.inl i))) * X (.inr (Dout i j))

private theorem map_integralSlabRow (Dout : Fin d → ι → Fin p.size) (j : ι) :
    map (Int.castRingHom ℝ) (integralSlabRow p Dout j) = targetSlabRow p Dout j := by
  simp [integralSlabRow, targetSlabRow]

/-- Weak inequalities use the common denominator, including the squared bin bounds. -/
def shiftedSlabWeak (lo : ι → ℤ) (Dout : Fin d → ι → Fin p.size)
    (b : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    TargetSlabWeakIndex ι d → MvPolynomial W ℤ :=
  let D : ℤ := slabDenominator b d L
  let cap : ℤ := (d : ℤ) * slabClearedRadius b d L
  fun r => match r with
  | .inl (j, upper) => if upper then C D - C D * X (.inl (.inl j))
      else C D * X (.inl (.inl j)) - C (D * lo j)
  | .inr (.inl (j, upper)) => if upper then C cap - C D * integralSlabRow p Dout j
      else C cap + C D * integralSlabRow p Dout j
  | .inr (.inr (i, k)) => Fin.cases
      (C D * X (.inl (.inr (.inl i))) ^ 2 - C (slabClearedLowerSq b d L (m i) : ℤ))
      (fun k => Fin.cases
        (C (slabClearedUpperSq b d L (m i) : ℤ) - C D * X (.inl (.inr (.inl i))) ^ 2)
        (fun _ => C D - C D * X (.inl (.inr (.inr i))) ^ 2) k) k

end Sandwich
