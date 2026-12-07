import SchubertSandwich.Paper.ConditionalDecoder.ClearedDyadicSlab
import SchubertSandwich.Paper.ConditionalDecoder.IntegralGateAtoms
import SchubertSandwich.Paper.ConditionalTargetLiftSlab

/-! # Dyadically cleared equations for a target slab -/

noncomputable section

namespace Sandwich

open MvPolynomial

variable {ι : Type*} {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p

/-- The cleared equations use a signed maximum and the shifted dyadic centers and widths. -/
def shiftedSlabEquations (literals : Fin p.size → ℚ) (out : Fin d → Fin p.size)
    (b s : ℕ) (a : Fin L → Bool) (pivot atIndex : Fin d) (negative : Bool) :
    Fin p.size ⊕ (Unit ⊕ Fin d) → MvPolynomial W ℤ
  | .inl i => p.integralEquation literals Sum.inl i
  | .inr (.inl _) => C (slabDenominator b d L : ℤ) *
      X (.inl (.inr (.inl atIndex))) -
      C (if negative then -(slabDenominator b d L : ℤ) else slabDenominator b d L)
  | .inr (.inr i) => if i = pivot then 0 else
      C (slabDenominator b d L : ℤ) * X (.inr (out i)) -
      (C (slabClearedCenter b i s a : ℤ) +
        C (slabClearedWidth b L i s : ℤ) * X (.inl (.inr (.inr i))))

end Sandwich
