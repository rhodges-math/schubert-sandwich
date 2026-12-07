import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabInequalities
import SchubertSandwich.Paper.ConditionalDecoder.SlabSignAtoms

/-! # The explicit integer-polynomial table of a dyadic slab query -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "k" => Fintype.card W

/-- The cleared unscaled query. The only table-dependent coefficients are the center numerators. -/
def shiftedSlabAtom (literals : Fin p.size → ℚ) (lo : ι → ℤ) (out : Fin d → Fin p.size)
    (Dout : Fin d → ι → Fin p.size) (b s : ℕ) (a : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d) :
    TargetSlabAtomLabel p d → MvPolynomial (Fin (k + 1)) ℤ
  | .inl (bin, i) => rename (targetSlabAtomWire p)
      (shiftedSlabEquations p literals out b s a pivot bin.1 bin.2 i)
  | .inr (.inl i) => rename (targetSlabAtomWire p) (shiftedSlabWeak p lo Dout b m i)
  | .inr (.inr _) =>
      let D : ℤ := slabDenominator b d L
      let T : ℤ := slabClearedRadius b d L
      C D * X (targetSlabAtomWire p (.inr (out pivot))) +
        C T * X (targetSlabAtomWire p (.inl (.inr (.inr pivot)))) - C D * X (Fin.last k)

end Sandwich
