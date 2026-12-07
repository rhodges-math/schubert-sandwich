import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabAtoms
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedEquationBounds
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedWeakBounds

/-! # An explicit bit bound for the dyadically cleared atom table -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

private theorem shiftedSlabAtom_coeffMagnitude (literals : Fin p.size → ℚ) {bits : ℕ}
    (hl : ∀ i r, p.gate i = .constant r →
      (literals i).num.natAbs.size + (literals i).den.size ≤ bits)
    (lo : ι → ℤ) (hlo : ∀ i, (lo i).natAbs ≤ 1) (out : Fin d → Fin p.size)
    (Dout : Fin d → ι → Fin p.size) (b s : ℕ) (hs : s ≤ L) (a : Fin L → Bool)
    (ha : ∀ i : Fin d, targetPrefix b (targetCoordinateNumber i) s a ≤ 1)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (i : TargetSlabAtomLabel p d) :
    CoeffMagnitudeLe (shiftedSlabAtom p literals lo out Dout b s a m pivot i)
      ((2 * d + 5) * max (2 ^ bits) (slabDenominator b d L)) := by
  have hw : Function.Injective (targetSlabAtomWire (d := d) p) := by
    intro x y h
    apply (Fintype.equivFin (TargetSlabWires (d := d) p)).injective
    exact Fin.castSucc_injective _ h
  rcases i with ⟨⟨j, e⟩, i⟩ | (i | _)
  · have he := shiftedSlabEquations_coeff_le p literals hl out b s hs a ha pivot j e i
    exact (he.rename _ hw).mono (Nat.mul_le_mul_right _ (by omega))
  · have he := shiftedSlabWeak_coeff_le p lo hlo Dout b m i
    exact (he.rename _ hw).mono (Nat.mul_le_mul (by omega) (le_max_right _ _))
  · refine (((CoeffMagnitudeLe.coordinate _).mul_constant _).add
      ((CoeffMagnitudeLe.coordinate _).mul_constant _) |>.sub
        ((CoeffMagnitudeLe.coordinate _).mul_constant _)).mono ?_
    simp only [Int.natAbs_natCast, mul_one]
    have h := slabClearedRadius_le b d L
    have h' : 3 * slabDenominator b d L ≤ (2 * d + 5) * max (2 ^ bits) (slabDenominator b d L) :=
      Nat.mul_le_mul (by omega) (le_max_right _ _)
    omega

end Sandwich
