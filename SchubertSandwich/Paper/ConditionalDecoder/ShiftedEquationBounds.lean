import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabEquations
import SchubertSandwich.Paper.ConditionalDecoder.ClearedSlabBounds
import SchubertSandwich.Paper.ConditionalDecoder.IntegralGateBounds

/-! # Coefficient bounds for the cleared slab equations -/

noncomputable section

namespace Sandwich

open PolynomialSystems

/-- Every equation is controlled by the common denominator or by the gate literal width. -/
theorem shiftedSlabEquations_coeff_le {ι : Type*} {d L : ℕ} (p : TargetRationalProgram ι)
    (literals : Fin p.size → ℚ) {bits : ℕ}
    (hl : ∀ i r, p.gate i = .constant r →
      (literals i).num.natAbs.size + (literals i).den.size ≤ bits)
    (out : Fin d → Fin p.size) (b s : ℕ) (hs : s ≤ L) (a : Fin L → Bool)
    (ha : ∀ i : Fin d, targetPrefix b (targetCoordinateNumber i) s a ≤ 1)
    (pivot atIndex : Fin d) (negative : Bool) (i : Fin p.size ⊕ (Unit ⊕ Fin d)) :
    CoeffMagnitudeLe (shiftedSlabEquations p literals out b s a pivot atIndex negative i)
      (5 * max (2 ^ bits) (slabDenominator b d L)) := by
  let D := slabDenominator b d L
  have hM : D ≤ max (2 ^ bits) D := le_max_right _ _
  rcases i with i | (_ | i)
  · have h := le_max_left (2 ^ bits) D
    exact (p.integralEquation_coeff_le literals hl Sum.inl i).mono (by omega)
  · rw [shiftedSlabEquations]
    refine ((CoeffMagnitudeLe.coordinate _).mul_constant _ |>.sub
      (CoeffMagnitudeLe.constant _)).mono ?_
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg,
      Int.natAbs_natCast, mul_one] <;> omega
  · rw [shiftedSlabEquations]
    split
    · exact fun k => by simp
    · refine ((CoeffMagnitudeLe.coordinate _).mul_constant _ |>.sub
        ((CoeffMagnitudeLe.constant _).add ((CoeffMagnitudeLe.coordinate _).mul_constant
          _))).mono ?_
      simp only [Int.natAbs_natCast, mul_one]
      have hcenter := slabClearedCenter_le b i s a (ha i)
      have hwidth := slabClearedWidth_le b i hs
      omega

end Sandwich
