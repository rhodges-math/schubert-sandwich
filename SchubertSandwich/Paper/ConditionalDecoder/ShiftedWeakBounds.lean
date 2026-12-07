import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabInequalities
import SchubertSandwich.Paper.ConditionalDecoder.ClearedSlabBounds
import SchubertSandwich.PolynomialSystems.DecoderEncoding.IntegerCoeffBounds

/-! # Coefficient bounds for the cleared slab inequalities -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} {d L : ℕ} (p : TargetRationalProgram ι)

private theorem integralSlabRow_coeff_le (Dout : Fin d → ι → Fin p.size) (j : ι) :
    CoeffMagnitudeLe (integralSlabRow p Dout j) d := by
  unfold integralSlabRow
  let W := TargetSlabWires (d := d) p
  have h := CoeffMagnitudeLe.sum (Finset.univ : Finset (Fin d))
    (fun i => X (.inl (.inr (.inl i)) : W) * X (.inr (Dout i j))) (fun _ => 1)
    (fun _ _ => CoeffMagnitudeLe.variables_mul _ _)
  simpa using h

/-- The derivative row has at most one term per output. The other inequalities have two terms. -/
theorem shiftedSlabWeak_coeff_le (lo : ι → ℤ) (hlo : ∀ i, (lo i).natAbs ≤ 1)
    (Dout : Fin d → ι → Fin p.size) (b : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (r : TargetSlabWeakIndex ι d) : CoeffMagnitudeLe (shiftedSlabWeak p lo Dout b m r)
      ((2 * d + 2) * slabDenominator b d L) := by
  let D := slabDenominator b d L
  have hd : 2 * D ≤ (2 * d + 2) * D := Nat.mul_le_mul_right _ (by omega)
  dsimp only [D] at hd
  rcases r with ⟨j, sign⟩ | (⟨j, sign⟩ | ⟨i, k⟩)
  · cases sign
    · refine (((CoeffMagnitudeLe.coordinate _).mul_constant _).sub
        (CoeffMagnitudeLe.constant _)).mono ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_one]
      have h := Nat.mul_le_mul_left D (hlo j)
      rw [mul_one] at h
      dsimp only [D] at h
      omega
    · refine ((CoeffMagnitudeLe.constant _).sub
        ((CoeffMagnitudeLe.coordinate _).mul_constant _)).mono ?_
      simpa only [Int.natAbs_natCast, mul_one, two_mul] using hd
  · have hrow := (integralSlabRow_coeff_le p Dout j).mul_constant (D : ℤ)
    have hcap := Nat.mul_le_mul_left d (slabClearedRadius_le b d L)
    have hcost : d * slabClearedRadius b d L + D * d ≤ (2 * d + 2) * D := by
      calc
        _ ≤ d * D + D * d := Nat.add_le_add_right hcap _
        _ = (2 * d) * D := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    cases sign
    · refine ((CoeffMagnitudeLe.constant _).add hrow).mono ?_
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hcost
    · refine ((CoeffMagnitudeLe.constant _).sub hrow).mono ?_
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hcost
  · refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) k
    · refine (((CoeffMagnitudeLe.square _).mul_constant _).sub
        (CoeffMagnitudeLe.constant _)).mono ?_
      simp only [Int.natAbs_natCast, mul_one]
      have h := slabClearedLowerSq_le b d L (m i)
      omega
    · refine ((CoeffMagnitudeLe.constant _).sub
        ((CoeffMagnitudeLe.square _).mul_constant _)).mono ?_
      simp only [Int.natAbs_natCast, mul_one]
      have h := slabClearedUpperSq_le b d L (m i)
      omega
    · refine ((CoeffMagnitudeLe.constant _).sub
        ((CoeffMagnitudeLe.square _).mul_constant _)).mono ?_
      simpa only [Int.natAbs_natCast, mul_one, two_mul] using hd

end Sandwich
