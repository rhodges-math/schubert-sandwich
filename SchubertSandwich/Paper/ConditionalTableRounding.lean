import SchubertSandwich.Paper.DyadicBitRequest
import SchubertSandwich.Paper.ConditionalDecoder.EndpointReadout

/-! # The two endpoint queries that round a block digit -/

namespace Sandwich

open RelativizedClasses

/-- At a scale below the endpoint precision, the units and next fractional digit
give the parity of the nearest integer. The strict bound excludes half-integer ties. -/
theorem DyadicBitRequest.roundedParity (numerator : ℤ) (μ k : ℕ) (room : k + 2 ≤ μ)
    (bit : Bool) (rounded :
      let value := (2 : ℝ) ^ k * ((numerator : ℝ) / (2 : ℝ) ^ μ)
      |value - (round value : ℝ)| < 1 / 2 ∧ round value % 2 = (if bit then 1 else 0)) :
    ((.digit (k : ℤ) : DyadicBitRequest).read numerator μ ^^
      (.digit ((k : ℤ) + 1) : DyadicBitRequest).read numerator μ) = bit := by
  let precision := μ - 2
  let value : ComplexDyadicNumerators := (numerator, 0)
  have hμ : precision + 2 = μ := by dsimp only [precision]; omega
  have hread : (value.value precision).re = (numerator : ℝ) / (2 : ℝ) ^ μ := by
    change (numerator : ℝ) / (2 : ℝ) ^ (precision + 2) = _
    rw [hμ]
  have hbound : k ≤ precision := by dsimp only [precision]; omega
  have ht := targetEndpoint_twoBits value hbound bit (by rw [hread]; exact rounded)
  dsimp only at ht
  change (numerator.natAbs.testBit (precision + 1 - k + 1) ^^
    numerator.natAbs.testBit (precision + 1 - k)) = bit at ht
  have h₁ : 0 ≤ (μ : ℤ) - (k : ℤ) := by omega
  have h₂ : 0 ≤ (μ : ℤ) - ((k : ℤ) + 1) := by omega
  simp only [read, ite_eq_left h₁, ite_eq_left h₂]
  have hindex₁ : ((μ : ℤ) - (k : ℤ)).toNat = precision + 1 - k + 1 := by omega
  have hindex₂ : ((μ : ℤ) - ((k : ℤ) + 1)).toNat = precision + 1 - k := by omega
  rwa [hindex₁, hindex₂]

end Sandwich
