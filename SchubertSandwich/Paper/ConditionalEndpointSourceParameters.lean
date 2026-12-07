import SchubertSandwich.Paper.ConditionalEndpointMachineResources
import SchubertSandwich.Paper.TargetPrefix.ChartCode

/-! # Reading the physical chart parameters for EndpointBit -/

namespace Sandwich

open Complexity RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

/-- The physical chart source has the same dimension, spacing and root precision as the paper. -/
theorem endpointSource_parameters {n L : ℕ} (hn : 2 ≤ n) (b : Polynomial ℕ)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) :
    let source := targetDecoderMachineWord n L
      (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
    targetMachineDimension source = d[n] ∧
    Nat.fromBitsLE (targetMachineLengthWord source) = L ∧
    endpointMachineSpacing b source = b.eval n ∧
    endpointMachinePrecision b source = b.eval n * d[n] * L + 6 ∧
    (!(chartPacketFace (targetMachineChartSource source))[0]?.getD false) =
      chart.normalizedSigns.face.isNone := by
  intro source
  obtain ⟨rank, len, _, _⟩ := targetMachineInput_fields n L
    (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
  have dim : targetMachineDimension source = d[n] := by rw [targetMachineDimension, rank]
  have spacing : endpointMachineSpacing b source = b.eval n := by rw [endpointMachineSpacing, rank]
  have tab : Nat.fromBitsLE (targetMachineLengthWord source) = L := by rw [len, Nat.fromBitsLE_bits]
  have hp : endpointMachinePrecision b source = b.eval n * d[n] * L + 6 := by
    rw [endpointMachinePrecision, dim, spacing, tab]
  refine ⟨dim, tab, spacing, hp, ?_⟩
  change (!(chartPacketFace (targetMachineChartSource
    (targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m [])
      [])))[0]?.getD
      false) = chart.normalizedSigns.face.isNone
  rw [targetMachineChartSource_spec (by omega : 0 < n)]
  cases h : chart.normalizedSigns.face with
  | none => simp [chartPacketFace, TargetChart.code, h]
  | some face => rcases face with ⟨i, upper⟩; simp [chartPacketFace, TargetChart.code, h]

end Sandwich
