import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketMapValue
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketPrimalBounds
import SchubertSandwich.Paper.ConditionalDecoder.CompiledChartSemantics
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabFormula
import SchubertSandwich.Paper.ConditionalDecoder.SlabCanonicalFormula
import SchubertSandwich.Paper.ConditionalDecoder.SlabQuerySize
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabPhysicalFields
import SchubertSandwich.Paper.ConditionalTargetTails

/-! # The computed compiled chart defines the same projected one-block slab -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems Schubert.FinPermutation TangentSweep Set

local notation "d[" n "]" => (2 * (n * n))

/-- The lower chart boundary is zero on radii and minus one on the angle blocks. -/
def compiledChartLower {n : ℕ} (c : TargetChart n) (j : c.Free) : ℤ :=
  if j.val.val < n * (n - 1) then 0 else -1

/-- The integral lower bound represents the chart's full closed domain. -/
theorem compiledChartLower_domain {n : ℕ} (c : TargetChart n) :
    c.domain = Icc (fun j => (compiledChartLower c j : ℝ)) 1 := by
  rw [TargetChart.domain_eq_Icc]
  congr 1
  funext i
  unfold compiledChartLower
  split <;> norm_num

/-- The source reader identifies exactly the nonradial coordinates of the chart. -/
theorem compiledChartLower_spec (z : List Bool) (c : TargetChart (inputDimension z)) (i : c.Free) :
    compiledChartLower c i =
      if decide (targetSlabLowerNegative (chartSourcePacket z c) (c.freeOrder i).val) then
        -1 else 0 := by
  have read := chartSourceIndex_spec c (c.freeOrder i)
  rw [Equiv.symm_apply_apply] at read
  have skip :
      let face := chartPacketFace (chartSourcePacket z c)
      (if face[0]?.getD false then some (Nat.fromBitsLE (face.drop 2)) else none) =
      c.face.map (fun x => x.1.val.val) := by
    unfold chartPacketFace chartSourcePacket TargetChart.code
    simp only [pairSnd_pair]
    cases c.face with
    | none => rfl
    | some fixed =>
      obtain ⟨index, upper⟩ := fixed
      simp [Nat.fromBitsLE_bits]
  have radius : chartRadiusCount (chartSourcePacket z c) =
      inputDimension z * (inputDimension z - 1) := by
    unfold chartRadiusCount
    rw [chartPacketRank_source]
  simp only [compiledChartLower, targetSlabLowerNegative, skip, radius, read, decide_eq_true_eq]
  by_cases h : i.val.val < inputDimension z * (inputDimension z - 1)
  · rw [ite_eq_left h, ite_eq_right (Nat.not_le.mpr h)]
  · rw [ite_eq_right h, ite_eq_left (Nat.le_of_not_gt h)]

end Sandwich
