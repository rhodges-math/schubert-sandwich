import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PhasedWorker

/-! # Widths and register ordinals for balanced recovery rounds -/

namespace RelativizedClasses

/-- Use the child packet width of the recovery layout at this merge level. -/
abbrev recoveryMergeFrameWidth (q slots aux r : ℕ) : ℕ :=
  (recoveryPairLayout q r slots aux).childWidth

/-- Merge the neighboring child packets in parallel for one round and carry the shared auxiliary
registers. -/
noncomputable def recoveryRoundWorker (q slots aux t c m D wordStart levels r : ℕ)
    : LayerSchedule :=
  let cols := 2 ^ (levels - (r + 1))
  let width := recoveryMergeFrameWidth q slots aux r
  signMergeRound (bitSource (cols * (2 * width) + aux))
    (recoveryNetworkPair q slots aux t c m D wordStart r)
    width (recoveryMergeFrameWidth q slots aux (r + 1)) cols aux

/-- An active round consumes one input packet per current child and the shared auxiliary block. -/
theorem recoveryRoundWorker_literalCount_eq {q slots aux t c m D wordStart levels r : ℕ}
    (hr : r < levels) :
    (recoveryRoundWorker q slots aux t c m D wordStart levels r).literalCount =
      2 ^ (levels - r) * recoveryMergeFrameWidth q slots aux r + aux := by
  change 2 ^ (levels - (r + 1)) * (2 * recoveryMergeFrameWidth q slots aux r) + aux = _
  rw [show levels - r = levels - (r + 1) + 1 by omega, pow_succ, Nat.mul_assoc]

/-- A round returns one widened parent packet per pair and the shared auxiliary block. -/
theorem recoveryRoundWorker_resultCount (q slots aux t c m D wordStart levels r : ℕ) :
    (recoveryRoundWorker q slots aux t c m D wordStart levels r).resultCount =
      2 ^ (levels - (r + 1)) * recoveryMergeFrameWidth q slots aux (r + 1) + aux := rfl

/-- A polynomial number of compact circuit widths can be added without expanding the circuit. -/
def recoveryWorkersWidth (workers : ℕ → LayerSchedule) (count literals : ℕ) : ℕ :=
  literals + ∑ i ∈ Finset.range count, (workers i).width

/-- Each active recovery circuit fits the common workspace budget. -/
theorem recoveryWorkersWidth_le (workers : ℕ → LayerSchedule) {count literals r : ℕ}
    (hr : r < count) :
    (workers r).width ≤ recoveryWorkersWidth workers count literals := by
  refine (Finset.single_le_sum (f := fun i => (workers i).width) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hr)).trans ?_
  exact Nat.le_add_left _ _

/-- The final root packet and retained auxiliary data fit the recovery network's common
workspace. -/
theorem recoveryNetworkResult_fits (q slots aux t c m D wordStart levels : ℕ) :
    let workers := recoveryRoundWorker q slots aux t c m D wordStart levels
    let seed := 2 ^ levels * recoveryMergeFrameWidth q slots aux 0 + aux
    recoveryMergeFrameWidth q slots aux levels + aux ≤ recoveryWorkersWidth workers levels
      seed := by
  cases levels with
  | zero =>
    intro workers seed
    change recoveryMergeFrameWidth q slots aux 0 + aux ≤ seed + _
    have hSeed : recoveryMergeFrameWidth q slots aux 0 + aux = seed := by
      simp only [seed, pow_zero, Nat.one_mul]
    exact hSeed.le.trans (Nat.le_add_right _ _)
  | succ level =>
    intro workers seed
    have h := (workers level).resultCount_le
    unfold workers at h
    rw [recoveryRoundWorker_resultCount, Nat.sub_self, pow_zero, Nat.one_mul] at h
    exact h.trans (recoveryWorkersWidth_le workers (Nat.lt_succ_self level))

/-- Use one common padded array for every merge round. -/
noncomputable def recoveryVariableNetwork (q slots aux t c m D wordStart levels : ℕ)
    : LayerSchedule :=
  let workers := recoveryRoundWorker q slots aux t c m D wordStart levels
  let seed := 2 ^ levels * recoveryMergeFrameWidth q slots aux 0 + aux
  let result := recoveryMergeFrameWidth q slots aux levels + aux
  let width := recoveryWorkersWidth workers levels seed
  recoveryWorkerSchedule workers levels seed result width (Nat.le_add_right _ _)
    (recoveryNetworkResult_fits q slots aux t c m D wordStart levels)

end RelativizedClasses
