import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Layout
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Dimensions
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Model

/-! # Adjacent pair merges with a common chart register bank -/

namespace RelativizedClasses

open Complexity

/-- At level k, each table summarizes the next block of 2^k consecutive tests. -/
def recoveryPairFirst (k pair : ℕ) : ℕ := (2 * pair) * 2 ^ k

/-- Build the recovery circuit for one pair at the given level and starting coordinate. -/
noncomputable def recoveryNetworkPair (q slots aux t c m D wordStart k j : ℕ) : LayerSchedule :=
  recoveryTensorPair (recoveryPairLayout q k slots aux) k t c m D (recoveryPairFirst k j) wordStart

/-- The child packet width at the next merge level equals the parent width at the current level. -/
theorem recoveryPairLayout_width_succ (q k slots aux : ℕ) :
    (recoveryPairLayout q (k + 1) slots aux).childWidth = (recoveryPairLayout q k slots
      aux).parentWidth := by
  change slots * (2 ^ (k + 1) * 2 + 1) + slots * (2 ^ (k + 1) * 2 + 1) =
    slots * (2 ^ k * 2 + 2 ^ k * 2 + 1) + slots * (2 ^ k * 2 + 2 ^ k * 2 + 1)
  rw [show 2 ^ (k + 1) * 2 = 2 ^ k * 2 + 2 ^ k * 2 by rw [pow_succ]; ring]

/-- The recovery pair circuits have the widths and retained auxiliary fields required by the merge
network. -/
theorem recoveryNetworkShape (q slots aux t c m D wordStart levels : ℕ) :
    SignMergeNetworkShape levels aux (fun k => (recoveryPairLayout q k slots aux).childWidth)
      (recoveryNetworkPair q slots aux t c m D wordStart) := by
  constructor
  · intro k _ j
    exact recoveryTensorPair_width_first (recoveryPairLayout q k slots aux) k t c m D
      (recoveryPairFirst k j.val) (recoveryPairFirst k 0) wordStart
  · intro k _ j
    exact recoveryTensorPair_depth_first (recoveryPairLayout q k slots aux) k t c m D
      (recoveryPairFirst k j.val) (recoveryPairFirst k 0) wordStart
  · intro k _ j
    let L := recoveryPairLayout q k slots aux
    exact signMergePairSchedule_literalCount L (recoveryTensorCramer L k t c m D
      (recoveryPairFirst k j.val) wordStart) AddressedGate.copy
  · intro k _ j
    let L := recoveryPairLayout q k slots aux
    exact (recoveryPairLayout_width_succ q k slots aux).trans
      (signMergePairSchedule_resultCount L (recoveryTensorCramer L k t c m D
        (recoveryPairFirst k j.val) wordStart) AddressedGate.copy).symm

/-- Run the balanced sign-table recovery network through the specified number of rounds. -/
noncomputable def recoverySignNetwork (q slots aux t c m D wordStart levels round : ℕ)
    : LayerSchedule :=
  signMergeNetwork levels aux (fun r => (recoveryPairLayout q r slots aux).childWidth)
    (recoveryNetworkPair q slots aux t c m D wordStart) round

end RelativizedClasses
