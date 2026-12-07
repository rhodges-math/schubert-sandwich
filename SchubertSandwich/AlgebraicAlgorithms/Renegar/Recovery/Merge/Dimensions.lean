import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PhysicalKeyDimensions

/-! # The matrix resources are independent of the chart coordinate offset -/

namespace RelativizedClasses

/-- The tensor Cramer workspace is independent of the starting sign coordinate. -/
theorem recoveryTensorCramer_width_first (L : SignMergePairLayout) (k t c m D first other
    wordStart : ℕ) :
    (recoveryTensorCramer L k t c m D first wordStart).width =
      (recoveryTensorCramer L k t c m D other wordStart).width := by
  simp only [recoveryTensorCramer, recoveryPreparedCramer, sturmPhysicalCramer_width,
    sturmPhysicalKeyFrame_width]

/-- The tensor pair-merge workspace is independent of the starting sign coordinate. -/
theorem recoveryTensorPair_width_first (L : SignMergePairLayout) (k t c m D first other
    wordStart : ℕ) :
    (recoveryTensorPair L k t c m D first wordStart).width =
      (recoveryTensorPair L k t c m D other wordStart).width := by
  simp only [recoveryTensorPair, signMergePairSchedule_width]
  rw [recoveryTensorCramer_width_first L k t c m D first other wordStart]

/-- The tensor pair-merge depth is independent of the starting sign coordinate. -/
theorem recoveryTensorPair_depth_first (L : SignMergePairLayout) (k t c m D first other
    wordStart : ℕ) :
    (recoveryTensorPair L k t c m D first wordStart).depth =
      (recoveryTensorPair L k t c m D other wordStart).depth := by
  simp only [recoveryTensorPair, signMergePairSchedule_depth, recoveryTensorCramer,
    recoveryPreparedCramer,
    sturmPhysicalCramer_depth]

end RelativizedClasses
