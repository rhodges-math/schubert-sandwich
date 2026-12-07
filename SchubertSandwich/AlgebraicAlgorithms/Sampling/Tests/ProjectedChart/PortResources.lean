import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.Port

/-! # Resource accounting for the contiguous chart port -/

namespace RelativizedClasses

/-- Parallel coordinate evaluation retains cubic depth in the word address length. -/
theorem projectedChartPort_depth (q coords count base m width : ℕ) :
    (projectedChartPort q coords count base m width).depth =
      70 + 2 * (q * (2 + q * (2 * q + 9))) + 2 * (q * (2 * q + 9)) +
        q * (39 + q * (15 + 2 * q)) := by
  change (((0 + (1 + (chartRadixHasseSchedule q count base m width).depth)) +
    (1 + (productSchedule q).depth)) + 1) = _
  rw [chartRadixHasseSchedule_depth, productSchedule_depth]
  ring

end RelativizedClasses
