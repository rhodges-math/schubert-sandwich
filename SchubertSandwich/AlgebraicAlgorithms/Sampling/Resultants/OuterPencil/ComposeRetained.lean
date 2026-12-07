import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ChartLayout
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Keep a selected atom slice through the outer resultant and chart -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The chart circuit consumes just the compact stationarity prefix. -/
noncomputable abbrev outerPencilChartWorker
    (q n b base degree sampleBits outer inner lift direction order width : ℕ) : LayerSchedule :=
  outerPencilChartSchedule (bitSource (projectedChartPrefix q)) q n b base degree sampleBits
    outer inner lift direction order width

end RelativizedClasses
