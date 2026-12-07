import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ComposeLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.ChartRead

/-! # The outer resultant and projected chart directories -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The raw determinant supplies all coordinates of the projected chart. -/
noncomputable abbrev outerPencilChartSchedule
    (S : LayerSchedule) (q n b base degree sampleBits outer inner lift direction order width : ℕ) :
    LayerSchedule :=
  let count := base ^ (n + 2 + (b + 2))
  let detWidth := integerGridDeterminantWidth count sampleBits
  let raw := outerPencilResultantSchedule S q (n + 1) b base degree sampleBits
  resultantChartFromBank raw q n b base outer inner lift direction
    (parallelDivisionSchedule q detWidth).width order width

end RelativizedClasses
