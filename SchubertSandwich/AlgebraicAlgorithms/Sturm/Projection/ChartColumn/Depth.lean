import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.DepthRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramResource
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerClockResource

/-! # A unary clock for any selected augmented Sturm coefficient column -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The one-column circuit adds a cubic depth increment, regardless of its addresses. -/
theorem augmentedSturmChartColumn_depth_le (S : LayerSchedule)
    (q m n b d base cap width query address : ℕ) :
    (augmentedSturmChartColumn S q m n b d base cap width query address).depth ≤
      S.depth + 3840 * (q + 1) ^ 3 := by
  let count := sturmColumnPrefixCount cap
  let row := SturmRowPrefixLayout.packed q count 0
  let a := row.shifted (sturmPackedRowWidth q count)
  let ec := base ^ b
  let R := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
    (chartMomentSparseOffset q m n d query)
  let tags := sturmSiteOrdinalTags cap address
  let T := sturmPreparedRowsStage R q count ec width tags a row
  let A := sturmSiteOrdinalSchedule T q count ec width cap address (sturmPreparedRowLayout
    q count a row)
  have hR : R.depth = S.depth + 2 := chartSturmInputRows_depth _ _ _ _ _ _ _
  have hT : T.depth ≤ R.depth + 2624 * (q + 1) ^ 3 := sturmPreparedRowsStage_depth_le R q count ec
    width tags a row
  have hA : A.depth ≤ T.depth + 1200 * (q + 1) ^ 3 := sturmSiteOrdinalSchedule_depth_le _ _
    _ _ _ _ _ _
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change A.depth ≤ _
  omega

end RelativizedClasses
