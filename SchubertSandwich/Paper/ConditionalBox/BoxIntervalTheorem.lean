import SchubertSandwich.Paper.ConditionalBox.IntervalEndpoints
import SchubertSandwich.Paper.ConditionalBox.LiftIntervalBounds
import SchubertSandwich.Paper.ConditionalBox.MapDenominator
import SchubertSandwich.Paper.ConditionalBox.ChartSlabProjection
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Main

/-! # Uniform length bounds for components of the projected interval union -/

namespace Sandwich

open RealAlgebraicSets Schubert.FinPermutation

/-- Lemma 6.14 follows from the bounded polynomial lift, Milnor's component bound,
and a quantitative path in each connected component. -/
theorem targetAdmissibleBoxComponents_of_path (hPath : ComponentPathLength) :
    TargetAdmissibleBoxComponents := by
  classical
  obtain ⟨constant, hpath⟩ := hPath
  refine ⟨max (2 * 8 + 3) (2 * 8 * constant) + 1, by omega, ?_⟩
  intro n hn u v w bal c box hbox τ hτ
  obtain ⟨p, hp, hMap⟩ := targetBox_commonDenominator c.negative u v w bal
  obtain ⟨L⟩ := exists_boxSlabAlgebraicLift p hp box hbox
    TargetChart.slabRadial c.slabFace hτ.le
  exact targetSlab_components_of_lift hn c hbox
    (fun x _ => c.map_differentiable u v w bal x) hτ.le
    L.polynomial L.degree_le L.dimension_le le_rfl L.inBox (c.slabCoordinates L.original)
    (c.slabLift_local u v w bal hMap L) hpath
    (c.slabLift_output_image u v w bal hMap L hbox hτ.le)

/-- The projected union has finitely many compact interval components with the uniform bound. -/
theorem targetAdmissibleBoxComponents_spec : TargetAdmissibleBoxComponents :=
  targetAdmissibleBoxComponents_of_path componentPathLength

/-- Lemma 6.14 stated with the bin endpoints and the lengths of the compact intervals. -/
theorem targetIntervalComponents : TargetIntervalComponents :=
  targetIntervalComponents_of_slabs targetAdmissibleBoxComponents_spec

end Sandwich
