import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedDirectoryFields
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportResource
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RoutedLayerStageResources

/-! # Compose elimination stages on the expanded Renegar shape -/

namespace PolynomialSystems

open Complexity RelativizedClasses

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A compact preprocessing of stage parameters preserves its gate directory. -/
theorem LayerDirectory.comp {family : List Bool → LayerSchedule} {header : List Bool → List Bool}
    (h : LayerDirectory family) (headerFP : header ∈ FP) :
    LayerDirectory (fun packet => family (header packet)) := by
  refine ⟨h.literalCount.comp headerFP, h.resultCount.comp headerFP, h.depth.comp headerFP,
    h.width.comp headerFP, ?_⟩
  intro packet layer wire hp hl hw
  exact h.router (mem_FP_comp hp headerFP) hl hw

end RelativizedClasses
