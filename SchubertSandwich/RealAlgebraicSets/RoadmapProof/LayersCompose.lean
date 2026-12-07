import SchubertSandwich.RealAlgebraicSets.RoadmapProof.AssemblyMain
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionMain

/-! # Composition of the curve and recursion bounds -/

namespace RealAlgebraicSets.RoadmapProof

/-- The two finished layers compose. -/
theorem componentPathLength_of_curveSegments (h : CurveSegments) : ComponentPathLength :=
  componentPathLength_of_roadmapArcs (roadmapArcs_of_curveSegments h)


end RealAlgebraicSets.RoadmapProof
