import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveFMain
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.LayersCompose

/-! # The classical roadmap proof of `ComponentPathLength`

The curve segments (`curveSegments`) feed the recursion and assembly layers
(`componentPathLength_of_curveSegments`). -/

namespace RealAlgebraicSets.RoadmapProof

/-- **Component path length**, by the classical roadmap (Basu, Pollack and Roy, Section 15.2). -/
theorem componentPathLength_proof : RealAlgebraicSets.ComponentPathLength :=
  componentPathLength_of_curveSegments curveSegments

end RealAlgebraicSets.RoadmapProof
