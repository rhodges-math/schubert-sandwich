import SchubertSandwich.RealAlgebraicSets.RoadmapProof.ProofMain

/-! # The classical roadmap length bound -/

namespace RealAlgebraicSets

/-- Short paths in components of real algebraic sets, by the classical roadmap of
Basu, Pollack and Roy (Algorithms in Real Algebraic Geometry, 2nd ed., Section 15.2). -/
theorem componentPathLength : ComponentPathLength :=
  RoadmapProof.componentPathLength_proof

end RealAlgebraicSets
