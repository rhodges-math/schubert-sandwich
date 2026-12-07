import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Statement

/-! # Bounds on the path factor as the ambient dimension varies -/

namespace RealAlgebraicSets

/-- A bound on the roadmap exponent gives the same power-of-two bound on path length. -/
theorem roadmapPathBound_le_pow {k degree constant exponent : ℕ}
    (h : (max 2 degree * max 2 k) ^ constant ≤ exponent) :
    roadmapPathBound k degree constant ≤ 2 ^ exponent :=
  Nat.pow_le_pow_right (by decide) h

end RealAlgebraicSets
