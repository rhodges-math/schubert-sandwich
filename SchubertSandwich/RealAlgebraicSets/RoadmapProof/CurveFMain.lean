import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveFAssembly
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveGLine

/-! # Distinguished curves and heights

The bound with exponent eight covers the curve, degree and height estimates in dimensions at
least two and the exceptional heights on the line.
-/

namespace RealAlgebraicSets.RoadmapProof

/-- **The distinguished curves and heights** (Algorithm 15.2, properties CS1 and CS2, and
Proposition 15.4), with the constant `8`. -/
theorem curveSegments : CurveSegments := by
  refine ⟨8, fun k d p hp hV => ?_⟩
  cases k with
  | zero => exact curveSegments_line d _ p hp hV (lineBound_le _ d)
  | succ k =>
    obtain ⟨H, m, curves, hH, hm, h1, h2, h3, h4, h5, h6⟩ := curveSegments_succ k d p hp hV
    obtain ⟨hD, hHB, hmB⟩ := curveBounds_le k d
    exact ⟨H, m, fun j => (curves j).raiseDegree hD, hH.trans hHB, hm.trans hmB, h1, h2, h3, h4,
      h5, h6⟩

end RealAlgebraicSets.RoadmapProof
