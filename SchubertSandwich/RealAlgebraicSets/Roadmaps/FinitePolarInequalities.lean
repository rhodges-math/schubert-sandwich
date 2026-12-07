import SchubertSandwich.RealAlgebraicSets.Roadmaps.FinitePolarSampling
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteSamplingSlack

/-! # Inequality-filtered samples over the infinitesimal field -/

namespace RealAlgebraicSets

open Set MvPolynomial

variable {K σ I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Fintype I]

omit [IsRealClosed K] in
/-- Evaluating on bounded coordinates commutes with their inclusion
in the infinitesimal field. -/
theorem eval₂_infinitesimalConstant_bounded (p : MvPolynomial σ K)
    (z : σ → boundedInfinitesimalSubring K) :
    eval₂ (infinitesimalFieldConstant K) (fun i => (z i).val) p =
      (eval₂ (boundedInfinitesimalConstant K) z p).val := by
  symm
  change ((boundedInfinitesimalSubring K).subtype.comp (eval₂Hom
    (boundedInfinitesimalConstant K) z)) p = _
  rw [comp_eval₂Hom]
  rfl

end RealAlgebraicSets
