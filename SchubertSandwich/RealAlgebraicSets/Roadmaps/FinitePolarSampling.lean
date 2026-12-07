import SchubertSandwich.RealAlgebraicSets.Roadmaps.SimpleEnclosingPolarSamples
import SchubertSandwich.PolynomialSystems.Roadmaps.SpecializedPowerSolutionCount
import SchubertSandwich.RealAlgebraicSets.Roadmaps.IsolatingCoordinateBox

/-! # Finite polar sampling of a bounded finite zero set -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  {k : ℕ}

omit [IsRealClosed K] in
private theorem abs_constant (x : K) :
    |infinitesimalFieldConstant K x| = infinitesimalFieldConstant K |x| := by
  let f := infinitesimalFieldConstant K
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa only [map_zero] using
      (infinitesimalFieldConstant_strictMono K).monotone h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa only [map_zero] using
      (infinitesimalFieldConstant_strictMono K).monotone h), map_neg]

/-- The standard part is determined by any old value at infinitesimal
distance from the bounded coordinate. -/
theorem infinitesimalStandardPart_eq_of_near (hK : HasQuadraticFactors K)
    (z : boundedInfinitesimalSubring K) (x : K)
    (h : InfinitesimalOver (infinitesimalFieldConstant K) (z.val - infinitesimalFieldConstant
      K x)) :
    infinitesimalStandardPart hK z = x := by
  have h' : InfinitesimalOver (constantGerm K) ((z.val : InfinitesimalGerm K) - constantGerm K x)
    := by
    intro ε hε
    exact h ε hε
  obtain ⟨r, _, huniq⟩ := existsUnique_infinitesimal_standardPart hK z.property
  exact (huniq _ (infinitesimalStandardPart_spec hK z)).trans (huniq _ h').symm

end RealAlgebraicSets
