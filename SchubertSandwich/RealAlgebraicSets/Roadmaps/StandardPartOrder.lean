import SchubertSandwich.RealAlgebraicSets.Roadmaps.FinitePolarSampling

/-! # Order comparisons between standard parts -/

namespace RealAlgebraicSets

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A field point infinitesimally close to a base-field constant
belongs to the bounded subring. -/
noncomputable def boundedNearConstant (a : K) (x : InfinitesimalField K)
    (hx : InfinitesimalOver (infinitesimalFieldConstant K) (x - infinitesimalFieldConstant K a)) :
    boundedInfinitesimalSubring K := by
  let f := infinitesimalFieldConstant K
  have hb := hx.bounded.add (BoundedOver.map (infinitesimalFieldConstant_strictMono K) a)
  refine ⟨x, ?_⟩
  change BoundedOver f x
  simpa only [sub_add_cancel] using hb

/-- The order of two field elements constrains the order of their
standard parts. -/
theorem le_of_infinitesimally_near_le (hK : HasQuadraticFactors K)
    {a b : K} {x y : InfinitesimalField K}
    (hx : InfinitesimalOver (infinitesimalFieldConstant K) (x - infinitesimalFieldConstant K a))
    (hy : InfinitesimalOver (infinitesimalFieldConstant K) (y - infinitesimalFieldConstant K b))
    (h : x ≤ y) : a ≤ b := by
  let z := boundedNearConstant a x hx
  let w := boundedNearConstant b y hy
  have h' := infinitesimalStandardPart_monotone hK (show z ≤ w from h)
  rwa [infinitesimalStandardPart_eq_of_near hK z a hx, infinitesimalStandardPart_eq_of_near hK w b
    hy] at h'

end RealAlgebraicSets
