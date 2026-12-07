import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableFiniteExtension
import SchubertSandwich.RealAlgebraicSets.Roadmaps.UniformDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSublevelBoundaries

/-! # Components under extension of the real closed field -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

universe u

variable {K L : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L] {n : ℕ}

/-- A definable component remains a component after extending the
real closed field. The uniform component relation fixes the same
component through any old point of it. -/
theorem IsDefinableComponent.mapParameters
    (hK : HasQuadraticFactors K) (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    {A C : PolynomiallyDefinableSet K n} (hC : IsDefinableComponent A.points C.points) :
    IsDefinableComponent (A.mapParameters f).points (C.mapParameters f).points := by
  let U := uniformDefinableConnectedCover.{u} A.formula
  obtain ⟨x, hx⟩ := hC.2.1.1
  let D : PolynomiallyDefinableSet K n :=
    ⟨A.parameterCount + n, prependVector A.parameters n x, U.componentFormula⟩
  have he : D.points = C.points := by
    ext z
    change U.componentFormula.holds (prependVector (prependVector A.parameters n x) n z) ↔ z ∈
      C.points
    rw [U.holds_componentFormula hK]
    constructor
    · rintro ⟨R, hxR, hzR, hR⟩
      exact (hR.eq_of_inter hC ⟨x, hxR, hx⟩) ▸ hzR
    · intro hz
      exact ⟨C, hx, hz, hC⟩
  have he' : (D.mapParameters f).points = (C.mapParameters f).points :=
    subset_antisymm (points_mapParameters_subset hK hL f hf he.le)
      (points_mapParameters_subset hK hL f hf he.symm.le)
  have hxA : (f ∘ x) ∈ (A.mapParameters f).points :=
    (mem_mapParameters_iff hK hL f hf A x).mpr (hC.1 hx)
  obtain ⟨R, hxR, hR⟩ := U.exists_component hL (f ∘ A.parameters) (f ∘ x) hxA
  have hR' : (D.mapParameters f).points = R.points := by
    ext z
    change U.componentFormula.holds (prependVector (f ∘ prependVector A.parameters n x) n z) ↔ z ∈
      R.points
    rw [← prependVector_comp, U.holds_componentFormula hL]
    constructor
    · rintro ⟨P, hxP, hzP, hP⟩
      exact (hP.eq_of_inter hR ⟨f ∘ x, hxP, hxR⟩) ▸ hzP
    · intro hz
      exact ⟨R, hxR, hz, hR⟩
  rw [← he', hR']
  exact hR

end RealAlgebraicSets
