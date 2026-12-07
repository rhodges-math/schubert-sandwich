import SchubertSandwich.RealAlgebraicSets.Roadmaps.SublevelComponentFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSublevelBoundaries

/-! # Clipping individual components in a regular band -/

namespace RealAlgebraicSets

open Set PolynomialSystems

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {m n : ℕ}

/-- The first-order band assertion gives the clipping theorem for every
component of the upper sublevel. -/
theorem regular_clip_component_of_compatibility (hK : HasQuadraticFactors K)
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (L : UniformDefinableConnectedCover.{u} lower)
    (c : Fin m → K) (h : (componentCompatibilityFormula U L).holds c)
    (C : Set (Fin n → K))
    (hC : IsDefinableComponent {x : Fin n → K | upper.holds (prependVector c n x)} C) :
    let B := {x : Fin n → K | lower.holds (prependVector c n x)}
    IsDefinableComponent B (C ∩ B) := by
  let A := {x : Fin n → K | upper.holds (prependVector c n x)}
  let B := {x : Fin n → K | lower.holds (prependVector c n x)}
  obtain ⟨x, hx⟩ := hC.2.1.1
  have hxA := hC.1 hx
  obtain ⟨P, hxP, hP⟩ := U.exists_component hK c x hxA
  have hPC : P.points = C := hP.eq_of_inter hC ⟨x, hxP, hx⟩
  obtain ⟨y, hyB, hyA, hchar⟩ := (holds_componentCompatibilityFormula U L c).mp h x hxA
  obtain ⟨Q, hyQ, hQ⟩ := L.exists_component hK c y hyB
  have he : Q.points = C ∩ B := by
    ext z
    constructor
    · intro hzQ
      have hL := (L.holds_componentFormula hK c y z).mpr ⟨Q, hyQ, hzQ, hQ⟩
      obtain ⟨hzB, hzU⟩ := (hchar z).mp hL
      obtain ⟨R, hxR, hzR, hR⟩ := (U.holds_componentFormula hK c x z).mp hzU
      exact ⟨(hR.eq_of_inter hC ⟨x, hxR, hx⟩) ▸ hzR, hzB⟩
    · intro hz
      have hzP : z ∈ P.points := hPC.symm ▸ hz.1
      have hU := (U.holds_componentFormula hK c x z).mpr ⟨P, hxP, hzP, hP⟩
      have hL := (hchar z).mpr ⟨hz.2, hU⟩
      obtain ⟨R, hyR, hzR, hR⟩ := (L.holds_componentFormula hK c y z).mp hL
      exact (hR.eq_of_inter hQ ⟨y, hyR, hyQ⟩) ▸ hzR
  change IsDefinableComponent B (C ∩ B)
  rw [← he]
  exact hQ

/-- The component compatibility formula holds when every upper
component clips to an entire lower component. -/
theorem componentCompatibility_of_regular_clip (hK : HasQuadraticFactors K)
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (L : UniformDefinableConnectedCover.{u} lower)
    (c : Fin m → K)
    (hclip : ∀ C : Set (Fin n → K), IsDefinableComponent
      {x : Fin n → K | upper.holds (prependVector c n x)} C →
      let B := {x : Fin n → K | lower.holds (prependVector c n x)}
      IsDefinableComponent B (C ∩ B)) :
    (componentCompatibilityFormula U L).holds c := by
  apply (holds_componentCompatibilityFormula U L c).mpr
  intro x hx
  obtain ⟨C, hxC, hC⟩ := U.exists_component hK c x hx
  have hB := hclip C.points hC
  obtain ⟨y, hyC, hyL⟩ := hB.2.1.1
  obtain ⟨D, hyD, hD⟩ := L.exists_component hK c y hyL
  have he := hD.eq_of_inter hB ⟨y, hyD, hyC, hyL⟩
  refine ⟨y, hyL, (U.holds_componentFormula hK c x y).mpr ⟨C, hxC, hyC, hC⟩, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨P, hyP, hzP, hP⟩ := (L.holds_componentFormula hK c y z).mp hz
    have hz' := hP.eq_of_inter hB ⟨y, hyP, hyC, hyL⟩ ▸ hzP
    exact ⟨hz'.2, (U.holds_componentFormula hK c x z).mpr ⟨C, hxC, hz'.1, hC⟩⟩
  · rintro ⟨hzL, hz⟩
    obtain ⟨P, hxP, hzP, hP⟩ := (U.holds_componentFormula hK c x z).mp hz
    have hzC := hP.eq_of_inter hC ⟨x, hxP, hxC⟩ ▸ hzP
    exact (L.holds_componentFormula hK c y z).mpr ⟨D, hyD, he.symm ▸ ⟨hzC, hzL⟩, hD⟩

end RealAlgebraicSets
