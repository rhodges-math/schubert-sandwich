import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableComponentsExtension
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmConnectedLimits

/-! # Taking the standard part of a component of an enlarged set -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

/-- An old component lifts into a component of a bounded definable
enlargement, and the standard part of that component is the original
component. -/
theorem exists_perturbed_component_with_limit (hK : HasQuadraticFactors K)
    (A C : PolynomiallyDefinableSet K n) (hC : IsDefinableComponent A.points C.points)
    (B : PolynomiallyDefinableSet (InfinitesimalField K) n) {R : K} (hR : 0 < R)
    (hbounded : ∀ z ∈ B.points, ∀ i, |z i| ≤ infinitesimalFieldConstant K R)
    (henlarge : (A.mapParameters (infinitesimalFieldConstant K)).points ⊆ B.points)
    (hlimit : standardPartImage (infinitesimalFieldConstant K) B.points ⊆ A.points) :
    ∃ D : PolynomiallyDefinableSet (InfinitesimalField K) n,
      IsDefinableComponent B.points D.points ∧
      (C.mapParameters (infinitesimalFieldConstant K)).points ⊆ D.points ∧
      standardPartImage (infinitesimalFieldConstant K) D.points = C.points := by
  let f := infinitesimalFieldConstant K
  let hL := hasQuadraticFactors_infinitesimalField hK
  let hf := infinitesimalFieldConstant_strictMono K
  let U := uniformDefinableConnectedCover.{u} B.formula
  obtain ⟨x, hx⟩ := hC.2.1.1
  have hext := hC.mapParameters hK hL f hf
  have hxC : (f ∘ x) ∈ (C.mapParameters f).points := (mem_mapParameters_iff hK hL f hf C x).mpr hx
  have hxB := henlarge (hext.1 hxC)
  obtain ⟨D, hxD, hD⟩ := U.exists_component hL B.parameters (f ∘ x) hxB
  have hCD := hD.2.2 _ (hext.1.trans henlarge) hext.2.1 ⟨f ∘ x, hxD, hxC⟩
  refine ⟨D, hD, hCD, ?_⟩
  obtain ⟨P, hP, _, hPconn⟩ := exists_definable_standardPart_limit hK D
  have hCsub : C.points ⊆ standardPartImage f D.points := by
    intro y hy
    have hyD := hCD ((mem_mapParameters_iff hK hL f hf C y).mpr hy)
    refine ⟨f ∘ y, hyD, fun i t ht => ?_⟩
    simpa only [Function.comp_apply, sub_self, abs_zero, map_zero] using hf ht
  have hPA : P.points ⊆ A.points := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hP ▸ hy
    exact hlimit ⟨z, hD.1 hz, hyz⟩
  have hxP : x ∈ P.points := hP.symm ▸ hCsub hx
  have hPC := hC.2.2 _ hPA (hPconn hD.2.1 R hR (fun z hz => hbounded z (hD.1 hz))) ⟨x, hx, hxP⟩
  exact subset_antisymm (hP ▸ hPC) hCsub

end RealAlgebraicSets
