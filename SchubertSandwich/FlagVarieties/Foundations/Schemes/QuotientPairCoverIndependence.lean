import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientPairScheme

/-! # Independence of the covering family for quotient-frame morphisms -/

noncomputable section

namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace

universe u v w

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  {ι : Type v} {κ : Type w} {U : ι → X.Opens} {V : κ → X.Opens}
  {Q : Type u} [AddCommGroup Q] [Module Γ(X, ⊤) Q]

attribute [local instance] openAlgebra

/-- The pairwise intersections of two open covers form an open cover. -/
theorem intersection_isOpenCover (hU : IsOpenCover U) (hV : IsOpenCover V) :
    IsOpenCover (fun ij : ι × κ => U ij.1 ⊓ V ij.2) := by
  apply top_le_iff.mp
  intro x hx
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨j, hj⟩ := hV.exists_mem x
  exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩


end FlagVarieties.Foundations.QuotientPair

