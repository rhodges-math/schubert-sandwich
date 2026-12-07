import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafLineDescent

/-!
# Principal refinement of local line-sheaf trivializations

Local trivializations are isomorphisms in mathlib's sheaf category
over open subsets. They restrict to smaller opens by the canonical
`overMap` functor. The principal basis of an affine scheme then supplies
the cover and local frames used in the finite-projectivity descent.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace Opposite

universe u

/-- A local sheaf trivialization restricts along an open inclusion. -/
def restrictOverSheafFrame {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V) :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso e ≪≫
    SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)

variable {R : CommRingCat.{u}} (M : (Spec R).Modules)


variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : Spec R ⟶ X)
  [IsOpenImmersion f] {N : X.Modules}


end FlagVarieties.Foundations.QuotientPair
