import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagChartPointMaps
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedQuotientCoverBaseChange

/-! # Base equations and scalar extension for affine flag-chart maps -/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] {n : ℕ}
  (a : (j : Fin (n+1)) → Fin (n-j.val) ↪ Fin n)
  {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (k : MvPolynomial (FlagChartVariable n) R →ₐ[R] A)
  (hk : selectedFlagIncidenceIdeal R a ≤ RingHom.ker k.toRingHom)

/-- The affine point of a selected incidence chart preserves its coefficient-base morphism. -/
@[reassoc]
theorem selectedFlagChartPointMap_toSpec :
    selectedFlagChartPointMap R a k hk ≫ selectedFlagChartSchemeToSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  let e : Spec (CommRingCat.of A) ⟶ selectedFlagIncidenceChart R a :=
    Spec.map (CommRingCat.ofHom (selectedFlagIncidenceEvaluation R a k hk).toRingHom)
  calc
    _ = e ≫ (selectedFlagChartSchemeChart R n a ≫ selectedFlagChartSchemeToSpec R n) :=
      Category.assoc e _ _
    _ = e ≫ selectedFlagIncidenceChartToSpec R a :=
      congrArg (fun f => e ≫ f) (selectedFlagChartSchemeChart_toSpec R n a)
    _ = _ := spec_map_algHom_toSpec R (selectedFlagIncidenceEvaluation R a k hk)

include hk in
/-- Further algebra evaluation preserves vanishing of the flag-incidence ideal. -/
theorem selectedFlagIncidenceIdeal_comp (g : A →ₐ[R] B) :
    selectedFlagIncidenceIdeal R a ≤ RingHom.ker (g.comp k).toRingHom := by
  intro p hp
  change g (k p) = 0
  rw [show k p = 0 from hk hp, map_zero]

/-- Changing the coefficient algebra of incidence parameters precomposes
their classifying flag morphism by the corresponding affine spectrum map. -/
@[reassoc]
theorem selectedFlagChartPointMap_comp (g : A →ₐ[R] B) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ selectedFlagChartPointMap R a k hk =
      selectedFlagChartPointMap R a (g.comp k) (selectedFlagIncidenceIdeal_comp R a k hk g) := by
  have he : g.comp (selectedFlagIncidenceEvaluation R a k hk) =
      selectedFlagIncidenceEvaluation R a (g.comp k)
        (selectedFlagIncidenceIdeal_comp R a k hk g) := by
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let eA : Spec (CommRingCat.of A) ⟶ selectedFlagIncidenceChart R a :=
    Spec.map (CommRingCat.ofHom (selectedFlagIncidenceEvaluation R a k hk).toRingHom)
  let eB : Spec (CommRingCat.of B) ⟶ selectedFlagIncidenceChart R a :=
    Spec.map (CommRingCat.ofHom (selectedFlagIncidenceEvaluation R a (g.comp k)
      (selectedFlagIncidenceIdeal_comp R a k hk g)).toRingHom)
  have hmaps : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ eA = eB := by
    simpa only [he] using! (spec_map_algHom_comp R g
      (selectedFlagIncidenceEvaluation R a k hk))
  calc
    _ = (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ eA) ≫
        selectedFlagChartSchemeChart R n a := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => f ≫ selectedFlagChartSchemeChart R n a) hmaps

end FlagVarieties.Foundations.QuotientCharts
