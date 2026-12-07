import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedQuotientCoverBaseChange

/-!
# Naturality of the quotient-to-scheme construction

The complete scheme morphism, including its structure-sheaf map, commutes
with arbitrary scalar extension. The proof compares the extended
principal presentations and then uses the proved independence of covers.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory

universe u

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {n d : ℕ}

/-- The intrinsic quotient morphism commutes with the existing scalar tower. -/
@[reassoc] theorem selectedQuotientMorphism_baseChange [Algebra A B] [IsScalarTower R A B]
    (P : Module.Grassmannian A (Fin n → A) d) :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ selectedQuotientMorphism R P =
      selectedQuotientMorphism R (coordinateGrassmannianBaseChange B P) := by
  let D := selectedQuotientCover R A P
  apply (D.baseChange B).schemeCover.hom_ext
  intro i
  change D.index at i
  let fA : Spec (CommRingCat.of (Localization.Away (D.element i))) ⟶
      Spec (CommRingCat.of A) := D.schemeCover.f i
  let fB : Spec (CommRingCat.of (Localization.Away (algebraMap A B (D.element i)))) ⟶
      Spec (CommRingCat.of B) := (D.baseChange B).schemeCover.f i
  let l : Spec (CommRingCat.of (Localization.Away (algebraMap A B (D.element i)))) ⟶
      Spec (CommRingCat.of (Localization.Away (D.element i))) :=
    Spec.map (CommRingCat.ofHom (D.localBaseChange B i).toRingHom)
  let cB : Spec (CommRingCat.of (Localization.Away (algebraMap A B (D.element i)))) ⟶
      selectedChartScheme R n d := (D.baseChange B).chartMap i
  change fB ≫ (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      selectedQuotientMorphism R P) =
    fB ≫ selectedQuotientMorphism R (coordinateGrassmannianBaseChange B P)
  have hsquare : fB ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = l ≫ fA :=
    (D.localBaseChange_square B i).symm
  have hA : fA ≫ selectedQuotientMorphism R P = D.chartMap i :=
    D.ι_selectedQuotientMorphism i
  have hB : fB ≫ selectedQuotientMorphism R (coordinateGrassmannianBaseChange B P) =
      cB := (D.baseChange B).ι_selectedQuotientMorphism i
  have hchart : l ≫ D.chartMap i = cB := (D.baseChange_chartMap B i).symm
  calc
    _ = (fB ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫
        selectedQuotientMorphism R P := (Category.assoc _ _ _).symm
    _ = (l ≫ fA) ≫ selectedQuotientMorphism R P :=
      congrArg (fun f => f ≫ selectedQuotientMorphism R P) hsquare
    _ = l ≫ (fA ≫ selectedQuotientMorphism R P) := Category.assoc _ _ _
    _ = l ≫ D.chartMap i := congrArg (fun f => l ≫ f) hA
    _ = cB := hchart
    _ = _ := hB.symm

/-- Naturality holds for every algebra homomorphism, without flatness or injectivity. -/
theorem selectedQuotientMorphism_naturality (g : A →ₐ[R] B)
    (P : Module.Grassmannian A (Fin n → A) d) :
    letI : Algebra A B := g.toAlgebra
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ selectedQuotientMorphism R P =
      selectedQuotientMorphism R (coordinateGrassmannianBaseChange B P) := by
  let : Algebra A B := g.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  exact selectedQuotientMorphism_baseChange P

end FlagVarieties.Foundations.QuotientCharts
