import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedPresentationSheaf

/-!
# Original coordinate generators under the free-sheaf comparison

The comparison with a free sheaf respects each original summand map, not
merely its abstract isomorphism class. These identities are used to compare
matrix quotient maps after scheme restriction and base change.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (A : CommRingCat.{u})

/-- The associated-sheaf coproduct comparison retains each labelled summand. -/
theorem tildeFinsupp_generator (I : Type u) (i : I) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle i : A →ₗ[A] (I →₀ A))) ≫
        (tildeFinsupp I).hom = SheafOfModules.ιFree i := by
  classical
  let H : IsColimit ((tilde.functor A).mapCocone (ModuleCat.finsuppCocone A A I)) :=
    isColimitOfPreserves (tilde.functor A) (ModuleCat.finsuppCoconeIsColimit A A I)
  let e : (Discrete.functor fun (_ : I) => ModuleCat.of A A) ⋙ tilde.functor A ≅
      Discrete.functor fun _ => SheafOfModules.unit (Spec A).ringCatSheaf :=
    Discrete.natIso (fun _ => tildeSelf)
  exact ((IsColimit.precomposeHomEquiv e.symm _).symm H).comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct _) (Discrete.mk i)

/-- The original coordinate inclusion is sent to the identically labelled free summand. -/
theorem coordinateTildeFreeIso_generator {n : ℕ} (i : Fin n) :
    tilde.map (ModuleCat.ofHom (LinearMap.single A (fun _ : Fin n => A) i)) ≫
        (coordinateTildeFreeIso A n).hom = SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n) := by
  have he : (coordinateFinsuppEquiv A n).toLinearMap.comp
      (LinearMap.single A (fun _ : Fin n => A) i) =
        (Finsupp.lsingle ⟨i⟩ : A →ₗ[A] (CoordinateIndex.{u} n →₀ A)) := by
    apply LinearMap.ext_ring
    exact coordinateFinsuppEquiv_single A i
  let s : ModuleCat.of A A ⟶ ModuleCat.of A (Fin n → A) :=
    ModuleCat.ofHom (LinearMap.single A (fun _ : Fin n => A) i)
  let c : ModuleCat.of A (Fin n → A) ⟶
      ModuleCat.of A (CoordinateIndex.{u} n →₀ A) :=
    ModuleCat.ofHom (coordinateFinsuppEquiv A n).toLinearMap
  let e : (tilde.functor A).obj (ModuleCat.of A (CoordinateIndex.{u} n →₀ A)) ≅
      coordinateFreeSheaf (Spec A) n := tildeFinsupp (CoordinateIndex.{u} n)
  have hsc : s ≫ c = ModuleCat.ofHom
      (Finsupp.lsingle ⟨i⟩ : A →ₗ[A] (CoordinateIndex.{u} n →₀ A)) :=
    congrArg (fun q => ModuleCat.ofHom q) he
  have hm : (tilde.functor A).map s ≫ (tilde.functor A).map c =
      (tilde.functor A).map (ModuleCat.ofHom
        (Finsupp.lsingle ⟨i⟩ : A →ₗ[A] (CoordinateIndex.{u} n →₀ A))) :=
    ((tilde.functor A).map_comp s c).symm.trans
      (congrArg (fun q => (tilde.functor A).map q) hsc)
  change (tilde.functor A).map s ≫ ((tilde.functor A).map c ≫ e.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q => q ≫ e.hom) hm).trans (tildeFinsupp_generator A _ _))


end FlagVarieties.Foundations.QuotientCharts
