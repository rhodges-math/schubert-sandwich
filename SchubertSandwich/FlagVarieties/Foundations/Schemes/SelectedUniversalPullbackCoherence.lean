import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedUniversalQuotient

/-!
# Canonical free-sheaf coherence for arbitrary geometric pullback

The composition comparison is related to the pushforward comparison
by adjunction. This identifies the canonical unit map, hence every original
free-sheaf generator, under arbitrary composition of scheme morphisms.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Adjunction identifies the canonical composition comparison with the
composition of pushforward functors. -/
theorem coordinatePullbackComp_adjoint (M : Z.Modules) (N : X.Modules)
    (q : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N
      ((Scheme.Modules.pullbackComp f g).inv.app M ≫ q) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv M N q ≫
        (Scheme.Modules.pushforwardComp f g).hom.app N := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  simp only [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc]
  rw [← h, Category.assoc, ← (Scheme.Modules.pushforwardComp f g).hom.naturality]
  simp only [Category.assoc]

/-- The canonical unit map for a composite is exactly the composite of the
canonical pullback unit maps. -/
@[reassoc]
theorem coordinatePullbackUnit_comp :
    (Scheme.Modules.pullbackComp f g).inv.app (QuotientPair.unitSheaf Z) ≫
      (Scheme.Modules.pullback f).map (QuotientPair.quotientPullbackUnitIso g).hom ≫
        (QuotientPair.quotientPullbackUnitIso f).hom =
      (QuotientPair.quotientPullbackUnitIso (f ≫ g)).hom := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  let : (SheafOfModules.pushforward (f ≫ g).toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).isRightAdjoint
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [coordinatePullbackComp_adjoint]
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map (QuotientPair.quotientPullbackUnitIso g).hom ≫
          (QuotientPair.quotientPullbackUnitIso f).hom)) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app _ = _
  rw [Adjunction.homEquiv_naturality_left]
  have hf : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (QuotientPair.quotientPullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hg : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (QuotientPair.quotientPullbackUnitIso g).hom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hfg : (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      (QuotientPair.quotientPullbackUnitIso (f ≫ g)).hom =
      SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  let tf : QuotientPair.unitSheaf Y ⟶
      (Scheme.Modules.pushforward f).obj (QuotientPair.unitSheaf X) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let tg : QuotientPair.unitSheaf Z ⟶
      (Scheme.Modules.pushforward g).obj (QuotientPair.unitSheaf Y) :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  let tfg : QuotientPair.unitSheaf Z ⟶
      (Scheme.Modules.pushforward (f ≫ g)).obj (QuotientPair.unitSheaf X) :=
    SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom
  have hleft := congrArg (fun t : QuotientPair.unitSheaf Y ⟶
      (Scheme.Modules.pushforward f).obj (QuotientPair.unitSheaf X) =>
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((QuotientPair.quotientPullbackUnitIso g).hom ≫ t) ≫
          (Scheme.Modules.pushforwardComp f g).hom.app (QuotientPair.unitSheaf X)) hf
  have hm : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((QuotientPair.quotientPullbackUnitIso g).hom ≫ tf) =
        tg ≫ (Scheme.Modules.pushforward g).map tf :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right
      (QuotientPair.quotientPullbackUnitIso g).hom tf).trans
        (congrArg (fun t => t ≫ (Scheme.Modules.pushforward g).map tf) hg)
  have hc : (tg ≫ (Scheme.Modules.pushforward g).map tf) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (QuotientPair.unitSheaf X) = tfg := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    rfl
  exact hleft.trans
    ((congrArg (fun t => t ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (QuotientPair.unitSheaf X)) hm).trans
        (hc.trans hfg.symm))

/-- Arbitrary pullback composition retains the canonical labelled free-sheaf comparison. -/
@[reassoc]
theorem coordinatePullbackFreeIso_comp (n : ℕ) :
    (Scheme.Modules.pullbackComp f g).inv.app (coordinateFreeSheaf Z n) ≫
      (Scheme.Modules.pullback f).map (coordinatePullbackFreeIso g n).hom ≫
        (coordinatePullbackFreeIso f n).hom =
      (coordinatePullbackFreeIso (f ≫ g) n).hom := by
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback (f ≫ g)) _ _
      (SheafOfModules.isColimitFreeCofan (R := Z.ringCatSheaf) (CoordinateIndex.{u} n)))
  intro i
  let F : Y.Modules ⥤ X.Modules := Scheme.Modules.pullback f
  let G : Z.Modules ⥤ Y.Modules := Scheme.Modules.pullback g
  let H : Z.Modules ⥤ X.Modules := Scheme.Modules.pullback (f ≫ g)
  let comparison : H ≅ G ⋙ F := (Scheme.Modules.pullbackComp f g).symm
  let source : QuotientPair.unitSheaf Z ⟶ coordinateFreeSheaf Z n := SheafOfModules.ιFree i
  let middle : QuotientPair.unitSheaf Y ⟶ coordinateFreeSheaf Y n := SheafOfModules.ιFree i
  let target : QuotientPair.unitSheaf X ⟶ coordinateFreeSheaf X n := SheafOfModules.ιFree i
  let ef : F.obj (coordinateFreeSheaf Y n) ⟶ coordinateFreeSheaf X n :=
    (coordinatePullbackFreeIso f n).hom
  let eg : G.obj (coordinateFreeSheaf Z n) ⟶ coordinateFreeSheaf Y n :=
    (coordinatePullbackFreeIso g n).hom
  let eh : H.obj (coordinateFreeSheaf Z n) ⟶ coordinateFreeSheaf X n :=
    (coordinatePullbackFreeIso (f ≫ g) n).hom
  let uf : F.obj (QuotientPair.unitSheaf Y) ⟶ QuotientPair.unitSheaf X :=
    (QuotientPair.quotientPullbackUnitIso f).hom
  let ug : G.obj (QuotientPair.unitSheaf Z) ⟶ QuotientPair.unitSheaf Y :=
    (QuotientPair.quotientPullbackUnitIso g).hom
  let uh : H.obj (QuotientPair.unitSheaf Z) ⟶ QuotientPair.unitSheaf X :=
    (QuotientPair.quotientPullbackUnitIso (f ≫ g)).hom
  have hn : H.map source ≫ comparison.hom.app (coordinateFreeSheaf Z n) =
      comparison.hom.app (QuotientPair.unitSheaf Z) ≫ F.map (G.map source) :=
    comparison.hom.naturality source
  have hf : F.map middle ≫ ef = uf ≫ target := coordinatePullbackIso_generator f i
  have hg : G.map source ≫ eg = ug ≫ middle := coordinatePullbackIso_generator g i
  have hh : H.map source ≫ eh = uh ≫ target := coordinatePullbackIso_generator (f ≫ g) i
  have hu : comparison.hom.app (QuotientPair.unitSheaf Z) ≫ F.map ug ≫ uf = uh :=
    coordinatePullbackUnit_comp f g
  have hd : F.map (G.map source) ≫ (F.map eg ≫ ef) = F.map ug ≫ (uf ≫ target) := by
    calc
      F.map (G.map source) ≫ (F.map eg ≫ ef) =
          (F.map (G.map source) ≫ F.map eg) ≫ ef := (Category.assoc _ _ _).symm
      _ = F.map (G.map source ≫ eg) ≫ ef :=
        congrArg (fun k => k ≫ ef) (F.map_comp _ _).symm
      _ = F.map (ug ≫ middle) ≫ ef := congrArg (fun k => F.map k ≫ ef) hg
      _ = (F.map ug ≫ F.map middle) ≫ ef :=
        congrArg (fun k => k ≫ ef) (F.map_comp _ _)
      _ = F.map ug ≫ (F.map middle ≫ ef) := Category.assoc _ _ _
      _ = F.map ug ≫ (uf ≫ target) := congrArg (fun k => F.map ug ≫ k) hf
  change H.map source ≫
      (comparison.hom.app (coordinateFreeSheaf Z n) ≫ F.map eg ≫ ef) = H.map source ≫ eh
  calc
    H.map source ≫ (comparison.hom.app (coordinateFreeSheaf Z n) ≫ F.map eg ≫ ef) =
        (H.map source ≫ comparison.hom.app (coordinateFreeSheaf Z n)) ≫
          (F.map eg ≫ ef) := (Category.assoc _ _ _).symm
    _ = (comparison.hom.app (QuotientPair.unitSheaf Z) ≫ F.map (G.map source)) ≫
        (F.map eg ≫ ef) := congrArg (fun k => k ≫ (F.map eg ≫ ef)) hn
    _ = comparison.hom.app (QuotientPair.unitSheaf Z) ≫
        (F.map (G.map source) ≫ (F.map eg ≫ ef)) := Category.assoc _ _ _
    _ = comparison.hom.app (QuotientPair.unitSheaf Z) ≫ (F.map ug ≫ (uf ≫ target)) :=
      congrArg (fun k => comparison.hom.app (QuotientPair.unitSheaf Z) ≫ k) hd
    _ = (comparison.hom.app (QuotientPair.unitSheaf Z) ≫ F.map ug ≫ uf) ≫ target :=
      (congrArg (fun k => comparison.hom.app (QuotientPair.unitSheaf Z) ≫ k)
        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    _ = uh ≫ target := congrArg (fun k => k ≫ target) hu
    _ = H.map source ≫ eh := hh.symm

end FlagVarieties.Foundations.QuotientCharts
