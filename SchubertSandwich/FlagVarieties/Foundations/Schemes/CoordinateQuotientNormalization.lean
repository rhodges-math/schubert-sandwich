import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateQuotientPullbackSource

/-!
# Normalization of the affine free-source comparison

The adjunction-derived affine tilde comparison agrees with the
generator-labelled free-sheaf pullback comparison used by the quotient charts.
-/

noncomputable section

namespace FlagVarieties.Foundations.AffineTildePullback

open AlgebraicGeometry CategoryTheory

universe u

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The sheaf base-change isomorphism is normalized by the units of the two
adjunctions, including the scalar-action comparison on top sections. -/
theorem baseChangeNatIso_unit (M : ModuleCat.{u} R) :
    (sheafAdjunction φ).unit.app M ≫
        ((Scheme.Modules.pushforward (specMap φ) ⋙
          moduleSpecΓFunctor (R := R))).map ((baseChangeNatIso φ).hom.app M) ≫
        (rightAdjunctionIso φ).hom.app
          ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).obj M) =
      (moduleAdjunction φ).unit.app M := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (sheafAdjunction φ)
    ((moduleAdjunction φ).ofNatIsoRight (rightAdjunctionIso φ).symm) M
  have h' := congrArg (fun t => t ≫ (rightAdjunctionIso φ).hom.app
      ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).obj M)) h
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_hom] at h'
  have hcancel := congrArg (fun t => t.app
      ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).obj M))
    (Iso.inv_hom_id (rightAdjunctionIso φ))
  simp only [NatTrans.comp_app, NatTrans.id_app] at hcancel
  simp only [Category.assoc, hcancel] at h'
  exact h'.trans (Category.comp_id _)

/-- The affine comparison takes the original top section `m` to the section
represented by `1 ⊗ m` in the scalar extension. -/
theorem baseChangeNatIso_top (M : ModuleCat.{u} R) (m : M) :
    ((baseChangeNatIso φ).hom.app M).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
          (tilde M)).app ⊤ ((tilde.toOpen M ⊤) m)) =
      (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj M) ⊤)
        ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M m) := by
  have h := congrArg (fun (t : M ⟶
      (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom).obj
        ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).obj M)) => t m)
    (baseChangeNatIso_unit φ M)
  simp only [ModuleCat.hom_comp] at h
  exact h

/-- Scalar extension of the coefficient ring as a module, with the
coefficient homomorphism determining the tensor product. -/
def extendedScalarIso :
    (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R R) ≅
      ModuleCat.of S S := by
  letI : Algebra R S := φ.hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

/-- The scalar-extension isomorphism sends the image of the coefficient-ring unit to the unit. -/
theorem extendedScalarIso_unit :
    (extendedScalarIso φ).hom
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app
        (ModuleCat.of R R) (1 : R)) = (1 : S) := by
  let : Algebra R S := φ.hom.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S)
    ((1 : S) ⊗ₜ[R] (1 : R)) = (1 : S)
  simp

/-- The global section associated to the coefficient-ring unit is the structure-sheaf unit. -/
theorem tildeSelf_top_one (A : CommRingCat.{u}) :
    (tilde.toOpen (ModuleCat.of A A) ⊤) (1 : A) =
      (1 : Γ(Spec A, ⊤)) := by
  change (algebraMap A Γ(Spec A, ⊤)) 1 = 1
  simp

/-- The sheaf map induced by a module map acts on global sections by that module map. -/
theorem tildeMap_top_apply {M N : ModuleCat.{u} S} (g : M ⟶ N) (m : M) :
    (tilde.map g).app ⊤ ((tilde.toOpen M ⊤) m) =
      (tilde.toOpen N ⊤) (g m) := by
  have h := ConcreteCategory.congr_hom (tilde.toOpen_map_app g ⊤) m
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change (tilde.map g).app ⊤ ((tilde.toOpen M ⊤) m) =
    (tilde.toOpen N ⊤) (g m) at h
  exact h

/-- The canonical structure-sheaf pullback takes the pulled-back global unit
to the global unit. -/
theorem quotientPullbackUnitIso_top_one :
    ((FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (specMap φ)).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
        (tilde (ModuleCat.of R R))).app ⊤ (1 : Γ(Spec R, ⊤))) =
      (1 : Γ(Spec S, ⊤)) := by
  let : (SheafOfModules.pushforward (specMap φ).toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).isRightAdjoint
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (specMap φ).toRingCatSheafHom
  change (Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
      (FlagVarieties.Foundations.QuotientPair.unitSheaf (Spec R)) ≫
      (Scheme.Modules.pushforward (specMap φ)).map
        (FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (specMap φ)).hom = _ at hu
  have h := congrArg
    (fun (t : FlagVarieties.Foundations.QuotientPair.unitSheaf (Spec R) ⟶
        (Scheme.Modules.pushforward (specMap φ)).obj
          (FlagVarieties.Foundations.QuotientPair.unitSheaf (Spec S))) =>
      t.app ⊤ (1 : Γ(Spec R, ⊤))) hu
  change ((FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (specMap φ)).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
        (tilde (ModuleCat.of R R))).app ⊤ (1 : Γ(Spec R, ⊤))) =
    (specMap φ).app ⊤ (1 : Γ(Spec R, ⊤)) at h
  exact h.trans ((specMap φ).app ⊤).hom.map_one

/-- On the coefficient module, the adjunction comparison is the canonical
pullback of the structure sheaf. -/
theorem baseChangeScalarIso_eq :
    (baseChangeIso φ (ModuleCat.of R R)).hom ≫
        tilde.map (extendedScalarIso φ).hom =
      (FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (specMap φ)).hom := by
  apply ((sheafAdjunction φ).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (tilde.map (extendedScalarIso φ).hom).app ⊤
      (((baseChangeIso φ (ModuleCat.of R R)).hom).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
          (tilde (ModuleCat.of R R))).app ⊤
            ((tilde.toOpen (ModuleCat.of R R) ⊤) (1 : R)))) =
    ((FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (specMap φ)).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
        (tilde (ModuleCat.of R R))).app ⊤
          ((tilde.toOpen (ModuleCat.of R R) ⊤) (1 : R)))
  rw [tildeSelf_top_one R]
  rw [quotientPullbackUnitIso_top_one φ]
  have h := baseChangeNatIso_top φ (ModuleCat.of R R) (1 : R)
  rw [tildeSelf_top_one R] at h
  change ((baseChangeIso φ (ModuleCat.of R R)).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (specMap φ)).unit.app
        (tilde (ModuleCat.of R R))).app ⊤ (1 : Γ(Spec R, ⊤))) =
      (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R R)) ⊤)
        ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app
          (ModuleCat.of R R) (1 : R)) at h
  let m : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R R) :=
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app (ModuleCat.of R R) (1 : R)
  have hm : (extendedScalarIso φ).hom m = (1 : S) := extendedScalarIso_unit φ
  exact (congrArg (fun s => (tilde.map (extendedScalarIso φ).hom).app ⊤ s) h).trans
    ((tildeMap_top_apply (extendedScalarIso φ).hom m).trans
      ((congrArg (tilde.toOpen (ModuleCat.of S S) ⊤) hm).trans (tildeSelf_top_one S)))

end FlagVarieties.Foundations.AffineTildePullback

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]

/-- The scalar tensor identification in the same algebra instance as the
coordinate tensor identification. -/
def coordinateExtendedScalarIso :
    (ModuleCat.extendScalars (algebraMap R B)).obj (ModuleCat.of R R) ≅
      ModuleCat.of B B :=
  eqToIso (coordinateExtendScalarsObjEq R B (ModuleCat.of R R)) ≪≫
    (TensorProduct.AlgebraTensorModule.rid R B B).toModuleIso

/-- The coordinate scalar-extension isomorphism agrees with the coefficient-ring scalar
extension. -/
theorem coordinateExtendedScalarIso_eq :
    coordinateExtendedScalarIso R B =
      AffineTildePullback.extendedScalarIso
        (CommRingCat.ofHom (algebraMap R B)) := by
  have h : (algebraMap R B).toAlgebra = inferInstanceAs (Algebra R B) :=
    toAlgebra_algebraMap
  rw [← h]
  rfl

/-- Scalar extension carries each old standard coordinate inclusion to the
identically labelled new inclusion. -/
theorem coordinateExtendedSingle_source {n : ℕ} (i : Fin n) :
    (ModuleCat.extendScalars (algebraMap R B)).map
        (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i)) ≫
      (coordinateExtendedFreeIso R B (n := n)).hom =
    (coordinateExtendedScalarIso R B).hom ≫
      ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) i) := by
  unfold coordinateExtendedFreeIso coordinateExtendedScalarIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, coordinateExtendScalarsMapEq]
  simp only [Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  change (coordinateTensorFreeEquiv R B (n := n)).toLinearMap.comp
      ((LinearMap.single R (fun _ : Fin n => R) i).baseChange B) =
    (LinearMap.single B (fun _ : Fin n => B) i).comp
      (TensorProduct.AlgebraTensorModule.rid R B B).toLinearMap
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b r =>
      ext j
      simp [coordinateTensorFreeEquiv, LinearMap.comp_apply,
        LinearMap.baseChange_tmul, TensorProduct.piScalarRightHom_tmul,
        TensorProduct.AlgebraTensorModule.rid_tmul, Pi.single_apply]
  | add x y hx hy => simpa only [map_add, Pi.single_add] using congrArg₂ (· + ·) hx hy

/-- The extended coordinate identity is preserved by the associated-sheaf functor. -/
private theorem coordinateExtendedSingle_tilde {n : ℕ} (i : Fin n) :
    (tilde.functor (CommRingCat.of B)).map
        ((ModuleCat.extendScalars (algebraMap R B)).map
          (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i))) ≫
      (tilde.functor (CommRingCat.of B)).map (coordinateExtendedFreeIso R B (n := n)).hom =
    (tilde.functor (CommRingCat.of B)).map (coordinateExtendedScalarIso R B).hom ≫
      (tilde.functor (CommRingCat.of B)).map
        (ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) i)) := by
  let T : ModuleCat B ⥤ (Spec (CommRingCat.of B)).Modules := tilde.functor (CommRingCat.of B)
  exact (T.map_comp _ _).symm.trans
    ((congrArg (fun k => T.map k) (coordinateExtendedSingle_source R B i)).trans
      (T.map_comp _ _))

/-- Scalar normalization identifies the two coefficient-sheaf pullback comparisons. -/
private theorem coordinateTildeScalar_source :
    (AffineTildePullback.baseChangeIso (CommRingCat.ofHom (algebraMap R B))
      (ModuleCat.of R R)).hom ≫ tilde.map (coordinateExtendedScalarIso R B).hom =
    (FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).hom := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have h := congrArg (fun e => (AffineTildePullback.baseChangeIso φ
    (ModuleCat.of R R)).hom ≫ tilde.map e.hom) (coordinateExtendedScalarIso_eq R B)
  exact h.trans (AffineTildePullback.baseChangeScalarIso_eq φ)

/-- Before taking a free-sheaf frame, scalar extension preserves the labelled coordinate map. -/
private theorem coordinateTildeSingle_source {n : ℕ} (i : Fin n) :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
        (tilde.map (ModuleCat.ofHom
          (LinearMap.single R (fun _ : Fin n => R) i))) ≫
      (coordinateTildeFreePullbackIso R B (n := n)).hom =
    (FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).hom ≫
        tilde.map (ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) i)) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  let F := Scheme.Modules.pullback (Spec.map φ)
  let E : ModuleCat R ⥤ ModuleCat B := ModuleCat.extendScalars (algebraMap R B)
  let T : ModuleCat B ⥤ (Spec (CommRingCat.of B)).Modules := tilde.functor (CommRingCat.of B)
  let M := ModuleCat.of R R
  let V := ModuleCat.of R (Fin n → R)
  let sR : M ⟶ V := ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i)
  let sB : ModuleCat.of B B ⟶ ModuleCat.of B (Fin n → B) :=
    ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) i)
  let es : E.obj M ≅ ModuleCat.of B B := coordinateExtendedScalarIso R B
  let ev : E.obj V ≅ ModuleCat.of B (Fin n → B) := coordinateExtendedFreeIso R B
  let bs : F.obj (tilde M) ≅ T.obj (E.obj M) := AffineTildePullback.baseChangeIso φ M
  let bv : F.obj (tilde V) ≅ T.obj (E.obj V) := AffineTildePullback.baseChangeIso φ V
  let unit : F.obj (tilde M) ≅ T.obj (ModuleCat.of B B) :=
    FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (Spec.map φ)
  have hn : F.map (tilde.map sR) ≫ bv.hom = bs.hom ≫ T.map (E.map sR) :=
    AffineTildePullback.baseChangeIso_map φ sR
  have hm : T.map (E.map sR) ≫ T.map ev.hom = T.map es.hom ≫ T.map sB :=
    coordinateExtendedSingle_tilde R B i
  have hs : bs.hom ≫ T.map es.hom = unit.hom := coordinateTildeScalar_source R B
  have hmain : F.map (tilde.map sR) ≫ (bv.hom ≫ T.map ev.hom) =
      unit.hom ≫ T.map sB := by
    calc
      F.map (tilde.map sR) ≫ (bv.hom ≫ T.map ev.hom) =
          (F.map (tilde.map sR) ≫ bv.hom) ≫ T.map ev.hom := (Category.assoc _ _ _).symm
      _ = (bs.hom ≫ T.map (E.map sR)) ≫ T.map ev.hom :=
        congrArg (fun k => k ≫ T.map ev.hom) hn
      _ = bs.hom ≫ (T.map (E.map sR) ≫ T.map ev.hom) := Category.assoc _ _ _
      _ = bs.hom ≫ (T.map es.hom ≫ T.map sB) := congrArg (fun k => bs.hom ≫ k) hm
      _ = (bs.hom ≫ T.map es.hom) ≫ T.map sB := (Category.assoc _ _ _).symm
      _ = unit.hom ≫ T.map sB :=
        congrArg (fun k : F.obj (tilde M) ⟶ T.obj (ModuleCat.of B B) => k ≫ T.map sB) hs
  convert hmain using 1
  rfl

/-- The free-sheaf pullback comparison preserves each labelled coordinate generator. -/
theorem coordinateTildeFreePullbackIso_generator {n : ℕ} (i : Fin n) :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
        (tilde.map (ModuleCat.ofHom
          (LinearMap.single R (fun _ : Fin n => R) i))) ≫
      (coordinateTildeFreePullbackIso R B (n := n)).hom ≫
      (coordinateTildeFreeIso (CommRingCat.of B) n).hom =
    (FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).hom ≫
      SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  let F := Scheme.Modules.pullback (Spec.map φ)
  let source : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of R)) ⟶ tilde (ModuleCat.of R (Fin n → R)) :=
    tilde.map (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i))
  let single : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of B)) ⟶ tilde (ModuleCat.of B (Fin n → B)) :=
    tilde.map (ModuleCat.ofHom (LinearMap.single B (fun _ : Fin n => B) i))
  let ambient := (coordinateTildeFreePullbackIso R B (n := n)).hom
  let frame := coordinateTildeFreeIso (CommRingCat.of B) n
  let unit := FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (Spec.map φ)
  let target : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of B)) ⟶ coordinateFreeSheaf (Spec (CommRingCat.of B)) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  have hs : F.map source ≫ ambient = unit.hom ≫ single := coordinateTildeSingle_source R B i
  have hg : single ≫ frame.hom = target := coordinateTildeFreeIso_generator (CommRingCat.of B) i
  change F.map source ≫ (ambient ≫ frame.hom) = unit.hom ≫ target
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ frame.hom) hs).trans
      ((Category.assoc _ _ _).trans (congrArg (fun k => unit.hom ≫ k) hg)))

/-- The adjunction-derived ambient source comparison agrees with Mathlib's
canonical labelled free-sheaf pullback comparison. -/
theorem CoordinateTildeFree.pullbackIso_normalized {n : ℕ} :
    (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
          (coordinateTildeFreeIso (CommRingCat.of R) n).hom ≫
      (coordinatePullbackFreeIso
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) n).hom =
    (coordinateTildeFreePullbackIso R B (n := n)).hom ≫
      (coordinateTildeFreeIso (CommRingCat.of B) n).hom := by
  apply (cancel_epi ((Scheme.Modules.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
      (coordinateTildeFreeIso (CommRingCat.of R) n).inv)).mp
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))) _ _
      (SheafOfModules.isColimitFreeCofan
        (R := (Spec (CommRingCat.of R)).ringCatSheaf) (CoordinateIndex.{u} n)))
  intro i
  rcases i with ⟨i⟩
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  let F := Scheme.Modules.pullback (Spec.map φ)
  let en := coordinateTildeFreeIso (CommRingCat.of R) n
  let eb := coordinateTildeFreeIso (CommRingCat.of B) n
  let standard := (coordinatePullbackFreeIso (Spec.map φ) n).hom
  let ambient := (coordinateTildeFreePullbackIso R B (n := n)).hom
  let source : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of R)) ⟶ coordinateFreeSheaf (Spec (CommRingCat.of R)) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  let single : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of R)) ⟶ tilde (ModuleCat.of R (Fin n → R)) :=
    tilde.map (ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i))
  let target : FlagVarieties.Foundations.QuotientPair.unitSheaf
      (Spec (CommRingCat.of B)) ⟶ coordinateFreeSheaf (Spec (CommRingCat.of B)) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  let unit := FlagVarieties.Foundations.QuotientPair.quotientPullbackUnitIso (Spec.map φ)
  have hinc : single ≫ en.hom = source := coordinateTildeFreeIso_generator (CommRingCat.of R) i
  have hgen : source ≫ en.inv = single :=
    (congrArg (fun k => k ≫ en.inv) hinc.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => single ≫ k) en.hom_inv_id).trans (Category.comp_id _)))
  have hpgen : F.map source ≫ F.map en.inv = F.map single :=
    (F.map_comp _ _).symm.trans (congrArg (fun k => F.map k) hgen)
  have hcancel : F.map en.inv ≫ F.map en.hom = 𝟙 _ :=
    (F.map_comp _ _).symm.trans
      ((congrArg (fun k => F.map k) en.inv_hom_id).trans (F.map_id _))
  have hc : F.map en.inv ≫ (F.map en.hom ≫ standard) = standard :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ standard) hcancel).trans (Category.id_comp _))
  have hstd : F.map source ≫ standard = unit.hom ≫ target :=
    coordinatePullbackIso_generator (Spec.map φ) (⟨i⟩ : CoordinateIndex.{u} n)
  have hamb : F.map single ≫ (ambient ≫ eb.hom) = unit.hom ≫ target :=
    coordinateTildeFreePullbackIso_generator R B i
  change F.map source ≫ (F.map en.inv ≫ F.map en.hom ≫ standard) =
    F.map source ≫ (F.map en.inv ≫ ambient ≫ eb.hom)
  calc
    F.map source ≫ (F.map en.inv ≫ F.map en.hom ≫ standard) =
        F.map source ≫ standard := congrArg (fun k => F.map source ≫ k) hc
    _ = unit.hom ≫ target := hstd
    _ = F.map single ≫ (ambient ≫ eb.hom) := hamb.symm
    _ = (F.map source ≫ F.map en.inv) ≫ (ambient ≫ eb.hom) :=
      congrArg (fun k => k ≫ (ambient ≫ eb.hom)) hpgen.symm
    _ = F.map source ≫ (F.map en.inv ≫ ambient ≫ eb.hom) := Category.assoc _ _ _

end FlagVarieties.Foundations.QuotientCharts
