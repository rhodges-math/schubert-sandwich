import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedSheafBaseChangeScalar

/-!
# Geometric pullback of original coordinate module maps

The proof expands each original generator into scalar multiples of the
original target generators, then applies sheaf pullback to that finite
sum. The comparison is Mathlib's canonical labelled free-sheaf comparison.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (A : CommRingCat.{u}) {n d : ℕ}

/-- A linear map in the original coordinates, transported through the
canonical associated-sheaf/free-sheaf identifications. -/
def coordinateSheafMap (L : (Fin n → A) →ₗ[A] (Fin d → A)) :
    coordinateFreeSheaf (Spec A) n ⟶ coordinateFreeSheaf (Spec A) d :=
  (coordinateTildeFreeIso A n).inv ≫ tilde.map (ModuleCat.ofHom L) ≫
    (coordinateTildeFreeIso A d).hom

/-- Decomposition of a column, using the original coordinate labels. -/
theorem coordinate_column_sum (L : (Fin n → A) →ₗ[A] (Fin d → A)) (i : Fin n) :
    L.comp (LinearMap.single A (fun _ : Fin n => A) i) =
      ∑ j : Fin d, (LinearMap.single A (fun _ : Fin d => A) j).comp
        (scalarLinear A (L (Pi.single i 1) j)) := by
  classical
  apply LinearMap.ext_ring
  ext j
  simp [scalarLinear, LinearMap.comp_apply, LinearMap.single_apply]

/-- A generator's image as a sum of scalar maps followed by labelled
free summand inclusions. -/
theorem coordinateSheafMap_generator_sum
    (L : (Fin n → A) →ₗ[A] (Fin d → A)) (i : Fin n) :
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n) ≫ coordinateSheafMap A L =
      (∑ j : Fin d, affineScalarSheafMap A (L (Pi.single i 1) j) ≫
        SheafOfModules.ιFree (⟨j⟩ : CoordinateIndex.{u} d) :
          QuotientPair.unitSheaf (Spec A) ⟶ coordinateFreeSheaf (Spec A) d) := by
  classical
  let T : ModuleCat A ⥤ (Spec A).Modules := tilde.functor A
  let : T.Additive := inferInstanceAs ((tilde.functor A).Additive)
  let source : ModuleCat.of A A ⟶ ModuleCat.of A (Fin n → A) :=
    ModuleCat.ofHom (LinearMap.single A (fun _ : Fin n => A) i)
  let linear : ModuleCat.of A (Fin n → A) ⟶ ModuleCat.of A (Fin d → A) :=
    ModuleCat.ofHom L
  let column (j : Fin d) : ModuleCat.of A A ⟶ ModuleCat.of A (Fin d → A) :=
    ModuleCat.ofHom (LinearMap.single A (fun _ : Fin d => A) j)
  let scalar (j : Fin d) : ModuleCat.of A A ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom (scalarLinear A (L (Pi.single i 1) j))
  let en : T.obj (ModuleCat.of A (Fin n → A)) ≅ coordinateFreeSheaf (Spec A) n :=
    coordinateTildeFreeIso A n
  let ed : T.obj (ModuleCat.of A (Fin d → A)) ≅ coordinateFreeSheaf (Spec A) d :=
    coordinateTildeFreeIso A d
  let inclusion : T.obj (ModuleCat.of A A) ⟶ coordinateFreeSheaf (Spec A) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  let target (j : Fin d) : T.obj (ModuleCat.of A A) ⟶ coordinateFreeSheaf (Spec A) d :=
    SheafOfModules.ιFree (⟨j⟩ : CoordinateIndex.{u} d)
  have hn : T.map source ≫ en.hom = inclusion := coordinateTildeFreeIso_generator A i
  have hd (j : Fin d) : T.map (column j) ≫ ed.hom = target j :=
    coordinateTildeFreeIso_generator A j
  have hs : ModuleCat.ofHom (∑ j : Fin d,
      (LinearMap.single A (fun _ : Fin d => A) j).comp
        (scalarLinear A (L (Pi.single i 1) j))) =
      ∑ j : Fin d, ModuleCat.ofHom
        ((LinearMap.single A (fun _ : Fin d => A) j).comp
          (scalarLinear A (L (Pi.single i 1) j))) := by
    apply ModuleCat.hom_ext
    simp
  have hl : source ≫ linear = ∑ j : Fin d, scalar j ≫ column j :=
    (congrArg (fun f : A →ₗ[A] (Fin d → A) => ModuleCat.ofHom f)
      (coordinate_column_sum A L i)).trans hs
  have hc : inclusion ≫ en.inv = T.map source :=
    (congrArg (fun f => f ≫ en.inv) hn.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => T.map source ≫ f) en.hom_inv_id).trans (Category.comp_id _)))
  change inclusion ≫ (en.inv ≫ T.map linear ≫ ed.hom) =
    ∑ j : Fin d, T.map (scalar j) ≫ target j
  calc
    inclusion ≫ (en.inv ≫ T.map linear ≫ ed.hom) =
        (inclusion ≫ en.inv) ≫ (T.map linear ≫ ed.hom) := (Category.assoc _ _ _).symm
    _ = T.map source ≫ (T.map linear ≫ ed.hom) :=
      congrArg (fun f => f ≫ (T.map linear ≫ ed.hom)) hc
    _ = (T.map source ≫ T.map linear) ≫ ed.hom := (Category.assoc _ _ _).symm
    _ = T.map (source ≫ linear) ≫ ed.hom :=
      congrArg (fun f => f ≫ ed.hom) (T.map_comp _ _).symm
    _ = T.map (∑ j : Fin d, scalar j ≫ column j) ≫ ed.hom :=
      congrArg (fun f => T.map f ≫ ed.hom) hl
    _ = (∑ j : Fin d, T.map (scalar j ≫ column j)) ≫ ed.hom :=
      congrArg (fun f => f ≫ ed.hom) (T.map_sum _ _)
    _ = ∑ j : Fin d, T.map (scalar j ≫ column j) ≫ ed.hom :=
      Preadditive.sum_comp _ _ _
    _ = ∑ j : Fin d, T.map (scalar j) ≫ target j := by
      apply Finset.sum_congr rfl
      intro j _
      exact (congrArg (fun f => f ≫ ed.hom) (T.map_comp _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (fun f => T.map (scalar j) ≫ f) (hd j)))

variable {A} {B : CommRingCat.{u}} (k : A ⟶ B)
  (L : (Fin n → A) →ₗ[A] (Fin d → A))
  (L' : (Fin n → B) →ₗ[B] (Fin d → B))

/-- Geometric pullback naturality of a coordinate sheaf map, when its
original column coefficients are carried along the specified ring map. -/
theorem coordinateSheafMap_pullback
    (h : ∀ (i : Fin n) (j : Fin d), k (L (Pi.single i 1) j) = L' (Pi.single i 1) j) :
    (Scheme.Modules.pullback (Spec.map k)).map (coordinateSheafMap A L) ≫
      (coordinatePullbackIso (Spec.map k) d).hom =
    (coordinatePullbackIso (Spec.map k) n).hom ≫ coordinateSheafMap B L' := by
  classical
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback (Spec.map k)) _ _
      (SheafOfModules.isColimitFreeCofan
        (R := (Spec A).ringCatSheaf) (CoordinateIndex.{u} n)))
  intro i
  rcases i with ⟨i⟩
  let P : (Spec A).Modules ⥤ (Spec B).Modules := Scheme.Modules.pullback (Spec.map k)
  let : P.Additive := inferInstanceAs ((Scheme.Modules.pullback (Spec.map k)).Additive)
  let unit : P.obj (QuotientPair.unitSheaf (Spec A)) ≅ QuotientPair.unitSheaf (Spec B) :=
    QuotientPair.quotientPullbackUnitIso (Spec.map k)
  let en : P.obj (coordinateFreeSheaf (Spec A) n) ≅ coordinateFreeSheaf (Spec B) n :=
    coordinatePullbackIso (Spec.map k) n
  let ed : P.obj (coordinateFreeSheaf (Spec A) d) ≅ coordinateFreeSheaf (Spec B) d :=
    coordinatePullbackIso (Spec.map k) d
  let source : QuotientPair.unitSheaf (Spec A) ⟶ coordinateFreeSheaf (Spec A) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  let sourceB : QuotientPair.unitSheaf (Spec B) ⟶ coordinateFreeSheaf (Spec B) n :=
    SheafOfModules.ιFree (⟨i⟩ : CoordinateIndex.{u} n)
  let linear : coordinateFreeSheaf (Spec A) n ⟶ coordinateFreeSheaf (Spec A) d :=
    coordinateSheafMap A L
  let linearB : coordinateFreeSheaf (Spec B) n ⟶ coordinateFreeSheaf (Spec B) d :=
    coordinateSheafMap B L'
  let target (j : Fin d) : QuotientPair.unitSheaf (Spec A) ⟶
      coordinateFreeSheaf (Spec A) d :=
    SheafOfModules.ιFree (⟨j⟩ : CoordinateIndex.{u} d)
  let targetB (j : Fin d) : QuotientPair.unitSheaf (Spec B) ⟶
      coordinateFreeSheaf (Spec B) d :=
    SheafOfModules.ιFree (⟨j⟩ : CoordinateIndex.{u} d)
  let scalar (j : Fin d) := affineScalarSheafMap A (L (Pi.single i 1) j)
  let scalarB (j : Fin d) := affineScalarSheafMap B (L' (Pi.single i 1) j)
  have hn : P.map source ≫ en.hom = unit.hom ≫ sourceB :=
    coordinatePullbackIso_generator (Spec.map k) (⟨i⟩ : CoordinateIndex.{u} n)
  have hd (j : Fin d) : P.map (target j) ≫ ed.hom = unit.hom ≫ targetB j :=
    coordinatePullbackIso_generator (Spec.map k) (⟨j⟩ : CoordinateIndex.{u} d)
  have ha (j : Fin d) : P.map (scalar j) ≫ unit.hom = unit.hom ≫ scalarB j :=
    (affineScalarSheafMap_pullback k (L (Pi.single i 1) j)).trans
      (congrArg (fun r : B => unit.hom ≫ affineScalarSheafMap B r) (h i j))
  have ga : source ≫ linear = ∑ j : Fin d, scalar j ≫ target j :=
    coordinateSheafMap_generator_sum A L i
  have gb : sourceB ≫ linearB = ∑ j : Fin d, scalarB j ≫ targetB j :=
    coordinateSheafMap_generator_sum B L' i
  have hc (j : Fin d) : P.map (scalar j ≫ target j) ≫ ed.hom =
      unit.hom ≫ (scalarB j ≫ targetB j) := by
    calc
      P.map (scalar j ≫ target j) ≫ ed.hom =
          (P.map (scalar j) ≫ P.map (target j)) ≫ ed.hom :=
        congrArg (fun f => f ≫ ed.hom) (P.map_comp _ _)
      _ = P.map (scalar j) ≫ (P.map (target j) ≫ ed.hom) := Category.assoc _ _ _
      _ = P.map (scalar j) ≫ (unit.hom ≫ targetB j) :=
        congrArg (fun f => P.map (scalar j) ≫ f) (hd j)
      _ = (P.map (scalar j) ≫ unit.hom) ≫ targetB j := (Category.assoc _ _ _).symm
      _ = (unit.hom ≫ scalarB j) ≫ targetB j := congrArg (fun f => f ≫ targetB j) (ha j)
      _ = unit.hom ≫ (scalarB j ≫ targetB j) := Category.assoc _ _ _
  change P.map source ≫ (P.map linear ≫ ed.hom) =
    P.map source ≫ (en.hom ≫ linearB)
  calc
    P.map source ≫ (P.map linear ≫ ed.hom) =
        (P.map source ≫ P.map linear) ≫ ed.hom := (Category.assoc _ _ _).symm
    _ = P.map (source ≫ linear) ≫ ed.hom :=
      congrArg (fun f => f ≫ ed.hom) (P.map_comp _ _).symm
    _ = P.map (∑ j : Fin d, scalar j ≫ target j) ≫ ed.hom :=
      congrArg (fun f => P.map f ≫ ed.hom) ga
    _ = (∑ j : Fin d, P.map (scalar j ≫ target j)) ≫ ed.hom :=
      congrArg (fun f => f ≫ ed.hom) (P.map_sum _ _)
    _ = ∑ j : Fin d, P.map (scalar j ≫ target j) ≫ ed.hom :=
      Preadditive.sum_comp _ _ _
    _ = ∑ j : Fin d, unit.hom ≫ (scalarB j ≫ targetB j) :=
      Finset.sum_congr rfl (fun j _ => hc j)
    _ = unit.hom ≫ (∑ j : Fin d, scalarB j ≫ targetB j) :=
      (Preadditive.comp_sum _ _ _).symm
    _ = unit.hom ≫ (sourceB ≫ linearB) := congrArg (fun f => unit.hom ≫ f) gb.symm
    _ = (unit.hom ≫ sourceB) ≫ linearB := (Category.assoc _ _ _).symm
    _ = (P.map source ≫ en.hom) ≫ linearB := congrArg (fun f => f ≫ linearB) hn.symm
    _ = P.map source ≫ (en.hom ≫ linearB) := Category.assoc _ _ _

end FlagVarieties.Foundations.QuotientCharts
