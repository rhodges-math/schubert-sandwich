import SchubertSandwich.FlagVarieties.Foundations.Schemes.ProjectiveLineCompatibility

/-! # Naturality of the homogeneous chart maps -/

noncomputable section

namespace FlagVarieties.Foundations.ProjectiveChartCompatibility

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

/-- The canonical map from a section's basic open to the corresponding affine localization. -/
def globalBasicOpenMap (X : Scheme.{u}) (r : Γ(X, ⊤)) :
    (X.basicOpen r).toScheme ⟶ Spec (.of (Localization.Away r)) :=
  X.toSpecΓ.resLE (PrimeSpectrum.basicOpen r) (X.basicOpen r)
    (X.toSpecΓ_preimage_basicOpen r).ge ≫ (basicOpenIsoSpecAway r).hom
/-- The affine localization map of a global basic open is natural under scheme morphisms. -/
theorem globalBasicOpenMap_naturality {X Y : Scheme.{u}} (f : Y ⟶ X) (r : Γ(X, ⊤)) :
    f.resLE (X.basicOpen r) (Y.basicOpen (f.appTop r))
      (f.preimage_basicOpen_top r).ge ≫ globalBasicOpenMap X r =
    globalBasicOpenMap Y (f.appTop r) ≫
      Spec.map (CommRingCat.ofHom (Localization.awayMap f.appTop.hom r)) := by
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, ⊤) (Localization.Away r))))]
  simp only [globalBasicOpenMap, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hc : (Localization.awayMap f.appTop.hom r).comp
      (algebraMap Γ(X, ⊤) (Localization.Away r)) =
      (algebraMap Γ(Y, ⊤) (Localization.Away (f.appTop r))).comp f.appTop.hom :=
    IsLocalization.map_comp _
  rw [hc, CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [basicOpenIsoSpecAway_hom_SpecMap_assoc]
  let U : X.Opens := X.basicOpen r
  let V : Y.Opens := Y.basicOpen (f.appTop r)
  let SX : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen r
  let SY : (Spec Γ(Y, ⊤)).Opens := PrimeSpectrum.basicOpen (f.appTop r)
  let fr : V.toScheme ⟶ U.toScheme :=
    f.resLE U V (f.preimage_basicOpen_top r).ge
  let gx : U.toScheme ⟶ SX.toScheme :=
    X.toSpecΓ.resLE SX U (X.toSpecΓ_preimage_basicOpen r).ge
  let gy : V.toScheme ⟶ SY.toScheme :=
    Y.toSpecΓ.resLE SY V (Y.toSpecΓ_preimage_basicOpen (f.appTop r)).ge
  have hf : fr ≫ U.ι = V.ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f (f.preimage_basicOpen_top r).ge
  have hx : gx ≫ SX.ι = U.ι ≫ X.toSpecΓ :=
    Scheme.Hom.resLE_comp_ι X.toSpecΓ (X.toSpecΓ_preimage_basicOpen r).ge
  have hy : gy ≫ SY.ι = V.ι ≫ Y.toSpecΓ :=
    Scheme.Hom.resLE_comp_ι Y.toSpecΓ
      (Y.toSpecΓ_preimage_basicOpen (f.appTop r)).ge
  change fr ≫ gx ≫ SX.ι = gy ≫ SY.ι ≫ Spec.map f.appTop
  calc
    fr ≫ gx ≫ SX.ι = fr ≫ U.ι ≫ X.toSpecΓ :=
      congrArg (fun k => fr ≫ k) hx
    _ = (V.ι ≫ f) ≫ X.toSpecΓ :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ X.toSpecΓ) hf)
    _ = V.ι ≫ Y.toSpecΓ ≫ Spec.map f.appTop :=
      (Category.assoc _ _ _).trans
        (congrArg (fun k => V.ι ≫ k) (Scheme.toSpecΓ_naturality f))
    _ = (gy ≫ SY.ι) ≫ Spec.map f.appTop :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ Spec.map f.appTop) hy.symm)
    _ = gy ≫ SY.ι ≫ Spec.map f.appTop := Category.assoc _ _ _

variable {σ : Type*} {A : Type u} [CommRing A]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Evaluation of homogeneous fractions commutes with composition of coefficient homomorphisms. -/
theorem evaluatedAwayMap_comp {B C : Type u} [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (t : A) :
    (Localization.awayMap g (f t)).comp (evaluatedAwayMap 𝒜 f t) =
      evaluatedAwayMap 𝒜 (g.comp f) t := by
  unfold evaluatedAwayMap
  rw [← RingHom.comp_assoc]
  congr 1
  apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
  ext a
  simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map,
    IsLocalization.map_eq]
/-- The Proj chart morphism factors through the global basic-open localization map. -/
theorem toBasicOpen_ι_eq {X : Scheme.{u}} (f : A →+* Γ(X, ⊤))
    {t : A} {d : ℕ} (hd : t ∈ 𝒜 d) (hpos : 0 < d) :
    Proj.toBasicOpenOfGlobalSections 𝒜 f (rfl : f t = f t) hpos hd ≫
      (Proj.basicOpen 𝒜 t).ι =
    globalBasicOpenMap X (f t) ≫
      Spec.map (CommRingCat.ofHom (evaluatedAwayMap 𝒜 f t)) ≫
      Proj.awayι 𝒜 t hd hpos := by
  simp only [Proj.toBasicOpenOfGlobalSections, globalBasicOpenMap, evaluatedAwayMap,
    Scheme.isoOfEq_inv, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  rfl

end FlagVarieties.Foundations.ProjectiveChartCompatibility
