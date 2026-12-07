import SchubertSandwich.FlagVarieties.Foundations.Schemes.ProjectiveLineGluingData

/-!
# Gluing ordered-pair morphisms on a source open cover

Local ordered pairs define a unique morphism to the projective-line scheme.
Their common-unit relations imply equality of the morphisms on overlaps.
-/

noncomputable section

namespace FlagVarieties.Foundations.ProjectiveLine.OpenPairData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {ι : Type v}
  {U : ι → X.Opens} (D : OpenPairData U) (φ : R →+* Γ(X, ⊤))
  (hU : IsOpenCover U)
/-- Descent compatibility on the categorical pullback of two covering inclusions. -/
theorem localMap_pullback (i j : ι) :
    pullback.fst (U i).ι (U j).ι ≫ D.localMap φ i =
      pullback.snd (U i).ι (U j).ι ≫ D.localMap φ j := by
  rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom]
  simpa only [IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc] using D.localMap_overlap φ i j

/-- The scheme morphism obtained by descent of the locally coprime ordered pairs. -/
def glue : X ⟶ scheme R :=
  (X.openCoverOfIsOpenCover U hU).glueMorphisms (D.localMap φ) (D.localMap_pullback φ)

/-- Restriction to each covering open recovers its ordered-pair morphism. -/
@[reassoc] theorem restrict_glue (i : ι) :
    (U i).ι ≫ D.glue φ hU =
      fromPair (coefficientsOn φ (U i)) (D.delta i) (D.epsilon i) (D.coprime i) :=
  (X.openCoverOfIsOpenCover U hU).ι_glueMorphisms (D.localMap φ)
    (D.localMap_pullback φ) i


/-- Descent preserves the structural morphism associated with the single coefficient hom. -/
@[reassoc] theorem glue_toSpec :
    D.glue φ hU ≫ toSpec R = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  apply (X.openCoverOfIsOpenCover U hU).hom_ext
  intro i
  change ι at i
  change (U i).ι ≫ D.glue φ hU ≫ toSpec R =
    (U i).ι ≫ X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  rw [D.restrict_glue_assoc, fromPair_toSpec, ← Category.assoc,
    Scheme.toSpecΓ_naturality]
  simp only [coefficientsOn, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rfl

end FlagVarieties.Foundations.ProjectiveLine.OpenPairData
