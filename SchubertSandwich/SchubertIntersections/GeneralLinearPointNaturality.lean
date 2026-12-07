import SchubertSandwich.SchubertIntersections.IncidencePoints

/-! # Naturality of general-linear scheme points

Changing coefficient algebras carries the scheme point determined by a general-linear coordinate
map to the point determined by the composite algebra map.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- General-linear points commute with scalar-algebra evaluations. -/
theorem specMap_comp_glSchemePoint {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] {n : ℕ} (φ : A →ₐ[ℂ] B) (k : GLCoord ℂ n →ₐ[ℂ] A) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ GLScheme.point ℂ n k =
      GLScheme.point ℂ n (φ.comp k) := by
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        (TauCeti.GeneralLinear.groupSchemeSpecIso ℂ n).inv) =
    Spec.map (CommRingCat.ofHom (φ.comp k).toRingHom) ≫
      (TauCeti.GeneralLinear.groupSchemeSpecIso ℂ n).inv
  rw [← Category.assoc, ← Spec.map_comp]
  rfl


end SchubertIntersections.AlgebraicIncidence
