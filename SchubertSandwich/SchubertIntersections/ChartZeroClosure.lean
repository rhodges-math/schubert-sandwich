import SchubertSandwich.SchubertIntersections.IncidenceCharts

/-!
# Closing a regular zero locus in proper incidence

A regular zero locus on the simultaneous pivot charts is closed there. Its
Zariski closure inside ambient incidence remains in the given closed flag
incidence and acquires no further points inside the chart image. Projection
of this closure is proper and has a closed parameter image.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A regular zero locus intersected with the pulled-back closed incidence. -/
def chartZeroIncidence (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    TopologicalSpace.Closeds (chartAmbient R u v w) :=
  ⟨(chartAmbient R u v w).zeroLocus {f} ∩
    (chartInclusion R u v w) ⁻¹' (incidenceIdeal I₁ I₂ I₃).support,
      ((chartAmbient R u v w).zeroLocus_isClosed {f}).inter
        ((incidenceIdeal I₁ I₂ I₃).support.isClosed.preimage
          (chartInclusion R u v w).continuous)⟩

/-- The ambient Zariski closure of a regular zero locus in the incidence charts. -/
def chartZeroClosure (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    TopologicalSpace.Closeds (ambient R n) :=
  .closure ((chartInclusion R u v w) '' (chartZeroIncidence I₁ I₂ I₃ u v w f))

/-- Closing the chart zero locus preserves its closed incidence conditions. -/
theorem chartZeroClosure_subset_incidence (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    (chartZeroClosure I₁ I₂ I₃ u v w f : Set (ambient R n)) ⊆
      (incidenceIdeal I₁ I₂ I₃).support := by
  apply closure_minimal _ (incidenceIdeal I₁ I₂ I₃).support.isClosed
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- No new zero-locus points are introduced inside the simultaneous chart image. -/
theorem preimage_chartZeroClosure (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    (chartInclusion R u v w) ⁻¹'
      (chartZeroClosure I₁ I₂ I₃ u v w f : Set (ambient R n)) =
        (chartZeroIncidence I₁ I₂ I₃ u v w f : Set (chartAmbient R u v w)) := by
  have hj := (chartInclusion R u v w).isOpenEmbedding.isEmbedding
  exact (hj.closure_eq_preimage_closure_image _).symm.trans
      (chartZeroIncidence I₁ I₂ I₃ u v w f).isClosed.closure_eq

/-- The reduced closed subscheme of the ambient closure of the chart zero locus. -/
def chartZeroClosureIdeal (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    (ambient R n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (chartZeroClosure I₁ I₂ I₃ u v w f)

/-- Projection of the ambient closed zero-locus closure to the parameter scheme. -/
def chartZeroProjection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    (chartZeroClosureIdeal I₁ I₂ I₃ u v w f).subscheme ⟶ pairScheme R n :=
  (chartZeroClosureIdeal I₁ I₂ I₃ u v w f).subschemeι ≫ parameters R n

/-- The projection of the closed chart zero-locus closure is proper. -/
instance isProper_chartZeroProjection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    IsProper (chartZeroProjection I₁ I₂ I₃ u v w f) := by
  unfold chartZeroProjection parameters
  infer_instance

/-- The projected regular zero-locus closure is Zariski closed. -/
theorem isClosed_range_chartZeroProjection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (u v w : Equiv.Perm (Fin n)) (f : Γ(chartAmbient R u v w, ⊤)) :
    IsClosed (Set.range (chartZeroProjection I₁ I₂ I₃ u v w f)) :=
  (chartZeroProjection I₁ I₂ I₃ u v w f).isClosedMap.isClosed_range

end SchubertIntersections.AlgebraicIncidence
