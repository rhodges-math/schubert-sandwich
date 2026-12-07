import SchubertSandwich.SchubertIntersections.ChartZeroClosure
import SchubertSandwich.SchubertIntersections.IncidenceJacobian

/-!
# The regular critical equation on the incidence charts

The existing adapted-frame morphisms provide regular cell coordinates. Their
relative products with the two parameter matrices provide the Borel entries.
Substitution into the proved polynomial Jacobian gives a global section, whose
closed zero-locus closure has a proper, Zariski-closed parameter image.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert

universe u

/-- The matrix of global regular functions classified by a morphism to the general linear group. -/
def regularMatrixOfMorphism {R : Type u} [CommRing R] {n : ℕ} {X : Scheme.{u}}
    (f : X ⟶ GLScheme R n) : Matrix (Fin n) (Fin n) Γ(X, ⊤) :=
  (genericMatrix R n).map (f.appTop.hom.comp (glCoordToGlobal R n))

/-- A regular matrix classified by the general linear group has unit determinant. -/
theorem isUnit_det_regularMatrixOfMorphism {R : Type u} [CommRing R] {n : ℕ} {X : Scheme.{u}}
    (f : X ⟶ GLScheme R n) : IsUnit (regularMatrixOfMorphism f).det :=
  isUnit_det_map_ringHom _ (TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix R n)

/-- Regular matrices pull back along compositions of scheme morphisms. -/
theorem regularMatrixOfMorphism_comp {R : Type u} [CommRing R] {n : ℕ}
    {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ GLScheme R n) :
    regularMatrixOfMorphism (g ≫ f) = (regularMatrixOfMorphism f).map g.appTop.hom := by
  ext i j
  change (g ≫ f).appTop (glCoordToGlobal R n (genericMatrix R n i j)) =
    g.appTop (f.appTop (glCoordToGlobal R n (genericMatrix R n i j)))
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Scalars as global functions on the simultaneous incidence charts. -/
def chartScalarMap {R : Type u} [CommRing R] {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    R →+* Γ(chartAmbient R u v w, ⊤) :=
  (chartInclusion R u v w ≫ parameters R n ≫ pairToSpec R n).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- Regular affine source coordinates extracted from the adapted chart frames. -/
def chartAffineCoordinates {R : Type u} [CommRing R] {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) : CellIncidenceIndex u v w → Γ(chartAmbient R u v w, ⊤) :=
  let M₁ := regularMatrixOfMorphism (chartFrame₁ R u v w)
  let M₂ := regularMatrixOfMorphism (chartFrame₂ R u v w)
  let M₃ := regularMatrixOfMorphism (chartFrame₃ R u v w)
  let G₂ := regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₂ R n)
  let G₃ := regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₃ R n)
  let B₂ := M₁⁻¹ * G₂ * M₂
  let B₃ := M₁⁻¹ * G₃ * M₃
  Sum.elim (fun p => M₁ (u p.val.2) p.val.1)
    (Sum.elim (fun p => M₂ (v p.val.2) p.val.1)
      (Sum.elim (fun p => M₃ (w p.val.2) p.val.1)
        (Sum.elim (fun p => B₂ p.val.1 p.val.2) (fun p => B₃ p.val.1 p.val.2))))

/-- The polynomial Jacobian evaluated in the regular affine coordinates of the pivot charts. -/
def chartJacobianFunction {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Γ(chartAmbient ℂ u v w, ⊤) :=
  MvPolynomial.eval₂ (chartScalarMap u v w) (chartAffineCoordinates u v w)
    (incidenceJacobianPolynomial u v w hbalanced)

/-- The ambient closed critical-locus closure for three Schubert varieties. -/
def criticalClosureIdeal {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    (ambient ℂ n).IdealSheafData :=
  chartZeroClosureIdeal (schubertVariety ℂ n u) (schubertVariety ℂ n v)
    (schubertVariety ℂ n w) u v w (chartJacobianFunction u v w hbalanced)

/-- The proper parameter image of the critical-locus closure. -/
def criticalParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (pairScheme ℂ n) :=
  Set.range (chartZeroProjection (schubertVariety ℂ n u) (schubertVariety ℂ n v)
    (schubertVariety ℂ n w) u v w (chartJacobianFunction u v w hbalanced))

/-- The critical parameter image is Zariski closed. -/
theorem isClosed_criticalParameterLocus {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsClosed (criticalParameterLocus u v w hbalanced) :=
  isClosed_range_chartZeroProjection _ _ _ u v w _

end SchubertIntersections.AlgebraicIncidence
