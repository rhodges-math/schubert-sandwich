import SchubertSandwich.SchubertIntersections.GeneralLinearPointNaturality
import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates

/-!
# Universal invertible matrix pairs in entry coordinates

Localizing the affine entry polynomial ring at the product determinant makes
both generic matrices invertible. Evaluation at an invertible pair
commutes with its classifying morphism into the matrix-pair parameter scheme.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- The affine entry polynomial ring localized where both matrices are invertible. -/
abbrev AmbientPairRing (n : ℕ) := Localization.Away (matrixPairDeterminantPolynomial n)

/-- The two generic matrices over the determinant-localized entry ring. -/
def localizedAmbientPair (n : ℕ) :
    Matrix (Fin n) (Fin n) (AmbientPairRing n) ×
      Matrix (Fin n) (Fin n) (AmbientPairRing n) :=
  let M := matrixPairFromEntries
    (MvPolynomial.X : MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ)
  (M.1.map (algebraMap _ (AmbientPairRing n)), M.2.map (algebraMap _ (AmbientPairRing n)))

/-- Both generic determinants are units on the determinant-localized entry chart. -/
theorem isUnit_det_localizedAmbientPair (n : ℕ) :
    IsUnit (localizedAmbientPair n).1.det ∧ IsUnit (localizedAmbientPair n).2.det := by
  let M := matrixPairFromEntries
    (MvPolynomial.X : MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ)
  let f := algebraMap (MvPolynomial (MatrixPairIndex n) ℂ) (AmbientPairRing n)
  have h₁ : (localizedAmbientPair n).1.det = f M.1.det := (RingHom.map_det f _).symm
  have h₂ : (localizedAmbientPair n).2.det = f M.2.det := (RingHom.map_det f _).symm
  apply IsUnit.mul_iff.mp
  rw [h₁, h₂, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (matrixPairDeterminantPolynomial n)

/-- Evaluation of localized entry polynomials at an invertible matrix pair. -/
def ambientPairEvaluation {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    AmbientPairRing n →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (matrixPairDeterminantPolynomial n)
    (f := MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)))
    (isUnit_iff_ne_zero.mpr (matrixPairDeterminantPolynomial.aeval_ne_zero gh))

/-- Localized evaluation agrees with ordinary polynomial evaluation. -/
theorem ambientPairEvaluation_algebraMap {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p : MvPolynomial (MatrixPairIndex n) ℂ) :
    ambientPairEvaluation gh (algebraMap _ (AmbientPairRing n) p) =
      MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p := by
  simp only [ambientPairEvaluation, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

/-- Evaluation of the two localized generic matrices returns the pair. -/
theorem map_localizedAmbientPair_eval {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ((localizedAmbientPair n).1.map (ambientPairEvaluation gh).toRingHom,
      (localizedAmbientPair n).2.map (ambientPairEvaluation gh).toRingHom) =
      (gh.1.val, gh.2.val) := by
  apply Prod.ext
  · ext i j
    exact (ambientPairEvaluation_algebraMap gh (MvPolynomial.X (.inl (i, j)))).trans
      (MvPolynomial.aeval_X (matrixPairEntries (gh.1.val, gh.2.val)) (.inl (i, j)))
  · ext i j
    exact (ambientPairEvaluation_algebraMap gh (MvPolynomial.X (.inr (i, j)))).trans
      (MvPolynomial.aeval_X (matrixPairEntries (gh.1.val, gh.2.val)) (.inr (i, j)))

/-- The universal localized pair classifies a point of the pair parameter scheme. -/
def ambientPairSchemeMap (n : ℕ) :
    Spec (CommRingCat.of (AmbientPairRing n)) ⟶ pairScheme ℂ n :=
  pullback.lift
    (GLScheme.point ℂ n (glPointOfMatrix ℂ (localizedAmbientPair n).1
      (isUnit_det_localizedAmbientPair n).1))
    (GLScheme.point ℂ n (glPointOfMatrix ℂ (localizedAmbientPair n).2
      (isUnit_det_localizedAmbientPair n).2))
    (by simp only [GLScheme.point, generalLinearGroupPoint_toSpec])

/-- The rational point of the localized entry chart associated with an pair. -/
def ambientPairPoint {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (AmbientPairRing n)) :=
  Spec.map (CommRingCat.ofHom (ambientPairEvaluation gh).toRingHom)

/-- The first general-linear coordinate map commutes with localized entry evaluation. -/
theorem ambientEvaluation_comp_glPoint₁ {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (ambientPairEvaluation gh).comp
      (glPointOfMatrix ℂ (localizedAmbientPair n).1
        (isUnit_det_localizedAmbientPair n).1) =
      glPointOfMatrix ℂ gh.1.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.1.isUnit) := by
  apply genericMatrix_algHom_ext
  calc
    _ = ((genericMatrix ℂ n).map (glPointOfMatrix ℂ (localizedAmbientPair n).1
        (isUnit_det_localizedAmbientPair n).1)).map (ambientPairEvaluation gh) := by
      rw [Matrix.map_map]
      rfl
    _ = (localizedAmbientPair n).1.map (ambientPairEvaluation gh) := by
      rw [genericMatrix_map_glPointOfMatrix]
    _ = gh.1.val := congrArg Prod.fst (map_localizedAmbientPair_eval gh)
    _ = _ := (genericMatrix_map_glPointOfMatrix ℂ _ _).symm

/-- The second general-linear coordinate map commutes with localized entry evaluation. -/
theorem ambientEvaluation_comp_glPoint₂ {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (ambientPairEvaluation gh).comp
      (glPointOfMatrix ℂ (localizedAmbientPair n).2
        (isUnit_det_localizedAmbientPair n).2) =
      glPointOfMatrix ℂ gh.2.val ((Matrix.isUnit_iff_isUnit_det _).mp gh.2.isUnit) := by
  apply genericMatrix_algHom_ext
  calc
    _ = ((genericMatrix ℂ n).map (glPointOfMatrix ℂ (localizedAmbientPair n).2
        (isUnit_det_localizedAmbientPair n).2)).map (ambientPairEvaluation gh) := by
      rw [Matrix.map_map]
      rfl
    _ = (localizedAmbientPair n).2.map (ambientPairEvaluation gh) := by
      rw [genericMatrix_map_glPointOfMatrix]
    _ = gh.2.val := congrArg Prod.snd (map_localizedAmbientPair_eval gh)
    _ = _ := (genericMatrix_map_glPointOfMatrix ℂ _ _).symm

/-- The localized universal family evaluates to the same matrix-pair scheme point. -/
theorem ambientPairPoint_schemeMap {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPairPoint gh ≫ ambientPairSchemeMap n = pairPoint (R := ℂ) gh.1 gh.2 := by
  apply pullback.hom_ext
  · simp only [Category.assoc, ambientPairSchemeMap, pullback.lift_fst,
      pairPoint, ambientPairPoint]
    rw [specMap_comp_glSchemePoint, ambientEvaluation_comp_glPoint₁]
  · simp only [Category.assoc, ambientPairSchemeMap, pullback.lift_snd,
      pairPoint, ambientPairPoint]
    rw [specMap_comp_glSchemePoint, ambientEvaluation_comp_glPoint₂]

/-- Ideal vanishing at a localized matrix-pair point is ordinary zero evaluation. -/
theorem ambientPairPoint_mem_zeroLocus_iff {n : ℕ} (I : Ideal (AmbientPairRing n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPairPoint gh (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.zeroLocus I ↔
      ∀ r ∈ I, ambientPairEvaluation gh r = 0 := by
  change ((I : Set (AmbientPairRing n)) ⊆
    (PrimeSpectrum.comap (ambientPairEvaluation gh).toRingHom
      (IsLocalRing.closedPoint ℂ)).asIdeal) ↔ _
  have hpoint : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hpoint]
  rfl

end SchubertIntersections.AlgebraicIncidence
