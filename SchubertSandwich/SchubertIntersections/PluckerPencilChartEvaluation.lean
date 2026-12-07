import SchubertSandwich.SchubertIntersections.PluckerPencilPoint
import SchubertSandwich.SchubertIntersections.PluckerPivotOrder

/-! # Chart evaluations at a complex point of the pencil -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts Schubert.FinPermutation

/-- A Schubert flag in its own pivot chart lies in its affine cell. -/
theorem schubertFlag_inBigCell_mem_cell {n : ℕ} (u : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertSet u) (hbig : InBigCell u P) :
    P ∈ Set.range (cellFlag (R := ℂ) u) := by
  obtain ⟨v, x, hv, rfl⟩ := exists_cellFlag_eq_of_mem_schubertSet u hP
  have huv := bruhatLE_of_cellFlag_inBigCell u v x hbig
  have he := eq_of_strongBruhatLE_of_length_eq hv
    ((length_le_of_strongBruhatLE hv).antisymm (length_le_of_strongBruhatLE huv))
  subst v
  exact ⟨x, rfl⟩

private theorem map_chartFrame_of_factor {R : Type} [CommRing R] [Algebra R ℂ]
    {X : Scheme} {n : ℕ} {v : Equiv.Perm (Fin n)} {P : CoordinateFlag ℂ n}
    (r : Spec (CommRingCat.of ℂ) ⟶ X) (f : X ⟶ bigCellChartScheme R v)
    (hf : (r ≫ f) ≫ bigCellChart R v = FlagScheme.ofRingFlag R P) :
    ∃ hP : InBigCell v P,
      (regularMatrixOfMorphism (f ≫ bigCellSection R v)).map (pointEvaluation r) =
        bigCellMatrix hP := by
  have hP := inBigCell_of_factors v P (r ≫ f) hf
  have hr : r ≫ f = Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom) :=
    (cancel_mono (bigCellChart R v)).mp (hf.trans (spec_bigCellPoint_bigCellChart hP).symm)
  exact ⟨hP, (pointEvaluation_regularMatrix_comp r _ _ hr _).trans
    (pointEvaluation_regularMatrix_section hP)⟩

/-- A simultaneous chart lift recovers the adapted frames of the three analytic flags. -/
theorem pencilChartPoint_frames {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (r : Spec (CommRingCat.of ℂ) ⟶ chartAmbient (Polynomial ℂ) u v w)
    (hr : r ≫ chartInclusion (Polynomial ℂ) u v w = pencilAmbientPoint t P gh) :
    ∃ (h₁ : InBigCell u P) (h₂ : InBigCell v (inverseTranslateSecond n (P, gh)))
      (h₃ : InBigCell w (inverseTranslateThird n (P, gh))),
      (regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u v w)).map (pointEvaluation r) =
        bigCellMatrix h₁ ∧
      (regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u v w)).map (pointEvaluation r) =
        bigCellMatrix h₂ ∧
      (regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u v w)).map (pointEvaluation r) =
        bigCellMatrix h₃ := by
  let R := Polynomial ℂ
  let : Algebra R ℂ := (Polynomial.evalRingHom t).toAlgebra
  have h₁ : (r ≫ chartFlag₁ R u v w) ≫ bigCellChart R u = FlagScheme.ofRingFlag R P := by
    rw [Category.assoc, chartFlag₁_bigCellChart, ← Category.assoc, hr, pencilAmbientPoint_flag]
    rfl
  have h₂ : (r ≫ chartFlag₂ R u v w) ≫ bigCellChart R v =
      FlagScheme.ofRingFlag R (inverseTranslateSecond n (P, gh)) := by
    rw [Category.assoc, chartFlag₂_bigCellChart, ← Category.assoc, hr,
      pencilAmbientPoint_translated₂]
    rfl
  have h₃ : (r ≫ chartFlag₃ R u v w) ≫ bigCellChart R w =
      FlagScheme.ofRingFlag R (inverseTranslateThird n (P, gh)) := by
    rw [Category.assoc, chartFlag₃_bigCellChart, ← Category.assoc, hr,
      pencilAmbientPoint_translated₃]
    rfl
  obtain ⟨hP₁, hM₁⟩ := map_chartFrame_of_factor r _ h₁
  obtain ⟨hP₂, hM₂⟩ := map_chartFrame_of_factor r _ h₂
  obtain ⟨hP₃, hM₃⟩ := map_chartFrame_of_factor r _ h₃
  exact ⟨hP₁, hP₂, hP₃, hM₁, hM₂, hM₃⟩

/-- A simultaneous chart lift recovers the two translating matrices and the scalar evaluation. -/
theorem pencilChartPoint_parameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (r : Spec (CommRingCat.of ℂ) ⟶ chartAmbient (Polynomial ℂ) u v w)
    (hr : r ≫ chartInclusion (Polynomial ℂ) u v w = pencilAmbientPoint t P gh) :
    let e := pointEvaluation r
    (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u v w ≫ matrix₂ (Polynomial ℂ) n)).map e = gh.1.val ∧
    (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u v w ≫ matrix₃ (Polynomial ℂ) n)).map e = gh.2.val ∧
    e.comp (chartScalarMap (R := Polynomial ℂ) u v w) = Polynomial.evalRingHom t := by
  let R := Polynomial ℂ
  let : Algebra R ℂ := (Polynomial.evalRingHom t).toAlgebra
  have hpair : r ≫ chartInclusion R u v w ≫ parameters R n =
      pencilEvaluation t ≫ pencilParameterLine gh := by
    rw [← Category.assoc, hr, pencilAmbientPoint_pair]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_regularMatrixOfMorphism_point]
    have hmat : r ≫ (chartInclusion R u v w ≫ matrix₂ R n) = pencilMatrixPoint t gh.1 := by
      change (r ≫ chartInclusion R u v w ≫ parameters R n) ≫ pullback.fst _ _ = _
      rw [hpair, Category.assoc, pencilEvaluation_matrix₂]
    rw [hmat]
    change (regularMatrixOfMorphism (GLScheme.point R n (glPointOfMatrix R _ _))).map _ = _
    rw [regularMatrixOfMorphism_glPoint, genericMatrix_map_glPointOfMatrix]
  · rw [map_regularMatrixOfMorphism_point]
    have hmat : r ≫ (chartInclusion R u v w ≫ matrix₃ R n) = pencilMatrixPoint t gh.2 := by
      change (r ≫ chartInclusion R u v w ≫ parameters R n) ≫ pullback.snd _ _ = _
      rw [hpair, Category.assoc, pencilEvaluation_matrix₃]
    rw [hmat]
    change (regularMatrixOfMorphism (GLScheme.point R n (glPointOfMatrix R _ _))).map _ = _
    rw [regularMatrixOfMorphism_glPoint, genericMatrix_map_glPointOfMatrix]
  · apply pointEvaluation_scalar_map r _ (Polynomial.evalRingHom t)
    change r ≫ chartInclusion R u v w ≫ parameters R n ≫ pairToSpec R n = _
    rw [← Category.assoc, hr, pencilAmbientPoint_scalar]
    rfl

end SchubertIntersections.AlgebraicIncidence
