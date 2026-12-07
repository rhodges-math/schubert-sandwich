import SchubertSandwich.SchubertIntersections.PluckerPencilScheme
import SchubertSandwich.SchubertIntersections.PluckerPencilLocus
import SchubertSandwich.SchubertIntersections.ChartPointEvaluation

/-! # Evaluation of the common pencil's chart equations

The coefficient structure, inverse translations, and normalized flag frame
evaluate to their prescribed complex values. Thus the global regular equation
on a pivot chart evaluates to the common translated Plücker pencil.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

variable {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}

/-- Evaluation of a pencil chart equation uses the specified translations and adapted frame. -/
theorem pencilChartFunction_eval (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (pivot : Equiv.Perm (Fin n)) (t : R)
    (q : Spec (CommRingCat.of ℂ) ⟶ firstChartAmbient R pivot)
    (P : CoordinateFlag ℂ n) (hP : InBigCell pivot P)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hchart : q ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom))
    (h₂ : q ≫ pencilChartInverse₂ R pivot = GLScheme.point R n (glPointOfMatrix R A hA))
    (h₃ : q ≫ pencilChartInverse₃ R pivot = GLScheme.point R n (glPointOfMatrix R B hB))
    (hs : q ≫ (firstChartInclusion R pivot ≫ parameters R n ≫ pairToSpec R n) =
      Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) :
    pointEvaluation q (pencilChartFunction R a b cut pivot t) =
      pluckerPencil a b cut A B (algebraMap R ℂ t) (bigCellMatrix hP) := by
  have hframe : q ≫ pencilChartFrame R pivot =
      GLScheme.point R n (glPointOfMatrix R (bigCellMatrix hP)
        (isUnit_det_bigCellMatrix hP)) := by
    simp only [pencilChartFrame, ← Category.assoc, hchart]
    exact bigCellSection_point hP
  have hm : (regularMatrixOfMorphism (pencilChartFrame R pivot)).map (pointEvaluation q) =
      bigCellMatrix hP := by
    rw [map_regularMatrixOfMorphism_point, hframe, regularMatrixOfMorphism_glPoint,
      genericMatrix_map_glPointOfMatrix]
  have h₂m : (regularMatrixOfMorphism (pencilChartInverse₂ R pivot)).map (pointEvaluation q) =
      A := by
    rw [map_regularMatrixOfMorphism_point, h₂, regularMatrixOfMorphism_glPoint,
      genericMatrix_map_glPointOfMatrix]
  have h₃m : (regularMatrixOfMorphism (pencilChartInverse₃ R pivot)).map (pointEvaluation q) =
      B := by
    rw [map_regularMatrixOfMorphism_point, h₃, regularMatrixOfMorphism_glPoint,
      genericMatrix_map_glPointOfMatrix]
  have ht : pointEvaluation q (pencilChartScalar R pivot t) = algebraMap R ℂ t := by
    exact congrArg (fun f : R →+* ℂ => f t)
      (pointEvaluation_scalar_map q _ (algebraMap R ℂ) hs)
  rw [pencilChartFunction, map_pluckerPencil, hm, h₂m, h₃m, ht]

private theorem pencil_point_mem_basicOpen {X : Scheme} (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (f : Γ(X, ⊤)) :
    q (IsLocalRing.closedPoint ℂ) ∈ X.basicOpen f ↔ pointEvaluation q f ≠ 0 := by
  constructor
  · intro hopen hzero
    have hz := (point_mem_zeroLocus_singleton q f).mpr hzero
    rw [Scheme.zeroLocus_singleton] at hz
    exact hz hopen
  · intro hn
    by_contra hnot
    apply hn
    apply (point_mem_zeroLocus_singleton q f).mp
    rw [Scheme.zeroLocus_singleton]
    exact hnot

private theorem pencilChart_eval_of_lift
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R)
    (q : Spec (CommRingCat.of ℂ) ⟶ ambient R n) (P : CoordinateFlag ℂ n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hflag : q ≫ flagProjection R n = FlagScheme.ofRingFlag R P)
    (h₂ : q ≫ matrix₂ R n ≫ (GrpObj.inv (X := GLOver R n)).left =
      GLScheme.point R n (glPointOfMatrix R A hA))
    (h₃ : q ≫ matrix₃ R n ≫ (GrpObj.inv (X := GLOver R n)).left =
      GLScheme.point R n (glPointOfMatrix R B hB))
    (hs : q ≫ parameters R n ≫ pairToSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R ℂ)))
    (pivot : Equiv.Perm (Fin n))
    (r : Spec (CommRingCat.of ℂ) ⟶ firstChartAmbient R pivot)
    (hr : r ≫ firstChartInclusion R pivot = q) :
    ∃ hP : InBigCell pivot P,
      pointEvaluation r (pencilChartFunction R a b cut pivot t) =
        pluckerPencil a b cut A B (algebraMap R ℂ t) (bigCellMatrix hP) := by
  have hfac : (r ≫ pullback.snd _ _) ≫ bigCellChart R pivot = FlagScheme.ofRingFlag R P := by
    calc
      _ = (r ≫ firstChartInclusion R pivot) ≫ flagProjection R n := by
        simp only [firstChartInclusion, Category.assoc]
        rw [pullback.condition]
      _ = _ := by rw [hr, hflag]
  have hP : InBigCell pivot P := inBigCell_of_factors pivot P (r ≫ pullback.snd _ _) hfac
  have hchart : r ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom) := by
    apply (cancel_mono (bigCellChart R pivot)).mp
    exact hfac.trans (spec_bigCellPoint_bigCellChart hP).symm
  refine ⟨hP, pencilChartFunction_eval a b cut pivot t r P hP A B hA hB hchart ?_ ?_ ?_⟩
  · simpa only [pencilChartInverse₂, ← Category.assoc, hr] using h₂
  · simpa only [pencilChartInverse₃, ← Category.assoc, hr] using h₃
  · simpa only [← Category.assoc, hr] using hs

/-- The algebraic closed pencil locus has exactly the common pencil equation on complex points. -/
theorem pencilZeroLocus_point_iff
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R)
    (q : Spec (CommRingCat.of ℂ) ⟶ ambient R n) (P : CoordinateFlag ℂ n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hflag : q ≫ flagProjection R n = FlagScheme.ofRingFlag R P)
    (h₂ : q ≫ matrix₂ R n ≫ (GrpObj.inv (X := GLOver R n)).left =
      GLScheme.point R n (glPointOfMatrix R A hA))
    (h₃ : q ≫ matrix₃ R n ≫ (GrpObj.inv (X := GLOver R n)).left =
      GLScheme.point R n (glPointOfMatrix R B hB))
    (hs : q ≫ parameters R n ≫ pairToSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) :
    q (IsLocalRing.closedPoint ℂ) ∈ pencilZeroLocus R a b cut t ↔
      P ∈ pluckerPencilSet a b cut A B (algebraMap R ℂ t) := by
  constructor
  · intro hzero
    by_contra hnot
    obtain ⟨pivot, hP⟩ := SchubertIntersections.exists_inBigCell P
    let c : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme R pivot :=
      Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom)
    let r : Spec (CommRingCat.of ℂ) ⟶ firstChartAmbient R pivot :=
      pullback.lift q c (hflag.trans (spec_bigCellPoint_bigCellChart hP).symm)
    have hr : r ≫ firstChartInclusion R pivot = q := pullback.lift_fst _ _ _
    obtain ⟨hP', heval⟩ := pencilChart_eval_of_lift a b cut t q P A B hA hB
      hflag h₂ h₃ hs pivot r hr
    have hn : pluckerPencil a b cut A B (algebraMap R ℂ t) (bigCellMatrix hP') ≠ 0 := by
      intro hz
      exact hnot ⟨bigCellMatrix hP', isUnit_det_bigCellMatrix hP', matrixFlag_bigCellMatrix hP', hz⟩
    have hbasic : r (IsLocalRing.closedPoint ℂ) ∈
        (firstChartAmbient R pivot).basicOpen (pencilChartFunction R a b cut pivot t) := by
      apply (pencil_point_mem_basicOpen r _).mpr
      rw [heval]
      exact hn
    apply hzero
    exact Set.mem_iUnion.mpr ⟨pivot, r (IsLocalRing.closedPoint ℂ), hbasic,
      congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ ambient R n => f (IsLocalRing.closedPoint ℂ)) hr⟩
  · intro hPencil hnonzero
    obtain ⟨pivot, x, hx, hxq⟩ := Set.mem_iUnion.mp hnonzero
    have hrange : q (IsLocalRing.closedPoint ℂ) ∈ Set.range (firstChartInclusion R pivot) :=
      ⟨x, hxq⟩
    obtain ⟨r, hr⟩ := (exists_factor_iff_mem (firstChartInclusion R pivot) q
      (IsLocalRing.closedPoint ℂ)).mpr hrange
    obtain ⟨hP, heval⟩ := pencilChart_eval_of_lift a b cut t q P A B hA hB
      hflag h₂ h₃ hs pivot r hr
    have hpoint : r (IsLocalRing.closedPoint ℂ) = x := by
      apply (firstChartInclusion R pivot).isOpenEmbedding.injective
      exact (congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ ambient R n =>
        f (IsLocalRing.closedPoint ℂ)) hr).trans hxq.symm
    have hn : pointEvaluation r (pencilChartFunction R a b cut pivot t) ≠ 0 :=
      (pencil_point_mem_basicOpen r _).mp (hpoint.symm ▸ hx)
    have hz : pluckerPencil a b cut A B (algebraMap R ℂ t) (bigCellMatrix hP) = 0 := by
      apply (matrixFlag_mem_pluckerPencilSet_iff a b cut A B (bigCellMatrix hP)
        (algebraMap R ℂ t) (isUnit_det_bigCellMatrix hP)).mp
      rw [matrixFlag_bigCellMatrix]
      exact hPencil
    exact hn (heval.trans hz)

end SchubertIntersections.AlgebraicIncidence
