import SchubertSandwich.SchubertIntersections.PluckerBoundaryEvaluation
import SchubertSandwich.SchubertIntersections.PluckerBoundaryJacobian
import SchubertSandwich.SchubertIntersections.PluckerPencilLineEvaluation
import SchubertSandwich.SchubertIntersections.CellChartPoint

/-! # Regularity of complex endpoint points in the polynomial-base chart

A regular balanced cell point lifts to a transverse chart whose determinant
section is nonzero. Its image therefore lies in the pencil's regular region.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

private local instance zeroPencilAlgebra : Algebra (Polynomial ℂ) ℂ :=
  (Polynomial.evalRingHom (0 : ℂ)).toAlgebra

/-- A simultaneous chart lift of a regular balanced endpoint lies in the pencil regular region. -/
theorem boundaryChartPoint_regular {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p r : Fin n) (hs : MonkStep cut y (p, r))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (hdim : length u + length (y * Equiv.swap p r) + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (c : CellIncidenceCoordinates u y w)
    (hdet : MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
      (incidenceJacobianPolynomial u y w hb) ≠ 0)
    (q : Spec (CommRingCat.of ℂ) ⟶ chartAmbient (Polynomial ℂ) u y w)
    (hq : q ≫ chartInclusion (Polynomial ℂ) u y w =
      pencilAmbientPoint 0 (cellFlag u c.first) (cellIncidenceParameters c))
    (h₁ : q ≫ chartFlag₁ (Polynomial ℂ) u y w =
      Spec.map (CommRingCat.ofHom
        (bigCellPoint (Polynomial ℂ) (cellFlag_inBigCell u c.first)).toRingHom))
    (h₂ : q ≫ chartFlag₂ (Polynomial ℂ) u y w =
      Spec.map (CommRingCat.ofHom
        (bigCellPoint (Polynomial ℂ) (cellFlag_inBigCell y c.second)).toRingHom))
    (h₃ : q ≫ chartFlag₃ (Polynomial ℂ) u y w =
      Spec.map (CommRingCat.ofHom
        (bigCellPoint (Polynomial ℂ) (cellFlag_inBigCell w c.third)).toRingHom)) :
    pencilAmbientPoint 0 (cellFlag u c.first) (cellIncidenceParameters c)
      (IsLocalRing.closedPoint ℂ) ∈ pencilRegularRegion u (y * Equiv.swap p r) w cut hdim := by
  let e := pointEvaluation q
  have hM₁ : (regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u y w)).map e =
      cellMatrix u c.first := by
    exact (pointEvaluation_regularMatrix_comp q _ _ h₁ _).trans
      ((pointEvaluation_regularMatrix_section (R := Polynomial ℂ)
        (cellFlag_inBigCell u c.first)).trans (bigCellMatrix_cellFlag u c.first))
  have hM₂ : (regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u y w)).map e =
      cellMatrix y c.second := by
    exact (pointEvaluation_regularMatrix_comp q _ _ h₂ _).trans
      ((pointEvaluation_regularMatrix_section (R := Polynomial ℂ)
        (cellFlag_inBigCell y c.second)).trans (bigCellMatrix_cellFlag y c.second))
  have hM₃ : (regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u y w)).map e =
      cellMatrix w c.third := by
    exact (pointEvaluation_regularMatrix_comp q _ _ h₃ _).trans
      ((pointEvaluation_regularMatrix_section (R := Polynomial ℂ)
        (cellFlag_inBigCell w c.third)).trans (bigCellMatrix_cellFlag w c.third))
  have hpair : q ≫ chartInclusion (Polynomial ℂ) u y w ≫ parameters (Polynomial ℂ) n =
      pencilEvaluation 0 ≫ pencilParameterLine (cellIncidenceParameters c) := by
    rw [← Category.assoc, hq, pencilAmbientPoint_pair]
  have hG₂ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₂ (Polynomial ℂ) n)).map e =
        (cellIncidenceParameters c).1.val := by
    rw [map_regularMatrixOfMorphism_point]
    have ht : q ≫ (chartInclusion (Polynomial ℂ) u y w ≫ matrix₂ (Polynomial ℂ) n) =
        pencilMatrixPoint 0 (cellIncidenceParameters c).1 := by
      change (q ≫ chartInclusion (Polynomial ℂ) u y w ≫ parameters (Polynomial ℂ) n) ≫
        CategoryTheory.Limits.pullback.fst _ _ = _
      rw [hpair, Category.assoc, pencilEvaluation_matrix₂]
    rw [ht]
    change (regularMatrixOfMorphism (GLScheme.point (Polynomial ℂ) n
      (glPointOfMatrix (Polynomial ℂ) _ _))).map _ = _
    rw [regularMatrixOfMorphism_glPoint, genericMatrix_map_glPointOfMatrix]
  have hG₃ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₃ (Polynomial ℂ) n)).map e =
        (cellIncidenceParameters c).2.val := by
    rw [map_regularMatrixOfMorphism_point]
    have ht : q ≫ (chartInclusion (Polynomial ℂ) u y w ≫ matrix₃ (Polynomial ℂ) n) =
        pencilMatrixPoint 0 (cellIncidenceParameters c).2 := by
      change (q ≫ chartInclusion (Polynomial ℂ) u y w ≫ parameters (Polynomial ℂ) n) ≫
        CategoryTheory.Limits.pullback.snd _ _ = _
      rw [hpair, Category.assoc, pencilEvaluation_matrix₃]
    rw [ht]
    change (regularMatrixOfMorphism (GLScheme.point (Polynomial ℂ) n
      (glPointOfMatrix (Polynomial ℂ) _ _))).map _ = _
    rw [regularMatrixOfMorphism_glPoint, genericMatrix_map_glPointOfMatrix]
  have hscalar : e.comp (chartScalarMap (R := Polynomial ℂ) u y w) =
      Polynomial.evalRingHom (0 : ℂ) := by
    apply pointEvaluation_scalar_map q _ (Polynomial.evalRingHom (0 : ℂ))
    change q ≫ chartInclusion (Polynomial ℂ) u y w ≫ parameters (Polynomial ℂ) n ≫
      pairToSpec (Polynomial ℂ) n = _
    rw [← Category.assoc, hq, pencilAmbientPoint_scalar]
    rfl
  have hcoeff : e.comp ((chartScalarMap (R := Polynomial ℂ) u y w).comp Polynomial.C) =
      RingHom.id ℂ := by
    rw [← RingHom.comp_assoc, hscalar]
    ext z
    exact Polynomial.eval_C
  have ht : e (chartScalarMap (R := Polynomial ℂ) u y w Polynomial.X) = 0 := by
    simpa using congrArg (fun k : Polynomial ℂ →+* ℂ => k Polynomial.X) hscalar
  have hcoords := map_boundarySourceCoordinates e c p r hs.values_lt 0
    hM₁ hM₂ hM₃ hG₂ hG₃ ht
  have hsection : e (boundaryJacobianSection u y w (y * Equiv.swap p r) w cut p r hb) ≠ 0 := by
    rw [map_boundaryJacobianSection u y w (y * Equiv.swap p r) w cut p r hb e _
      hcoeff hcoords]
    exact boundaryPencilJacobian_regular u y w cut p r hs hb c hdet
  apply pencilBoundaryRegularRegion_subset u y w (y * Equiv.swap p r) cut p r hdim hs rfl hb
  refine ⟨q (IsLocalRing.closedPoint ℂ), ?_, ?_⟩
  · have hnot : q (IsLocalRing.closedPoint ℂ) ∉
        (chartAmbient (Polynomial ℂ) u y w).zeroLocus
          {boundaryJacobianSection u y w (y * Equiv.swap p r) w cut p r hb} := by
      rw [point_mem_zeroLocus_singleton]
      exact hsection
    simpa only [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] using hnot
  · exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ ambient (Polynomial ℂ) n =>
      f (IsLocalRing.closedPoint ℂ)) hq

end SchubertIntersections.AlgebraicIncidence
