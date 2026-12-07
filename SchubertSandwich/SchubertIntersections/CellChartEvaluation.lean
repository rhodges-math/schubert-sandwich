import SchubertSandwich.SchubertIntersections.CellChartPoint

/-!
# Regular incidence frames at their cell points

At a simultaneous cell-chart point, the three regular adapted frames evaluate
to the normalized cell representatives, and the two regular parameter matrices
evaluate to the given translating matrices. Constant sections retain their
specified complex values.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties

/-- Constant functions on incidence charts evaluate to their original complex scalars. -/
theorem pointEvaluation_cellChartPoint_scalar {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (pointEvaluation (cellChartPoint c)).comp (chartScalarMap u v w) = RingHom.id ℂ := by
  apply pointEvaluation_scalar
  rw [← Category.assoc, cellChartPoint_chartInclusion,
    ambientPoint_parameters_assoc, pairPoint_toSpec]

/-- The first regular adapted frame evaluates to the first normalized cell matrix. -/
theorem pointEvaluation_chartFrame₁ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (regularMatrixOfMorphism (chartFrame₁ ℂ u v w)).map
      (pointEvaluation (cellChartPoint c)) = cellMatrix u c.first := by
  calc
    _ = (regularMatrixOfMorphism (bigCellSection ℂ u)).map (pointEvaluation
        (Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell u c.first)).toRingHom))) :=
      pointEvaluation_regularMatrix_comp _ _ _ (cellChartPoint_chartFlag₁ c) _
    _ = _ := (pointEvaluation_regularMatrix_section
      (cellFlag_inBigCell u c.first)).trans (bigCellMatrix_cellFlag u c.first)

/-- The second regular adapted frame evaluates to the second normalized cell matrix. -/
theorem pointEvaluation_chartFrame₂ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (regularMatrixOfMorphism (chartFrame₂ ℂ u v w)).map
      (pointEvaluation (cellChartPoint c)) = cellMatrix v c.second := by
  calc
    _ = (regularMatrixOfMorphism (bigCellSection ℂ v)).map (pointEvaluation
        (Spec.map (CommRingCat.ofHom
          (bigCellPoint ℂ (cellFlag_inBigCell v c.second)).toRingHom))) :=
      pointEvaluation_regularMatrix_comp _ _ _ (cellChartPoint_chartFlag₂ c) _
    _ = _ := (pointEvaluation_regularMatrix_section
      (cellFlag_inBigCell v c.second)).trans (bigCellMatrix_cellFlag v c.second)

/-- The third regular adapted frame evaluates to the third normalized cell matrix. -/
theorem pointEvaluation_chartFrame₃ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (regularMatrixOfMorphism (chartFrame₃ ℂ u v w)).map
      (pointEvaluation (cellChartPoint c)) = cellMatrix w c.third := by
  calc
    _ = (regularMatrixOfMorphism (bigCellSection ℂ w)).map (pointEvaluation
        (Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell w c.third)).toRingHom))) :=
      pointEvaluation_regularMatrix_comp _ _ _ (cellChartPoint_chartFlag₃ c) _
    _ = _ := (pointEvaluation_regularMatrix_section
      (cellFlag_inBigCell w c.third)).trans (bigCellMatrix_cellFlag w c.third)

/-- The first regular translating matrix evaluates to the first incidence parameter. -/
theorem pointEvaluation_chartMatrix₂ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (regularMatrixOfMorphism (chartInclusion ℂ u v w ≫ matrix₂ ℂ n)).map
      (pointEvaluation (cellChartPoint c)) = (cellIncidenceParameters c).1.val := by
  rw [map_regularMatrixOfMorphism_point (cellChartPoint c), ← Category.assoc,
    cellChartPoint_chartInclusion, ambientPoint_matrix₂, regularMatrixOfMorphism_glPoint,
    genericMatrix_map_glPointOfMatrix]

/-- The second regular translating matrix evaluates to the second incidence parameter. -/
theorem pointEvaluation_chartMatrix₃ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (regularMatrixOfMorphism (chartInclusion ℂ u v w ≫ matrix₃ ℂ n)).map
      (pointEvaluation (cellChartPoint c)) = (cellIncidenceParameters c).2.val := by
  rw [map_regularMatrixOfMorphism_point (cellChartPoint c), ← Category.assoc,
    cellChartPoint_chartInclusion, ambientPoint_matrix₃, regularMatrixOfMorphism_glPoint,
    genericMatrix_map_glPointOfMatrix]

end SchubertIntersections.AlgebraicIncidence
