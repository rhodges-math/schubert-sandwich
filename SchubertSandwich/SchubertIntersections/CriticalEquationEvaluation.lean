import SchubertSandwich.SchubertIntersections.CellChartEvaluation

/-!
# The regular critical equation evaluates to the polynomial Jacobian

At an cell-incidence point, regular cell entries and relative Borel
entries recover the complete affine coordinate vector. Hence the global
critical section evaluates to precisely the proved polynomial Jacobian.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert

/-- Mapping the three frames and two translating matrices recovers all cell/Borel coordinates. -/
theorem map_chartAffineCoordinates {R : Type*} [CommRing R]
    {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (e : Γ(chartAmbient R u v w, ⊤) →+* ℂ) (c : CellIncidenceCoordinates u v w)
    (hM₁ : (regularMatrixOfMorphism (chartFrame₁ R u v w)).map e = cellMatrix u c.first)
    (hM₂ : (regularMatrixOfMorphism (chartFrame₂ R u v w)).map e = cellMatrix v c.second)
    (hM₃ : (regularMatrixOfMorphism (chartFrame₃ R u v w)).map e = cellMatrix w c.third)
    (hG₂ : (regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₂ R n)).map e =
      (cellIncidenceParameters c).1.val)
    (hG₃ : (regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₃ R n)).map e =
      (cellIncidenceParameters c).2.val) :
    (fun i => e (chartAffineCoordinates (R := R) u v w i)) =
      cellIncidenceAffineCoordinates c := by
  let M₁ := regularMatrixOfMorphism (chartFrame₁ R u v w)
  let M₂ := regularMatrixOfMorphism (chartFrame₂ R u v w)
  let M₃ := regularMatrixOfMorphism (chartFrame₃ R u v w)
  let G₂ := regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₂ R n)
  let G₃ := regularMatrixOfMorphism (chartInclusion R u v w ≫ matrix₃ R n)
  change M₁.map e = cellMatrix u c.first at hM₁
  change M₂.map e = cellMatrix v c.second at hM₂
  change M₃.map e = cellMatrix w c.third at hM₃
  change G₂.map e = (cellIncidenceParameters c).1.val at hG₂
  change G₃.map e = (cellIncidenceParameters c).2.val at hG₃
  have hB₂ : (M₁⁻¹ * G₂ * M₂).map e =
      (c.secondBorel.val : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.map_mul (f := e), Matrix.map_mul (f := e),
      Matrix.map_nonsing_inv_of_isUnit_det e M₁ (isUnit_det_regularMatrixOfMorphism _),
      hM₁, hG₂, hM₂]
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv,
      coe_cellFrame] using congrArg Units.val (cellIncidenceParameters_relative_second c)
  have hB₃ : (M₁⁻¹ * G₃ * M₃).map e =
      (c.thirdBorel.val : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.map_mul (f := e), Matrix.map_mul (f := e),
      Matrix.map_nonsing_inv_of_isUnit_det e M₁ (isUnit_det_regularMatrixOfMorphism _),
      hM₁, hG₃, hM₃]
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv,
      coe_cellFrame] using congrArg Units.val (cellIncidenceParameters_relative_third c)
  funext i
  cases i with
  | inl p =>
    change e (M₁ (u p.val.2) p.val.1) = c.first p
    exact (congrArg (fun M => M (u p.val.2) p.val.1) hM₁).trans (cellMatrix_coordinate _ _ p)
  | inr i =>
    cases i with
    | inl p =>
      change e (M₂ (v p.val.2) p.val.1) = c.second p
      exact (congrArg (fun M => M (v p.val.2) p.val.1) hM₂).trans (cellMatrix_coordinate _ _ p)
    | inr i =>
      cases i with
      | inl p =>
        change e (M₃ (w p.val.2) p.val.1) = c.third p
        exact (congrArg (fun M => M (w p.val.2) p.val.1) hM₃).trans
          (cellMatrix_coordinate _ _ p)
      | inr i =>
        cases i with
        | inl p => exact congrArg (fun M => M p.val.1 p.val.2) hB₂
        | inr p => exact congrArg (fun M => M p.val.1 p.val.2) hB₃

/-- Every regular affine source coordinate evaluates to its cell/Borel value. -/
theorem pointEvaluation_chartAffineCoordinates {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (fun i => pointEvaluation (cellChartPoint c) (chartAffineCoordinates u v w i)) =
      cellIncidenceAffineCoordinates c :=
  map_chartAffineCoordinates (pointEvaluation (cellChartPoint c)) c
    (pointEvaluation_chartFrame₁ c) (pointEvaluation_chartFrame₂ c)
    (pointEvaluation_chartFrame₃ c)
    (pointEvaluation_chartMatrix₂ c) (pointEvaluation_chartMatrix₃ c)

/-- The regular critical section evaluates to the genuine polynomial critical equation. -/
theorem pointEvaluation_chartJacobianFunction {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w)
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    pointEvaluation (cellChartPoint c) (chartJacobianFunction u v w hbalanced) =
      MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
        (incidenceJacobianPolynomial u v w hbalanced) := by
  unfold chartJacobianFunction
  rw [MvPolynomial.hom_eval₂, pointEvaluation_cellChartPoint_scalar,
    pointEvaluation_chartAffineCoordinates]
  rfl

end SchubertIntersections.AlgebraicIncidence
