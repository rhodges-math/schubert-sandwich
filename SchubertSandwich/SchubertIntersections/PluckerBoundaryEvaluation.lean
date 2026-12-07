import SchubertSandwich.SchubertIntersections.PluckerPencilCritical
import SchubertSandwich.SchubertIntersections.PluckerBoundaryCoordinates
import SchubertSandwich.SchubertIntersections.PluckerPencilCoordinates
import SchubertSandwich.SchubertIntersections.CriticalEquationEvaluation

/-! # Evaluation of the transverse regular coordinates

The regular coordinate reader gives the cell and Borel coordinates, the
transverse coordinate, and the chosen pencil parameter.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

private theorem recoverRelativeFrame {n : ℕ} (A U B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ * (A * U * B⁻¹) * B = U := by
  rw [mul_assoc A U B⁻¹, ← mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ hA, one_mul,
    mul_assoc, Matrix.nonsing_inv_mul _ hB, mul_one]

/-- The regular source coordinates recover a transverse chart point at any normal parameter. -/
theorem map_boundarySourceCoordinates_normal {n : ℕ} {u y w : Equiv.Perm (Fin n)}
    (e : Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) →+* ℂ)
    (c : CellIncidenceCoordinates u y w) (p q : Fin n) (hy : y p < y q) (s t : ℂ)
    (hM₁ : (regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u y w)).map e =
      cellMatrix u c.first)
    (hM₂ : (regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u y w)).map e =
      pluckerBoundaryFrame y p q c.second s)
    (hM₃ : (regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u y w)).map e =
      cellMatrix w c.third)
    (hG₂ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₂ (Polynomial ℂ) n)).map e =
        (affineBoundaryIncidence u y w p q (cellIncidenceAffineCoordinates c) s).1)
    (hG₃ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₃ (Polynomial ℂ) n)).map e =
        (affineBoundaryIncidence u y w p q (cellIncidenceAffineCoordinates c) s).2)
    (ht : e (chartScalarMap (R := Polynomial ℂ) u y w Polynomial.X) = t) :
    (fun i => e (boundarySourceCoordinates u y w p q i)) =
      (pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
        ((cellIncidenceAffineCoordinates c, s), t) := by
  let M₁ := regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u y w)
  let M₂ := regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u y w)
  let M₃ := regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u y w)
  let G₂ := regularMatrixOfMorphism
    (chartInclusion (Polynomial ℂ) u y w ≫ matrix₂ (Polynomial ℂ) n)
  let G₃ := regularMatrixOfMorphism
    (chartInclusion (Polynomial ℂ) u y w ≫ matrix₃ (Polynomial ℂ) n)
  change M₁.map e = _ at hM₁
  change M₂.map e = _ at hM₂
  change M₃.map e = _ at hM₃
  change G₂.map e = _ at hG₂
  change G₃.map e = _ at hG₃
  have hqp : q ≠ p := fun h => (ne_of_lt hy) (congrArg y h.symm)
  have hdet₂ : IsUnit (pluckerBoundaryFrame y p q c.second s).det := by
    rw [pluckerBoundaryFrame, Matrix.det_mul, Matrix.det_transvection_of_ne q p hqp, mul_one]
    exact cellMatrix_isUnit_det y c.second
  have hB₂ : (M₁⁻¹ * G₂ * M₂).map e = c.secondBorel.val.val := by
    rw [Matrix.map_mul (f := e), Matrix.map_mul (f := e),
      Matrix.map_nonsing_inv_of_isUnit_det e M₁ (isUnit_det_regularMatrixOfMorphism _),
      hM₁, hG₂, hM₂]
    simp only [affineBoundaryIncidence, cellIncidenceAffineCoordinates, Sum.elim_inl,
      Sum.elim_inr, upperMatrixLinear_coordinates c.secondBorel.prop]
    exact recoverRelativeFrame _ _ _ (cellMatrix_isUnit_det u c.first) hdet₂
  have hB₃ : (M₁⁻¹ * G₃ * M₃).map e = c.thirdBorel.val.val := by
    rw [Matrix.map_mul (f := e), Matrix.map_mul (f := e),
      Matrix.map_nonsing_inv_of_isUnit_det e M₁ (isUnit_det_regularMatrixOfMorphism _),
      hM₁, hG₃, hM₃]
    simp only [affineBoundaryIncidence, cellIncidenceAffineCoordinates, Sum.elim_inl,
      Sum.elim_inr, upperMatrixLinear_coordinates c.thirdBorel.prop]
    exact recoverRelativeFrame _ _ _ (cellMatrix_isUnit_det u c.first)
      (cellMatrix_isUnit_det w c.third)
  let N : Matrix (Fin n) (Fin n) Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) :=
    fun r j => M₂ (y r) j
  have hN : (N.map e) = pluckerBoundaryLower y p q c.second s := by
    ext r j
    change e (M₂ (y r) j) = pluckerBoundaryLower y p q c.second s r j
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (y r) j) hM₂
    change e (M₂ (y r) j) = pluckerBoundaryFrame y p q c.second s (y r) j at hm
    rw [hm, pluckerBoundaryFrame_eq_perm]
    simp only [permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply,
      id_eq, Equiv.symm_apply_apply]
  have hread := map_pluckerBoundaryCoordinates e y p q N
  rw [hN] at hread
  have hr := hread.trans (pluckerBoundaryCoordinates_leftInverse (R := ℂ) y p q hy (c.second, s))
  funext i
  rcases i with (i | ⟨⟩) | ⟨⟩
  · rcases i with i | i | i | i | i
    · change e (M₁ (u i.val.2) i.val.1) = c.first i
      exact (congrArg (fun M => M (u i.val.2) i.val.1) hM₁).trans (cellMatrix_coordinate _ _ i)
    · exact congrFun (congrArg Prod.fst hr) i
    · change e (M₃ (w i.val.2) i.val.1) = c.third i
      exact (congrArg (fun M => M (w i.val.2) i.val.1) hM₃).trans (cellMatrix_coordinate _ _ i)
    · exact congrArg (fun M => M i.val.1 i.val.2) hB₂
    · exact congrArg (fun M => M i.val.1 i.val.2) hB₃
  · exact congrArg Prod.snd hr
  · exact ht

/-- Endpoint chart coordinates evaluate to the balanced coordinates and the scalar parameter. -/
theorem map_boundarySourceCoordinates {n : ℕ} {u y w : Equiv.Perm (Fin n)}
    (e : Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) →+* ℂ)
    (c : CellIncidenceCoordinates u y w) (p q : Fin n) (hy : y p < y q) (t : ℂ)
    (hM₁ : (regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u y w)).map e =
      cellMatrix u c.first)
    (hM₂ : (regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u y w)).map e =
      cellMatrix y c.second)
    (hM₃ : (regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u y w)).map e =
      cellMatrix w c.third)
    (hG₂ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₂ (Polynomial ℂ) n)).map e =
        (cellIncidenceParameters c).1.val)
    (hG₃ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u y w ≫ matrix₃ (Polynomial ℂ) n)).map e =
        (cellIncidenceParameters c).2.val)
    (ht : e (chartScalarMap (R := Polynomial ℂ) u y w Polynomial.X) = t) :
    (fun i => e (boundarySourceCoordinates u y w p q i)) =
      (pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
        ((cellIncidenceAffineCoordinates c, 0), t) := by
  apply map_boundarySourceCoordinates_normal e c p q hy 0 t hM₁ _ hM₃ _ _ ht
  · simpa only [pluckerBoundaryFrame, Matrix.transvection_zero, mul_one] using hM₂
  · simpa only [affineBoundaryIncidence_zero, affineCellIncidenceParameters_left_inv] using hG₂
  · simpa only [affineBoundaryIncidence_zero, affineCellIncidenceParameters_left_inv] using hG₃

/-- Evaluation of the regular endpoint determinant is evaluation of its polynomial Jacobian. -/
theorem map_boundaryJacobianSection {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (e : Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) →+* ℂ)
    (x : BoundaryPencilSourceIndex u y w → ℂ)
    (hcoeff : e.comp ((chartScalarMap (R := Polynomial ℂ) u y w).comp Polynomial.C) =
      RingHom.id ℂ)
    (hcoords : (fun i => e (boundarySourceCoordinates u y w p q i)) = x) :
    e (boundaryJacobianSection u y w a b cut p q hb) =
      MvPolynomial.aeval x (boundaryPencilJacobian u y w a b cut p q hb) := by
  rw [boundaryJacobianSection, MvPolynomial.eval₂_comp_left, hcoeff]
  change MvPolynomial.eval₂ (RingHom.id ℂ)
    (fun i => e (boundarySourceCoordinates u y w p q i)) _ = _
  rw [hcoords]
  rfl

end SchubertIntersections.AlgebraicIncidence
