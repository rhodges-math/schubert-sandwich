import SchubertSandwich.CompactIncidence.IncidenceDifferentialBounds
import SchubertSandwich.CompactIncidence.Frobenius
import SchubertSandwich.CompactIncidence.TargetCoordinateBounds

/-! # Bounds for the real incidence coordinates

The pair of matrix derivatives obeys the component Frobenius bounds. The contractive
real target projection transfers both orders of differentiation into the prescribed coordinates.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

private theorem norm_imaginaryHermitian_le (G : Matrix (Fin n) (Fin n) ℂ) :
    ‖imaginaryHermitian G‖ ≤ ‖G‖ := by
  rw [imaginaryHermitian_eq_smul, norm_smul]
  have hscalar : ‖(2 * Complex.I : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by
    simp only [norm_inv, norm_mul, Complex.norm_I, mul_one]
    norm_num
  rw [hscalar]
  calc
    (1 / 2 : ℝ) * ‖G - star G‖ ≤ (1 / 2) * (‖G‖ + ‖star G‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = ‖G‖ := by rw [norm_star]; ring

private theorem abs_hermitianCoords_le (H : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    |hermitianCoords H i j| ≤ ‖H‖ := by
  unfold hermitianCoords
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_entry_le_frobenius H i i)
  · exact (Complex.abs_re_le_norm _).trans (norm_entry_le_frobenius H i j)
  · exact (Complex.abs_im_le_norm _).trans (norm_entry_le_frobenius H j i)

private theorem norm_targetCoords_le
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    ‖targetCoords G‖ ≤ ‖G‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr
  intro a
  change |targetCoords G a| ≤ max ‖G.1‖ ‖G.2‖
  dsimp only [targetCoords]
  split_ifs
  · exact ((abs_hermitianCoords_le _ _ _).trans (norm_imaginaryHermitian_le G.1)).trans
      (le_max_left _ _)
  · exact ((abs_hermitianCoords_le _ _ _).trans (norm_imaginaryHermitian_le G.2)).trans
      (le_max_right _ _)

/-- The full matrix pair has the common first Euclidean differential bound. -/
theorem norm_fderiv_incidenceMap_euclidean_le {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (incidenceMap ρ words) x v‖ ≤
      20 * Real.sqrt words.dimension * Real.sqrt (∑ i, v i ^ 2) := by
  have hf := (contDiff_incidenceMap 1 ρ words).differentiable (by norm_num) x
  have h₁ := RationalRotations.fderiv_linear_comp_apply
    (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℂ) _) hf v
  have h₂ := RationalRotations.fderiv_linear_comp_apply
    (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Fin n) ℂ) _) hf v
  change max ‖(fderiv ℝ (incidenceMap ρ words) x v).1‖
    ‖(fderiv ℝ (incidenceMap ρ words) x v).2‖ ≤ _
  apply max_le
  · exact (congrArg norm h₁).symm.trans_le
      (incidenceMap.fst_euclidean_bound hρ words x v)
  · exact (congrArg norm h₂).symm.trans_le
      (incidenceMap.snd_euclidean_bound hρ words x v)

/-- The full matrix pair has the common second Euclidean differential bound. -/
theorem incidenceMap.second_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (incidenceMap ρ words)) x v w‖ ≤
      400 * words.dimension * Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have hf := contDiff_incidenceMap 2 ρ words
  have h₁ := RationalRotations.secondFDeriv_linear_comp_apply
    (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℂ) _) hf x v w
  have h₂ := RationalRotations.secondFDeriv_linear_comp_apply
    (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Fin n) ℂ) _) hf x v w
  change max ‖(fderiv ℝ (fderiv ℝ (incidenceMap ρ words)) x v w).1‖
    ‖(fderiv ℝ (fderiv ℝ (incidenceMap ρ words)) x v w).2‖ ≤ _
  apply max_le
  · exact (congrArg norm h₁).symm.trans_le
      (incidenceMap.fst_second_euclidean_bound hρ words x v w)
  · exact (congrArg norm h₂).symm.trans_le
      (incidenceMap.snd_second_euclidean_bound hρ words x v w)

/-- The real target coordinates inherit the first matrix differential bound. -/
theorem norm_fderiv_incidenceCoords_euclidean_le {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (incidenceCoords ρ words) x v‖ ≤
      20 * Real.sqrt words.dimension * Real.sqrt (∑ i, v i ^ 2) := by
  rw [fderiv_incidenceCoords_apply]
  exact (norm_targetCoords_le _).trans (norm_fderiv_incidenceMap_euclidean_le hρ words x v)

/-- The real target coordinates inherit the second matrix differential bound. -/
theorem incidenceCoords.second_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (incidenceCoords ρ words)) x v w‖ ≤
      400 * words.dimension * Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  rw [secondFDeriv_incidenceCoords_apply]
  exact (norm_targetCoords_le _).trans
    (incidenceMap.second_euclidean_bound hρ words x v w)

end CompactIncidence
