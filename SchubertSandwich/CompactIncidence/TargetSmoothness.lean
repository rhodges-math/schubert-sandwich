import SchubertSandwich.CompactIncidence.IncidenceSmoothness
import SchubertSandwich.CompactIncidence.BranchMarker
import SchubertSandwich.RationalRotations.JetLinear

/-! # Smooth target projection and branch marker

The target coordinates are real-linear in matrix entries. Squared distance from the
identity is quadratic, so composing both with incidence gives smooth source functions.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- Taking the imaginary Hermitian part is smooth in matrix entries. -/
theorem contDiff_imaginaryHermitian {n : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (imaginaryHermitian (n := n)) := by
  apply contDiff_matrix_iff.mpr
  intro i j
  exact ((contDiff_matrix_entry k i j).sub
    (Complex.conjCLE.contDiff.comp (contDiff_matrix_entry k j i))).div_const (2 * Complex.I)

/-- Recording real diagonal and strict-lower Hermitian coordinates is smooth. -/
theorem contDiff_hermitianCoords {n : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (hermitianCoords (n := n)) := by
  apply contDiff_matrix_iff.mpr
  intro i j
  unfold hermitianCoords
  split_ifs
  · exact Complex.reCLM.contDiff.comp (contDiff_matrix_entry k i i)
  · exact Complex.reCLM.contDiff.comp (contDiff_matrix_entry k i j)
  · exact Complex.imCLM.contDiff.comp (contDiff_matrix_entry k j i)

/-- The pole-free target coordinates are smooth on the entire matrix-pair space. -/
theorem contDiff_targetCoords {n : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (targetCoords (n := n)) := by
  apply contDiff_pi.mpr
  intro a
  dsimp only [targetCoords]
  split_ifs
  · exact (contDiff_matrix_iff.mp (contDiff_hermitianCoords k) _ _).comp
      ((contDiff_imaginaryHermitian k).comp contDiff_fst)
  · exact (contDiff_matrix_iff.mp (contDiff_hermitianCoords k) _ _).comp
      ((contDiff_imaginaryHermitian k).comp contDiff_snd)

/-- The target projection as a continuous real linear map. -/
noncomputable def targetCoordsCLM {n : ℕ} :
    (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →L[ℝ]
      (Fin (2 * (n * n)) → ℝ) where
  toLinearMap :=
    { toFun := targetCoords
      map_add' := targetCoords_add
      map_smul' c G := by
        change targetCoords (c • G.1, c • G.2) = c • targetCoords G
        exact targetCoords_real_smul c G }
  cont := (contDiff_targetCoords 0).continuous

/-- The linear target projection retains the exact target-coordinate function. -/
theorem targetCoordsCLM_apply {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    targetCoordsCLM G = targetCoords G := rfl

/-- Squared Frobenius distance from the identity is smooth everywhere. -/
theorem contDiff_squaredIdentityDistance {n : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (squaredIdentityDistance (n := n)) := by
  change ContDiff ℝ k (fun G : Matrix (Fin n) (Fin n) ℂ =>
    ∑ i, ∑ j, Complex.normSq (G i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j))
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_complex_normSq k).comp ((contDiff_matrix_entry k i j).sub contDiff_const)

/-- The real incidence coordinates are smooth on the full real source space. -/
theorem contDiff_incidenceCoords {n : ℕ} (k : WithTop ℕ∞)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n) :
    ContDiff ℝ k (incidenceCoords ρ words) :=
  (contDiff_targetCoords k).comp (contDiff_incidenceMap k ρ words)

/-- The real coordinate derivative is the target projection of the matrix derivative. -/
theorem fderiv_incidenceCoords_apply {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    fderiv ℝ (incidenceCoords ρ words) x v =
      targetCoords (fderiv ℝ (incidenceMap ρ words) x v) := by
  exact RationalRotations.fderiv_linear_comp_apply targetCoordsCLM
    ((contDiff_incidenceMap 1 ρ words).differentiable (by norm_num) x) v

/-- The real coordinate Hessian is the target projection of the matrix Hessian. -/
theorem secondFDeriv_incidenceCoords_apply {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    fderiv ℝ (fderiv ℝ (incidenceCoords ρ words)) x v w =
      targetCoords (fderiv ℝ (fderiv ℝ (incidenceMap ρ words)) x v w) := by
  exact RationalRotations.secondFDeriv_linear_comp_apply targetCoordsCLM
    (contDiff_incidenceMap 2 ρ words) x v w

/-- The branch marker is smooth on the full real source space. -/
theorem contDiff_branchMarker {n : ℕ} (k : WithTop ℕ∞)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n) :
    ContDiff ℝ k (branchMarker ρ words) := by
  have hW := contDiff_incidenceMap k ρ words
  exact ((contDiff_squaredIdentityDistance k).comp hW.fst).add
    ((contDiff_squaredIdentityDistance k).comp hW.snd)

end CompactIncidence
