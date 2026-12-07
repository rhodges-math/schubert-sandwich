import SchubertSandwich.CompactIncidence.IncidenceMap
import SchubertSandwich.SchubertIntersections.FrameEquality
import SchubertSandwich.SchubertIntersections.FieldFlagTopology
import SchubertSandwich.SchubertIntersections.CellFrames
import SchubertSandwich.SchubertIntersections.FlagAction
import SchubertSandwich.RationalRotations.PolarCoordinates
import Mathlib.Tactic.Linarith

/-!
# Unique normalized phases between unitary frames

Every diagonal unitary has unique terminal phase angles in one half-open
turn. Combined with the flag-frame equality theorem, this recovers
all central phase directions without adding any word multiplicity.
-/

noncomputable section

namespace CompactIncidence

open SchubertIntersections RationalRotations

/-- Every diagonal entry of a diagonal unitary matrix lies on the unit circle. -/
theorem norm_diagonalUnitary_diag {n : ℕ}
    (D : diagonalUnitarySubgroup (Fin n) ℂ) (i : Fin n) :
    ‖(D.val : Matrix (Fin n) (Fin n) ℂ) i i‖ = 1 := by
  have hd : (D.val : Matrix (Fin n) (Fin n) ℂ).IsDiag := D.prop
  have hU := Unitary.mul_star_self_of_mem D.val.prop
  have hdiag : (D.val : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun j => (D.val : Matrix (Fin n) (Fin n) ℂ) j j) :=
    hd.diagonal_diag.symm
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hU
  rw [hdiag] at h
  have hscalar : (D.val : Matrix (Fin n) (Fin n) ℂ) i i *
      star ((D.val : Matrix (Fin n) (Fin n) ℂ) i i) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply] using h
  have hnorm := congrArg norm hscalar
  simp only [norm_mul, norm_star, norm_one] at hnorm
  nlinarith [norm_nonneg ((D.val : Matrix (Fin n) (Fin n) ℂ) i i)]

/-- Terminal phase angles are unique when each angle lies in one half-open turn. -/
theorem phaseDiagonal_injective_on_normalized {n : ℕ} :
    Set.InjOn (phaseDiagonal (n := n)) {θ | ∀ i, θ i ∈ Set.Ico 0 1} := by
  intro θ hθ φ hφ heq
  funext i
  apply angular_exp_injective (hθ i) (hφ i)
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) heq
  simpa only [phaseDiagonal, Matrix.diagonal_apply_eq, unitPhase] using h

/-- Every diagonal unitary has exactly one family of normalized terminal phase angles. -/
theorem exists_unique_phaseDiagonal {n : ℕ}
    (D : diagonalUnitarySubgroup (Fin n) ℂ) :
    ∃! θ : Fin n → ℝ, (∀ i, θ i ∈ Set.Ico 0 1) ∧
      phaseDiagonal θ = (D.val : Matrix (Fin n) (Fin n) ℂ) := by
  have hex : ∀ i : Fin n, ∃ θ : ℝ, θ ∈ Set.Ico 0 1 ∧
      Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
        (D.val : Matrix (Fin n) (Fin n) ℂ) i i :=
    fun i => (exists_unique_unit_phase (norm_diagonalUnitary_diag D i)).exists
  choose θ hθ using hex
  have hphase : phaseDiagonal θ = (D.val : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa only [phaseDiagonal, Matrix.diagonal_apply_eq, unitPhase] using (hθ i).2
    · rw [phaseDiagonal, Matrix.diagonal_apply_ne _ hij]
      exact (D.prop hij).symm
  refine ⟨θ, ⟨fun i => (hθ i).1, hphase⟩, ?_⟩
  intro φ hφ
  exact phaseDiagonal_injective_on_normalized hφ.1 (fun i => (hθ i).1)
    (hφ.2.trans hphase.symm)

/-- The existing terminal phase diagonal as an element of the diagonal unitary subgroup. -/
def phaseDiagonalUnit {n : ℕ} (θ : Fin n → ℝ) :
    diagonalUnitarySubgroup (Fin n) ℂ :=
  ⟨⟨phaseDiagonal θ, phaseDiagonal_mem_unitaryGroup θ⟩, Matrix.isDiag_diagonal _⟩

/-- The group-valued terminal phase has the sole phase-diagonal matrix as its value. -/
@[simp] private theorem coe_phaseDiagonalUnit {n : ℕ} (θ : Fin n → ℝ) :
    ((phaseDiagonalUnit θ).val : Matrix (Fin n) (Fin n) ℂ) = phaseDiagonal θ := rfl

/-- Equal unitary-frame flags determine exactly one normalized terminal phase family. -/
theorem exists_unique_normalized_phase_frame {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hflag : unitaryFlag U = unitaryFlag V) :
    ∃! θ : Fin n → ℝ, (∀ i, θ i ∈ Set.Ico 0 1) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ =
        (V : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨D, hD, hDunique⟩ := existsUnique_diagonal_frame U V hflag
  obtain ⟨θ, hθ, hθunique⟩ := exists_unique_phaseDiagonal D
  have hproduct : (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ =
      (V : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg (fun W : Matrix.unitaryGroup (Fin n) ℂ =>
      (W : Matrix (Fin n) (Fin n) ℂ)) hD
    change (U : Matrix (Fin n) (Fin n) ℂ) *
      (D.val : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) at h
    rwa [← hθ.2] at h
  refine ⟨θ, ⟨hθ.1, hproduct⟩, ?_⟩
  intro φ hφ
  have hφframe : U * (phaseDiagonalUnit φ).val = V := Subtype.ext hφ.2
  have hφD := hDunique (phaseDiagonalUnit φ) hφframe
  have hphase : phaseDiagonal φ = (D.val : Matrix (Fin n) (Fin n) ℂ) :=
    congrArg (fun E : diagonalUnitarySubgroup (Fin n) ℂ =>
      (E.val : Matrix (Fin n) (Fin n) ℂ)) hφD
  exact hθunique φ ⟨hφ.1, hphase⟩

/-- The coordinate-flag equality used by intersections has the same unique phase family. -/
theorem normalizedPhaseFrame.unique_of_flag_eq {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hflag : FlagVarieties.matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.UnitaryGroup.det_isUnit U) =
      FlagVarieties.matrixFlag (V : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit V)) :
    ∃! θ : Fin n → ℝ, (∀ i, θ i ∈ Set.Ico 0 1) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ =
        (V : Matrix (Fin n) (Fin n) ℂ) := by
  apply exists_unique_normalized_phase_frame U V
  have h := congrArg FlagVarieties.Foundations.RingFlag.toFieldFlag hflag
  rwa [toFieldFlag_matrix_unitary, toFieldFlag_matrix_unitary] at h
/-- Inverse-translated unitary flags recover a unique normalized incidence phase. -/
theorem exists_unique_normalized_incidence_phase {n : ℕ}
    (G U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hflag : flagTransport n ((Unitary.toUnits G)⁻¹,
      FlagVarieties.matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit U)) =
      FlagVarieties.matrixFlag (V : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit V)) :
    ∃! θ : Fin n → ℝ, (∀ i, θ i ∈ Set.Ico 0 1) ∧
      (G : Matrix (Fin n) (Fin n) ℂ) =
        (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ * star (V : Matrix (Fin n) (Fin n) ℂ) := by
  have htransport : flagTransport n (Unitary.toUnits G,
      FlagVarieties.matrixFlag (V : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit V)) =
      FlagVarieties.matrixFlag ((G * V : Matrix.unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit (G * V)) :=
    matrixFlag_units_transport (Unitary.toUnits G) (Unitary.toUnits V)
  have hframes : FlagVarieties.matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.UnitaryGroup.det_isUnit U) =
      FlagVarieties.matrixFlag ((G * V : Matrix.unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit (G * V)) := by
    have h := congrArg (fun P : FlagVarieties.CoordinateFlag ℂ n =>
      flagTransport n (Unitary.toUnits G, P)) hflag
    rwa [flagTransport_mul_inv, htransport] at h
  obtain ⟨θ, hθ, hθunique⟩ :=
    normalizedPhaseFrame.unique_of_flag_eq U (G * V) hframes
  have hincidence : (G : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ * star (V : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
      M * star (V : Matrix (Fin n) (Fin n) ℂ)) hθ.2
    change ((U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ) *
      star (V : Matrix (Fin n) (Fin n) ℂ) =
      ((G : Matrix (Fin n) (Fin n) ℂ) * V) * star (V : Matrix (Fin n) (Fin n) ℂ) at h
    simpa only [Matrix.mul_assoc, Unitary.mul_star_self_of_mem V.prop, Matrix.mul_one] using h.symm
  refine ⟨θ, ⟨hθ.1, hincidence⟩, ?_⟩
  intro φ hφ
  apply hθunique φ
  refine ⟨hφ.1, ?_⟩
  change (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal φ =
    (G : Matrix (Fin n) (Fin n) ℂ) * V
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
    M * (V : Matrix (Fin n) (Fin n) ℂ)) hφ.2
  simpa only [Matrix.mul_assoc, Unitary.star_mul_self_of_mem V.prop, Matrix.mul_one] using h.symm
/-- An unitary incidence equation gives precisely the inverse-translated flag equation. -/
theorem inverse_flag_eq_of_incidence_phase {n : ℕ}
    (G U V : Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    (hincidence : (G : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * phaseDiagonal θ * star (V : Matrix (Fin n) (Fin n) ℂ)) :
    flagTransport n ((Unitary.toUnits G)⁻¹,
      FlagVarieties.matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit U)) =
      FlagVarieties.matrixFlag (V : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit V) := by
  have hgroup : G = U * (phaseDiagonalUnit θ).val * V⁻¹ := by
    apply Subtype.ext
    exact hincidence
  have hratio : G⁻¹ * U = V * (phaseDiagonalUnit θ).val⁻¹ := by
    rw [hgroup]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hdiag : (G⁻¹ * U)⁻¹ * V ∈ diagonalUnitarySubgroup (Fin n) ℂ := by
    rw [hratio]
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
      (phaseDiagonalUnit θ).prop
  have hcomplete := (unitaryFlag_eq_iff (G⁻¹ * U) V).mpr hdiag
  have hcoordinate : FlagVarieties.matrixFlag
      ((G⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit (G⁻¹ * U)) =
      FlagVarieties.matrixFlag (V : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit V) := by
    apply (fieldFlagHomeomorph n).injective
    change FlagVarieties.Foundations.RingFlag.toFieldFlag _ =
      FlagVarieties.Foundations.RingFlag.toFieldFlag _
    rw [toFieldFlag_matrix_unitary, toFieldFlag_matrix_unitary]
    exact hcomplete
  have htransport : flagTransport n ((Unitary.toUnits G)⁻¹,
      FlagVarieties.matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit U)) =
      FlagVarieties.matrixFlag
        ((G⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          (Matrix.UnitaryGroup.det_isUnit (G⁻¹ * U)) :=
    matrixFlag_units_transport ((Unitary.toUnits G)⁻¹) (Unitary.toUnits U)
  exact htransport.trans hcoordinate

end CompactIncidence
