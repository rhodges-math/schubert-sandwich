import SchubertSandwich.CompactIncidence.BranchNorms
import SchubertSandwich.CompactIncidence.MatrixCoordinates

/-! # Linear trace formula for the branch marker

On unitary matrices, squared distance to the identity is affine in the real trace.
The global incidence map is unitary, so both marker derivatives are controlled by its matrix jets.
-/

noncomputable section

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The real trace as a continuous real linear functional on Frobenius matrices. -/
def realTraceCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  ∑ i, Complex.reCLM.comp (matrixEntryCLM i i)

/-- The real trace functional equals the real part of the ordinary matrix trace. -/
theorem realTraceCLM_apply (M : Matrix (Fin n) (Fin n) ℂ) :
    realTraceCLM M = (Matrix.trace M).re := by
  simp [realTraceCLM, Matrix.trace, matrixEntryCLM_apply]

/-- The real trace has the elementary Frobenius bound given by the matrix size. -/
theorem norm_realTraceCLM_le (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖realTraceCLM M‖ ≤ (n : ℝ) * ‖M‖ := by
  rw [realTraceCLM_apply]
  change ‖Complex.reCLM (∑ i, M i i)‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ i, ‖Complex.reCLM (M i i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖M‖ := Finset.sum_le_sum fun i _ =>
      (Complex.abs_re_le_norm (M i i)).trans (norm_entry_le_frobenius M i i)
    _ = _ := by simp

/-- Squared identity distance splits into the squared norm and the real trace. -/
theorem squaredIdentityDistance_eq_norm_trace (G : Matrix (Fin n) (Fin n) ℂ) :
    squaredIdentityDistance G = ‖G‖ ^ 2 + n - 2 * (Matrix.trace G).re := by
  have hentry (i j : Fin n) :
      Complex.normSq (G i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j) =
        Complex.normSq (G i j) + (if i = j then 1 else 0) -
          2 * (if i = j then (G i j).re else 0) := by
    by_cases hij : i = j
    · subst j
      simp [Complex.normSq_apply]
      ring
    · simp [hij]
  have htrace : (∑ i, (G i i).re) = (Matrix.trace G).re := by
    simp [Matrix.trace]
  rw [frobenius_norm_sq_eq_sum_normSq, ← htrace]
  unfold squaredIdentityDistance
  simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- A unitary matrix's squared identity distance is affine in its real trace. -/
theorem squaredIdentityDistance_unitary_trace {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    squaredIdentityDistance G = 2 * n - 2 * realTraceCLM G := by
  rw [squaredIdentityDistance_eq_norm_trace, frobenius_norm_unitary hG,
    Real.sq_sqrt (Nat.cast_nonneg _), realTraceCLM_apply]
  ring

/-- The branch marker is affine in the real traces of its two unitary targets. -/
theorem branchMarker_eq_realTrace {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) :
    branchMarker ρ words x = 4 * n - 2 * realTraceCLM (incidenceMap ρ words x).1 -
      2 * realTraceCLM (incidenceMap ρ words x).2 := by
  obtain ⟨h₁, h₂⟩ := incidenceMap_mem_unitaryGroup hρ words x
  change squaredIdentityDistance _ + squaredIdentityDistance _ = _
  rw [squaredIdentityDistance_unitary_trace h₁, squaredIdentityDistance_unitary_trace h₂]
  ring

end CompactIncidence
