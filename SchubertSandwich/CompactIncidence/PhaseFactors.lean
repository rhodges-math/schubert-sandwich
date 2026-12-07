import SchubertSandwich.CompactIncidence.SupportedJets
import SchubertSandwich.CompactIncidence.PhaseDifferential
import SchubertSandwich.RationalRotations.JetCalculus

/-! # Supported terminal phase factors

A terminal diagonal uses an injectively selected block of angular coordinates. Each
coordinate derivative has one diagonal entry, so its Frobenius norm is a scalar phase norm.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- A selected source direction leaves at most one nonzero diagonal entry. -/
def diagonalCoordinateMatrix (e : Fin n ↪ ι) (z : Fin n → ℂ) (i : ι) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k => if e k = i then z k else 0)

private theorem norm_diagonal_single (k : Fin n) (z : ℂ) :
    ‖Matrix.diagonal (Pi.single k z)‖ = ‖z‖ := by
  rw [Matrix.frobenius_norm_diagonal]
  exact PiLp.norm_single 2 (fun _ : Fin n => ℂ) k z

/-- An inactive source direction gives the zero diagonal derivative matrix. -/
theorem diagonalCoordinateMatrix_zero (e : Fin n ↪ ι) (z : Fin n → ℂ) (i : ι)
    (hi : i ∉ Finset.univ.map e) : diagonalCoordinateMatrix e z i = 0 := by
  have havoid (k : Fin n) : e k ≠ i := by
    intro hk
    exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)
  simp [diagonalCoordinateMatrix, havoid]

/-- Scalar entry bounds control the entire selected diagonal derivative matrix. -/
theorem norm_diagonalCoordinateMatrix_le (e : Fin n ↪ ι) (z : Fin n → ℂ) (i : ι)
    (C : ℝ) (hC : 0 ≤ C) (hz : ∀ k, ‖z k‖ ≤ C) :
    ‖diagonalCoordinateMatrix e z i‖ ≤ C := by
  by_cases hi : ∃ k, e k = i
  · obtain ⟨k, hk⟩ := hi
    have hvector : (fun l => if e l = i then z l else 0) = Pi.single k (z k) := by
      funext l
      by_cases hl : l = k
      · subst l; simp [hk]
      · have he : e l ≠ i := by
          intro he
          exact hl (e.injective (he.trans hk.symm))
        simp [he, hl]
    change ‖Matrix.diagonal _‖ ≤ C
    rw [hvector, norm_diagonal_single]
    exact hz k
  · have havoid : i ∉ Finset.univ.map e := by
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
      exact hi ⟨k, hk⟩
    rw [diagonalCoordinateMatrix_zero e z i havoid, norm_zero]
    exact hC

/-- The supported jet of an terminal phase diagonal. -/
def phaseFactor (e : Fin n ↪ ι) (x : ι → ℝ) : UnitaryFactor ι n where
  jet :=
    { value := phaseDiagonal (fun k => x (e k))
      first i := diagonalCoordinateMatrix e (fun k => unitPhaseDeriv (x (e k))) i
      second i j := if i = j then
        diagonalCoordinateMatrix e (fun k => unitPhaseSecond (x (e k))) i else 0 }
  support := Finset.univ.map e
  value_unitary := phaseDiagonal_mem_unitaryGroup _
  first_zero i hi := diagonalCoordinateMatrix_zero e _ i hi
  second_zero i j hij := by
    dsimp only
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact diagonalCoordinateMatrix_zero e _ i (hij.elim id id)
    · rw [ite_eq_right h]
  first_norm_le i :=
    (norm_diagonalCoordinateMatrix_le e _ i 7 (by norm_num)
      (fun k => norm_unitPhaseDeriv_le_seven _)).trans (by norm_num)
  second_norm_le i j := by
    dsimp only
    split_ifs
    · exact (norm_diagonalCoordinateMatrix_le e _ i 40 (by norm_num)
        (fun k => norm_unitPhaseSecond_le_forty _)).trans (by norm_num)
    · simp

/-- A terminal factor uses precisely its selected angular coordinate block. -/
theorem phaseFactor_support (e : Fin n ↪ ι) (x : ι → ℝ) :
    (phaseFactor e x).support = Finset.univ.map e := rfl

variable [Fintype ι]

/-- The terminal phase factor records precisely its first and second derivatives. -/
theorem phaseFactor_jet_eq_secondJet (e : Fin n ↪ ι) (x : ι → ℝ) :
    (phaseFactor e x).jet = secondJet (fun i => Pi.single i 1)
      (fun y : ι → ℝ => phaseDiagonal (fun k => y (e k))) x := by
  apply SecondJet.ext
  · rfl
  · intro i
    change diagonalCoordinateMatrix e _ i = _
    calc
      _ = Matrix.diagonal (fun k => (Pi.single i 1 : ι → ℝ) (e k) •
          unitPhaseDeriv (x (e k))) := by
        apply congrArg Matrix.diagonal
        funext k
        simp [Pi.single_apply, eq_comm]
      _ = _ := (fderiv_phaseDiagonal_coordinates (fun k => e k) x (Pi.single i 1)).symm
  · intro i j
    change (if i = j then diagonalCoordinateMatrix e _ i else 0) = _
    calc
      _ = Matrix.diagonal (fun k => (Pi.single i 1 : ι → ℝ) (e k) •
          ((Pi.single j 1 : ι → ℝ) (e k) • unitPhaseSecond (x (e k)))) := by
        ext r c
        by_cases hrc : r = c
        · subst c
          by_cases hij : i = j
          · subst j
            simp only [ite_true, diagonalCoordinateMatrix, Matrix.diagonal_apply_eq,
              Pi.single_apply]
            split_ifs <;> simp_all
          · simp only [hij, ite_false, Matrix.zero_apply, Matrix.diagonal_apply_eq,
              Pi.single_apply]
            split_ifs <;> simp_all
        · split_ifs <;> simp [diagonalCoordinateMatrix, hrc]
      _ = _ := (fderiv_fderiv_phaseDiagonal_coordinates (fun k => e k) x
        (Pi.single i 1) (Pi.single j 1)).symm

end CompactIncidence
