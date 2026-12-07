import SchubertSandwich.CompactIncidence.TargetCoordinates
import SchubertSandwich.CompactIncidence.Frobenius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Euclidean bounds for target coordinates

The two square coordinate blocks reconstruct a Hermitian pair. Recording the
strict-lower entries once loses at most a factor of two in the squared Frobenius norm.
-/

namespace CompactIncidence

open scoped Classical Matrix.Norms.Frobenius

variable {n : ℕ}

/-- Decode one of the two square blocks as a Hermitian matrix. -/
noncomputable def targetHermitian (y : Fin (2 * (n * n)) → ℝ) (a : Fin 2) :
    Matrix (Fin n) (Fin n) ℂ :=
  hermitianMatrix (fun i j => y (targetIndexEquiv n (a, (i, j))))

/-- The decoded target matrices are Hermitian. -/
theorem targetHermitian_isHermitian (y : Fin (2 * (n * n)) → ℝ) (a : Fin 2) :
    (targetHermitian y a).IsHermitian :=
  hermitianMatrix_isHermitian _

/-- Decoding the first block of target coordinates gives the first imaginary part. -/
theorem targetHermitian_first
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    targetHermitian (targetCoords G) 0 = imaginaryHermitian G.1 := by
  unfold targetHermitian
  simp_rw [targetCoords_first]
  exact hermitianMatrix_hermitianCoords (imaginaryHermitian_isHermitian G.1)

/-- Decoding the second block gives the second imaginary Hermitian part. -/
theorem targetHermitian_second
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    targetHermitian (targetCoords G) 1 = imaginaryHermitian G.2 := by
  unfold targetHermitian
  simp_rw [targetCoords_second]
  exact hermitianMatrix_hermitianCoords (imaginaryHermitian_isHermitian G.2)

/-- Each recovered entry uses at most the squares of its two transposed coordinates. -/
theorem hermitianMatrix_entry_normSq_le (x : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Complex.normSq (hermitianMatrix x i j) ≤ x i j ^ 2 + x j i ^ 2 := by
  by_cases hij : i = j
  · subst j
    norm_num [hermitianMatrix, Complex.normSq_apply]
    nlinarith [sq_nonneg (x i i)]
  · by_cases hji : j < i <;>
      norm_num [hermitianMatrix, hij, hji, Complex.normSq_apply] <;> ring_nf <;> exact le_rfl

/-- Recovery increases the coordinate squared norm by at most a factor of two. -/
theorem hermitianMatrix_norm_sq_le (x : Matrix (Fin n) (Fin n) ℝ) :
    ‖hermitianMatrix x‖ ^ 2 ≤ 2 * ∑ i, ∑ j, x i j ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  calc
    _ ≤ ∑ i, ∑ j, (x i j ^ 2 + x j i ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hermitianMatrix_entry_normSq_le x i j
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j : Fin n => x j i ^ 2)]
      ring

/-- The Euclidean norm square is the sum of the squares in the two coordinate blocks. -/
theorem target_coordinate_norm_sq (y : Fin (2 * (n * n)) → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 2 =
      (∑ i, ∑ j, y (targetIndexEquiv n (0, (i, j))) ^ 2) +
      ∑ i, ∑ j, y (targetIndexEquiv n (1, (i, j))) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← (targetIndexEquiv n).sum_comp (fun i => y i ^ 2)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A decoded Hermitian pair has squared Frobenius norm at most twice the coordinate norm. -/
theorem targetHermitian_norm_sq_le (y : Fin (2 * (n * n)) → ℝ) :
    ‖targetHermitian y 0‖ ^ 2 + ‖targetHermitian y 1‖ ^ 2 ≤
      2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [target_coordinate_norm_sq]
  have hfirst := hermitianMatrix_norm_sq_le
    (fun i j => y (targetIndexEquiv n (0, (i, j))))
  have hsecond := hermitianMatrix_norm_sq_le
    (fun i j => y (targetIndexEquiv n (1, (i, j))))
  change ‖hermitianMatrix _‖ ^ 2 + ‖hermitianMatrix _‖ ^ 2 ≤ _
  linarith

end CompactIncidence
