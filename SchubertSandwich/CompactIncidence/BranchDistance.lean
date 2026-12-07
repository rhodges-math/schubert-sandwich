import SchubertSandwich.CompactIncidence.PositiveBranchUniqueness
import SchubertSandwich.CompactIncidence.BranchNorms

/-! # Spectral distances on the positive branch

The binomial branch diagonalizes in the Hermitian input's eigenbasis. Its scalar
distance contribution is exactly `2 (1-sqrt(1-λ²))`, as in the branch separation argument.
-/

namespace CompactIncidence

open AnalyticNullSets Matrix Unitary
open scoped Classical Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ}

/-- Diagonalizing the Hermitian input diagonalizes its binomial branch map. -/
theorem positiveBranch_diagonalization {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hnorm : ‖H‖ < 1) :
    conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary) (positiveBranch H) =
      diagonal (fun i => (Real.sqrt (1 - hH.eigenvalues i ^ 2) : ℂ) +
        Complex.I * (hH.eigenvalues i : ℂ)) := by
  rw [positiveBranch, map_add, map_smul, positiveRoot_diagonalization hH hnorm,
    hH.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_smul, ← diagonal_add]
  rfl

/-- Distance from the identity of a diagonal matrix is the sum of its scalar distances. -/
theorem squaredIdentityDistance_diagonal (d : Fin n → ℂ) :
    squaredIdentityDistance (diagonal d) = ∑ i, Complex.normSq (d i - 1) := by
  unfold squaredIdentityDistance
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, Complex.normSq (diagonal d i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)) =
        ∑ j, if j = i then Complex.normSq (d i - 1) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij]
    _ = Complex.normSq (d i - 1) := by simp

/-- The scalar positive branch has its exact squared-distance contribution. -/
theorem positiveScalar_normSq {t : ℝ} (ht : |t| ≤ 1) :
    Complex.normSq ((Real.sqrt (1 - t ^ 2) : ℂ) + Complex.I * (t : ℂ) - 1) =
      2 * (1 - Real.sqrt (1 - t ^ 2)) := by
  have hsq : t ^ 2 ≤ 1 := by
    calc
      t ^ 2 = |t| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr ht
      _ = 1 := one_pow 2
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hsq)
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  nlinarith

/-- Unitary conjugation preserves the Frobenius norm of every matrix. -/
theorem norm_unitary_conjugate {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖U * A * star U‖ = ‖A‖ := by
  rw [frobenius_norm_mul_unitary (Unitary.star_mem hU), frobenius_norm_unitary_mul hU]

/-- Unitary conjugation preserves the squared distance from the identity. -/
theorem squaredIdentityDistance_conjugate {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) ℂ) :
    squaredIdentityDistance (U * G * star U) = squaredIdentityDistance G := by
  have htransport : U * G * star U - 1 = U * (G - 1) * star U := by
    rw [mul_sub, sub_mul, mul_one, Matrix.mem_unitaryGroup_iff.mp hU]
  rw [squaredIdentityDistance_eq_norm_sq, squaredIdentityDistance_eq_norm_sq,
    htransport, norm_unitary_conjugate hU]

/-- The positive branch has the exact spectral sum for its squared distance from identity. -/
theorem squaredIdentityDistance_positiveBranch {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hnorm : ‖H‖ < 1) :
    squaredIdentityDistance (positiveBranch H) =
      ∑ i, 2 * (1 - Real.sqrt (1 - hH.eigenvalues i ^ 2)) := by
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary)
  have hinvariant : squaredIdentityDistance (C (positiveBranch H)) =
      squaredIdentityDistance (positiveBranch H) := by
    simpa only [C, conjStarAlgAut_apply, coe_star] using
      squaredIdentityDistance_conjugate (Unitary.star_mem hH.eigenvectorUnitary.property)
        (positiveBranch H)
  rw [positiveBranch_diagonalization hH hnorm, squaredIdentityDistance_diagonal] at hinvariant
  calc
    _ = ∑ i, Complex.normSq ((Real.sqrt (1 - hH.eigenvalues i ^ 2) : ℂ) +
        Complex.I * (hH.eigenvalues i : ℂ) - 1) := hinvariant.symm
    _ = _ := Finset.sum_congr rfl fun i _ => positiveScalar_normSq
      ((hermitian_eigenvalue_norm_le hH i).trans_lt hnorm).le

/-- The Frobenius norm square of a Hermitian matrix is the sum of its eigenvalue squares. -/
theorem hermitian_norm_sq_eigenvalues {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    ‖H‖ ^ 2 = ∑ i, hH.eigenvalues i ^ 2 := by
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary)
  have hconjugate : C H = diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hnorm : ‖diagonal (fun i => (hH.eigenvalues i : ℂ))‖ = ‖H‖ := by
    rw [← hconjugate]
    simpa only [C, conjStarAlgAut_apply, coe_star] using
      norm_unitary_conjugate (Unitary.star_mem hH.eigenvectorUnitary.property) H
  rw [← hnorm, frobenius_norm_sq_eq_sum_normSq]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply, apply_ite, Complex.normSq_ofReal, sq]

/-- The deficit of a positive scalar square root is at most the original unit-interval input. -/
theorem sqrt_deficit_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - Real.sqrt (1 - x) ≤ x := by
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hx1)
  have hnonneg := Real.sqrt_nonneg (1 - x)
  have hbound : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hbound)]

/-- The positive-branch squared distance is at most twice its input Frobenius norm square. -/
theorem positiveBranch_distance_le {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hnorm : ‖H‖ < 1) :
    squaredIdentityDistance (positiveBranch H) ≤ 2 * ‖H‖ ^ 2 := by
  rw [squaredIdentityDistance_positiveBranch hH hnorm, hermitian_norm_sq_eigenvalues hH,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hbound := ((hermitian_eigenvalue_norm_le hH i).trans_lt hnorm).le
  have hsquare : hH.eigenvalues i ^ 2 ≤ 1 := by
    calc
      hH.eigenvalues i ^ 2 = |hH.eigenvalues i| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr hbound
      _ = 1 := one_pow 2
  exact mul_le_mul_of_nonneg_left (sqrt_deficit_le (sq_nonneg _) hsquare) (by norm_num)

/-- A sufficiently small Hermitian input pair gives branch marker below one two-hundredth. -/
theorem positiveBranch_pair_small {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hsmall : ‖H₁‖ ^ 2 + ‖H₂‖ ^ 2 < (1 / 20 : ℝ) ^ 2) :
    squaredIdentityDistance (positiveBranch H₁) + squaredIdentityDistance (positiveBranch H₂) <
      (1 / 200 : ℝ) := by
  have hsq₁ : ‖H₁‖ ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg ‖H₂‖]
  have hsq₂ : ‖H₂‖ ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg ‖H₁‖]
  have hnorm₁ := (sq_lt_sq₀ (norm_nonneg H₁) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq₁
  have hnorm₂ := (sq_lt_sq₀ (norm_nonneg H₂) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq₂
  nlinarith [positiveBranch_distance_le hH₁ hnorm₁, positiveBranch_distance_le hH₂ hnorm₂]

end CompactIncidence
