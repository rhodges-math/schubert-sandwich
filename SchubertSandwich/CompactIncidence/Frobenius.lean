import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Unitary invariance of the Frobenius norm

The squared-entry sum is the real trace of the Gram matrix. Unitary multiplication
preserves that Gram matrix, giving the norm identities used in product derivative bounds.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm is the sum of the squared complex entry norms. -/
theorem frobenius_norm_sq_eq_sum_normSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Complex.normSq_eq_norm_sq, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- Every scalar matrix entry is bounded by the Frobenius norm of the matrix. -/
theorem norm_entry_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  have hrow : Complex.normSq (A i j) ≤ ∑ b, Complex.normSq (A i b) :=
    Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (A i b)) (Finset.mem_univ j)
  have htotal : (∑ b, Complex.normSq (A i b)) ≤ ∑ a, ∑ b, Complex.normSq (A a b) :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
      Complex.normSq_nonneg (A a b)) (Finset.mem_univ i)
  have hsq := hrow.trans htotal
  rw [← frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (A i j), norm_nonneg A]

/-- The squared-entry sum is the real trace of the conjugate Gram matrix. -/
theorem sum_normSq_eq_re_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (∑ i, ∑ j, Complex.normSq (A i j)) = (Matrix.trace (A.conjTranspose * A)).re := by
  rw [Finset.sum_comm]
  change (∑ j, ∑ i, Complex.normSq (A i j)) =
    Complex.reCLM (Matrix.trace (A.conjTranspose * A))
  have htrace : Matrix.trace (A.conjTranspose * A) =
      ∑ j, ∑ i, (Complex.normSq (A i j) : ℂ) := by
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i, star (A i j) * A i j) = ∑ i, (Complex.normSq (A i j) : ℂ)
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.normSq_eq_conj_mul_self.symm
  rw [htrace]
  simp only [map_sum]
  simp only [Complex.reCLM_apply, Complex.ofReal_re]

/-- Left multiplication by a unitary matrix preserves the squared-entry sum. -/
theorem sum_normSq_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (∑ i, ∑ j, Complex.normSq ((U * A) i j)) = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [sum_normSq_eq_re_trace, sum_normSq_eq_re_trace]
  have hUeq : U.conjTranspose * U = 1 := Unitary.star_mul_self_of_mem hU
  congr 2
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U A,
    hUeq, Matrix.one_mul]

/-- Left unitary multiplication is a Frobenius isometry. -/
theorem frobenius_norm_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖U * A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Complex.normSq_eq_norm_sq]
  rw [sum_normSq_unitary_mul hU]

/-- Right unitary multiplication is a Frobenius isometry. -/
theorem frobenius_norm_mul_unitary {m n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A * U‖ = ‖A‖ := by
  have hleft := frobenius_norm_unitary_mul (Unitary.star_mem hU) A.conjTranspose
  change ‖U.conjTranspose * A.conjTranspose‖ = ‖A.conjTranspose‖ at hleft
  rw [← Matrix.conjTranspose_mul] at hleft
  simpa only [Matrix.frobenius_norm_conjTranspose] using hleft

/-- The identity matrix has Frobenius norm equal to the square root of its size. -/
theorem frobenius_norm_one (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = Real.sqrt n := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [Matrix.one_apply, apply_ite]

/-- Every unitary matrix has Frobenius norm equal to the square root of its size. -/
theorem frobenius_norm_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U‖ = Real.sqrt n := by
  have hnorm := frobenius_norm_unitary_mul hU (1 : Matrix (Fin n) (Fin n) ℂ)
  simpa only [Matrix.mul_one, frobenius_norm_one] using hnorm

end CompactIncidence
